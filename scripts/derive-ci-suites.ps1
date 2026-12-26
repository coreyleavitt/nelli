<#
.SYNOPSIS
  Derives + shards the symex CI suite corpus from nelli.nimble's `test` task.

.DESCRIPTION
  Round-6 mechanical-debt slice (item 6): this was ~170 lines of inline pwsh
  in .github/workflows/symex-mingw.yaml's `derive-suites` job. Extracted
  here, unchanged in behavior, so it can be run locally (not just inside a
  GitHub Actions runner) and so the workflow file itself stays a thin
  invocation instead of carrying the whole parser/accounting logic inline.

  See symex-mingw.yaml's own header comment ("DERIVED CORPUS, NOT A
  HARDCODED LIST") for why this exists: the corpus is parsed out of
  nelli.nimble's `test` task at run time rather than hand-maintained, so a
  newly registered tsymex_* suite is automatically picked up.

  Behavior preserved EXACTLY from the inline step this replaces:
    - parses the `task test` suite array out of nelli.nimble
    - restricts to tsymex_* names
    - cross-checks the scan-tail job's own `matrix: suite:` list (parsed out
      of this repo's symex-mingw.yaml) against the hardcoded $matrixSuites
      list below, failing loudly on any drift
    - subtracts the scan-tail matrix suites and the annotated skip list from
      the tsymex_* set to get the shard-eligible corpus
    - asserts a corpus floor (150) and full accounting (matrix + skip +
      corpus == total tsymex_* count)
    - places the corpus into deterministic shards by measured time
      (scripts/ci-suite-seconds.tsv), longest suite first into the
      least-loaded shard, with as many shards as the corpus job's own time
      budget needs: shards >= ceil(total measured min / (budget / 1.4)),
      where budget is the `$budgetMin` the corpus job's `Run shard` step
      fails past (read from symex-mingw.yaml so the two cannot drift)
    - emits `shards_json`, and `shard_ids` (the corpus job's matrix, so the
      count is written in this script alone), via $env:GITHUB_OUTPUT when
      running under GitHub Actions (the env var is set), or prints them to
      stdout otherwise, so a developer can run this script locally without
      a CI environment.

.PARAMETER RepoRoot
  Path to the repository root (the directory containing nelli.nimble and
  .github/workflows/symex-mingw.yaml). Defaults to the current directory.
#>
param(
  [string]$RepoRoot = (Get-Location).Path
)

$ErrorActionPreference = 'Stop'

$nimblePath = Join-Path $RepoRoot 'nelli.nimble'
$nimbleText = Get-Content -Raw $nimblePath

# Isolate the `test` task's suite array: from `for f in [` to the
# matching `]:`. If nelli.nimble's task syntax ever changes shape,
# this match fails and we throw below rather than silently
# deriving nothing.
$taskMatch = [regex]::Match($nimbleText, '(?s)task test,.*?for f in \[(?<body>.*?)\]:')
if (-not $taskMatch.Success) {
  throw "derive-suites: could not locate 'task test' suite array in nelli.nimble -- parser is out of sync with the file format"
}
$body = $taskMatch.Groups['body'].Value
# RFC-0005 S8r: drop the list's `#` comments before pairing quotes. A
# comment holding `""` (the `split(s, "")` note) shifted the pairing, and
# every suite registered after it parsed as the text between two entries:
# ten tsymex_rfc0005_s8* suites were registered but never ran on this leg.
$body = [regex]::Replace($body, '#[^\r\n]*', '')

$allNames = [regex]::Matches($body, '"(?<name>[^"]+)"') | ForEach-Object { $_.Groups['name'].Value }
if ($allNames.Count -lt 50) {
  throw "derive-suites: parsed suspiciously few task entries ($($allNames.Count)) -- treating as a parse failure"
}

$allTsymex = $allNames | Where-Object { $_ -like 'tsymex_*' } | Sort-Object -Unique

# Scan-tail matrix suites: kept explicit for runner-isolation
# reasons (each gets its own CI job so a runner death names its
# suite and a heavy Z3 query gets a whole runner to itself). Do
# not derive these -- must match the `scan-tail` job's matrix
# below exactly.
$matrixSuites = @(
  'tsymex_r6_b5_chained',
  'tsymex_r6_b6_optionregion',
  'tsymex_r6_nulwitness',
  'tsymex_r6_bug2_scopeddecline',
  'tsymex_r6_a6r_callwitness',
  'tsymex_r6_b7r_bytescan',
  'tsymex_r6_b7r2_pathscope',
  'tsymex_phase15_g8_multi_param',
  'tsymex_phase15_g10_smoke'
)

# Loud cross-check (design finding, round-6 re-review): the
# `$matrixSuites` list above and the `scan-tail` job's own YAML
# `matrix: suite:` list (in symex-mingw.yaml) are hand-synced
# twins -- nothing previously enforced they match. A silent drift
# (an entry edited into/out of one list but not the other) either
# double-runs a suite (present in both the derived corpus AND the
# scan-tail matrix) or drops it from CI entirely (excluded from
# the corpus via `$matrixSuites`, but no longer present in
# scan-tail's own matrix either) -- exactly the silent-divergence
# failure mode the whole derive-suites mechanism exists to
# prevent (see the workflow's header, "DERIVED CORPUS, NOT A
# HARDCODED LIST"). Parse the scan-tail job's OWN matrix out of
# the workflow file and assert set-equality against `$matrixSuites`,
# failing loudly (naming exactly which suites are on which side) on any
# drift instead of letting the two lists silently diverge.
$selfWorkflowPath = Join-Path $RepoRoot '.github/workflows/symex-mingw.yaml'
$selfText = Get-Content -Raw $selfWorkflowPath
$scanTailIdx = $selfText.IndexOf("`n  scan-tail:")
if ($scanTailIdx -lt 0) {
  throw "derive-suites: could not locate the 'scan-tail:' job in $selfWorkflowPath -- cross-check parser is out of sync with the file format"
}
$scanTailText = $selfText.Substring($scanTailIdx)
# Round-6 re-review (item 6, walker v115): each item line tolerates
# an optional trailing `# comment` -- a bare `\S+` before the line's
# `\r?\n` would swallow the whole run including any `#...` (corrupting
# the parsed name) or, if a comment sits right after the whitespace-
# only trailer, fail that single repetition and truncate the WHOLE
# `(?<items>...)+` capture at that line (silently dropping every
# entry from the comment onward) -- or, if the FIRST entry carries a
# comment, fail the block match entirely and throw the misleading
# "parser is out of sync" error above, even though the file is
# perfectly well-formed YAML. The name-capture group excludes `#`
# explicitly (`[^\s#]+`, not `\S+`) so a same-line comment can never
# be appended onto the captured name either.
$scanTailMatrixMatch = [regex]::Match($scanTailText,
  '(?s)matrix:\s*\r?\n\s*suite:\s*\r?\n(?<items>(?:\s*-\s*[^\s#]+[ \t]*(?:#[^\r\n]*)?\r?\n)+)')
if (-not $scanTailMatrixMatch.Success) {
  throw "derive-suites: could not locate the scan-tail job's 'matrix: suite:' list in $selfWorkflowPath -- cross-check parser is out of sync with the file format"
}
$scanTailSuites = [regex]::Matches($scanTailMatrixMatch.Groups['items'].Value, '-\s*(?<name>[^\s#]+)') |
  ForEach-Object { $_.Groups['name'].Value }
if ($scanTailSuites.Count -eq 0) {
  throw "derive-suites: parsed zero suites from the scan-tail job's matrix -- treating as a parse failure"
}

$matrixSuitesSet = [System.Collections.Generic.HashSet[string]]::new([string[]]$matrixSuites)
$scanTailSuitesSet = [System.Collections.Generic.HashSet[string]]::new([string[]]$scanTailSuites)
$onlyInDeriveMatrix = $matrixSuites | Where-Object { -not $scanTailSuitesSet.Contains($_) }
$onlyInScanTailMatrix = $scanTailSuites | Where-Object { -not $matrixSuitesSet.Contains($_) }
if ($onlyInDeriveMatrix.Count -gt 0 -or $onlyInScanTailMatrix.Count -gt 0) {
  $driftMsg = "derive-suites: '`$matrixSuites' (this script) and the scan-tail job's own matrix have drifted apart -- these two lists MUST be kept identical.`n"
  if ($onlyInDeriveMatrix.Count -gt 0) {
    $driftMsg += "  in derive-suites `$matrixSuites but MISSING from the scan-tail job matrix: $($onlyInDeriveMatrix -join ', ')`n"
  }
  if ($onlyInScanTailMatrix.Count -gt 0) {
    $driftMsg += "  in the scan-tail job matrix but MISSING from derive-suites `$matrixSuites: $($onlyInScanTailMatrix -join ', ')`n"
  }
  throw $driftMsg
}
Write-Host "matrix cross-check OK: $($matrixSuites.Count) suites identical in derive-suites `$matrixSuites and the scan-tail job matrix"

# Explicit skip list -- every entry MUST carry a ledger reason.
# Additions require a ledger entry (see the workflow header
# comment); this is the pressure valve, not a place to silence
# surprises. The three reactivated audit suites (A2a_atomicir,
# A2a_chokepoint, N2_kindgate -- switched from staticRead to
# runtime readFile to dodge MSVC C2026) are deliberately NOT
# skip-listed: they should work on mingw.
#
# A1 adjudication (walker v116): the three suites this list used
# to carry as "next-round seed" (S3_strindex, S10b_strconv,
# A1_bitwise) were adjudicated -- all three were genuine engine
# defects, not stale pins, and are fixed at HEAD (S3's `.high`
# occluded by the A0 low/high-on-type gate; S10b's `parseFloat`
# degrade-placeholder kind mismatch masking its own classified
# error as weInternalWalkerFault; A1 cell 6's same-width int
# reinterpret mis-scoped as a B2 decline). All three now join the
# derived corpus below instead of this list.
#
# Bucket-2 opening fix-slice (walker v120): tsymex_phase15_C4_hof
# and tsymex_phase15_C6_smoke were adjudicated -- both red tests in
# each (C4-1/C4-1b; the two matching C6 smoke twins) were the SAME
# genuine engine defect (N29: `lowerSeqLit`'s empty-literal
# placeholder used an inert Bool-sorted backing array even for
# BACKED element types, so `.add`-mutating a `seq[int]` built from
# `@[]` hit a Z3 domain-sort mismatch on the first store -- see
# `symexWalkerVersion`'s own doc comment for the full writeup), now
# fixed at HEAD. Both suites join the derived corpus below instead
# of this list.
# RFC-0005 S8t: tsymex_snd3_6_equality_loop, the last entry, is retired.
# It was listed as a backend-invariant non-termination (one Z3 query
# grinding on c and cpp) that would take a whole shard down with it,
# unattributed, because a sharded job had no per-suite timeout. Neither
# holds now: the suite passes all 3 checks on Linux in under 65 s on c and
# cpp (26-49 s c, 43-62 s cpp, under sweep load), and S8r's per-suite
# watchdog (scripts/run-ci-suite.ps1, 240 s) bounds a suite in the corpus
# shards and names it if it dies. It joins the derived corpus; the next
# symex-mingw run is its Windows verification, and a hang there shows up as
# that one suite's watchdog kill, not a lost runner.
$skipReasons = [ordered]@{}

# Sanity: matrix/skip entries must actually exist in the nimble
# task (guards against stale references as suites get renamed or
# removed).
$allSet = [System.Collections.Generic.HashSet[string]]::new([string[]]$allTsymex)
foreach ($m in $matrixSuites) {
  if (-not $allSet.Contains($m)) { throw "derive-suites: matrix suite '$m' is not present in nelli.nimble's test task" }
}
foreach ($s in $skipReasons.Keys) {
  if (-not $allSet.Contains($s)) { throw "derive-suites: skip-listed suite '$s' is not present in nelli.nimble's test task" }
}

$excludeSet = [System.Collections.Generic.HashSet[string]]::new([string[]]($matrixSuites + [string[]]$skipReasons.Keys))
$corpus = $allTsymex | Where-Object { -not $excludeSet.Contains($_) } | Sort-Object

if ($corpus.Count -lt 150) {
  throw "derive-suites: derived corpus has only $($corpus.Count) suites (floor 150) -- likely a parse failure, failing loudly instead of running an empty/truncated CI leg"
}

$accountedFor = $matrixSuites.Count + $skipReasons.Count + $corpus.Count
if ($accountedFor -ne $allTsymex.Count) {
  throw "derive-suites: accounting mismatch -- $($allTsymex.Count) total tsymex_* suites vs $accountedFor accounted for (matrix + skip + corpus)"
}

# Round-robin by index into $shardCount shards, deterministic given the
# sorted corpus.
#
# RFC-0005 S8aj: 8 shards, was 3. At 3, the slowest shard's run step took
# 44-60 min against the corpus job's 60-minute limit (runs 36807797996,
# 36808365118 and 36785819850: 56.8, 59.4 and 56.6 min), and a shard the
# limit cancels reports nothing for the suites it had not reached -- a
# failure there is hidden, not reported. A suite costs its compile plus its
# run, and the compile dominates (run 36808365118: 394 suites, 157.8 min
# in all), so the round-robin's shards stay even: replayed on that run's
# per-suite times, 8 shards come to 18.0-20.9 min each. The same runner
# class varies by up to ~1.7x between runs of the same shard (shard 1:
# 31.9 min at 5f77981, 54.5 min at 782e9c1), which 8 absorbs with the
# limit still well away. The corpus job checks the headroom itself (its
# `Run shard` step prints a timing summary, fails past 40 min, and past 48
# min stops and names the suites it did not run); raise this number when
# that check fires. The workflow's matrix is `shard_ids` (below), so the
# count is written here alone.
#
# RFC-0005 batch 6: 10 shards, was 8. With 8, the corpus had grown to 58
# suites a shard, and five shards of symex-mingw run 37159787233
# (a8f0970) failed the 40-min check: 40.1, 41.4, 41.6, 43.7 and 44.8 min,
# every suite run. 10 shards take that to about 47 suites
# each, ~33-36 min on those times, below the check again.
#
# RFC-0005 batch 7: 12 shards, was 10. symex-mingw run 37179549697
# (5019bfa) ran 476 suites in 332.2 shard-minutes (batch 6: 295.6), and
# shard 5 failed the 40-min check at 40.5 min, every suite run. 12 shards
# take that to about 40 suites each, ~28 min on average.
#
# RFC-0005 batch 10: 14 shards, was 12. symex-mingw run 41564520439
# (cecbe04) had 48 suites a shard, its corpus jobs took 27-41 min, and
# shard 3 failed the 40-min check at 40.2 min, every suite run. 14 shards
# take that to about 41 suites each, ~32 min for the jobs that took 37.
#
# RFC-0005 batch 11: 17 shards, was 14. S8cq and S8cn add 38 suites; symex-mingw
# run 41662148312 (4ccf94e) had 47 suites a shard, and shards 3 and 10 failed
# the 40-min check at 41.1 min, every suite run.
#
# RFC-0005 S8cm: shards are placed by measured time, and their number
# follows from it. scripts/ci-suite-seconds.tsv holds each suite's measured
# compile plus run time on this leg (refreshed by scripts/ci-suite-times.py
# from a run's log; the table now comes from symex-mingw run 51493468129, which
# measured 1677 of the 1696 corpus suites; the 19 it did not reach keep their
# earlier values). The suites go longest first, each into the shard with the
# least time so far.
#
# The count is the headroom rule the fuzzer-msvc walker leg uses
# (scripts/shard-walker-tests.py):
#     shards >= ceil(total measured min / (budget / 1.4))
# where budget is the corpus job's `$budgetMin` (40), read from
# symex-mingw.yaml, not the 60-minute job limit: past `$budgetMin` the job
# fails even if every suite is green, so that is the time a shard has. 1.4
# lets a shard run 40% over its prediction before the check bites. A suite
# the table does not list counts at the table's mean. A fixed target (23 min)
# and a floor (17 shards) came before this; the table then covered only 1284
# of 1696 suites and its times were low, so shards finished at about 1.8x the
# plan (run 51493468129: 28 of 38 failed shards over 40 min, 9 red only on
# that check, 19 suites NOT RUN at the 48-min stop). Never raise `$budgetMin`
# or the job timeout to make a plan fit; the count rises instead.
# gh-gate: a dispatch may narrow the corpus to the suites matching a regex
# (NELLI_TESTS_REGEX; empty on push). Applied after the floor and the
# accounting above, which judge the FULL derived set, so a narrowed run
# cannot hide a parse failure. A regex matching nothing fails loudly.
if ($env:NELLI_TESTS_REGEX) {
  $corpus = @($corpus | Where-Object { $_ -match $env:NELLI_TESTS_REGEX })
  if ($corpus.Count -eq 0) {
    throw "derive-suites: tests_regex '$($env:NELLI_TESTS_REGEX)' matches no corpus suite"
  }
  Write-Host "tests_regex narrowed the corpus to $($corpus.Count) suites"
}

$headroom = 1.4
$budgetMatch = [regex]::Match($selfText, '\$budgetMin\s*=\s*(?<m>\d+)')
if (-not $budgetMatch.Success) {
  throw "derive-suites: could not read `$budgetMin from $selfWorkflowPath -- the shard-count rule is out of sync with the file"
}
$budgetMin = [int]$budgetMatch.Groups['m'].Value
$timesPath = Join-Path $RepoRoot 'scripts/ci-suite-seconds.tsv'
$measured = @{}
if (Test-Path $timesPath) {
  foreach ($line in Get-Content $timesPath) {
    if ($line -match '^\s*#' -or -not $line.Trim()) { continue }
    $f = $line -split "`t"
    $measured[$f[0]] = [double]::Parse($f[1], [System.Globalization.CultureInfo]::InvariantCulture)
  }
}
$known = @($corpus | Where-Object { $measured.ContainsKey($_) } | ForEach-Object { $measured[$_] } | Sort-Object)
$defaultSec = if ($known.Count -gt 0) { ($known | Measure-Object -Average).Average } else { 45.0 }
$estSec = @{}
foreach ($s in $corpus) {
  $estSec[$s] = if ($measured.ContainsKey($s)) { $measured[$s] } else { $defaultSec }
}
$totalSec = ($corpus | ForEach-Object { $estSec[$_] } | Measure-Object -Sum).Sum
$shardCount = [math]::Max(1, [int][math]::Ceiling($totalSec / 60.0 / ($budgetMin / $headroom)))
$untimed = @($corpus | Where-Object { -not $measured.ContainsKey($_) })
Write-Host ("corpus: {0:N1} measured min over {1} suites ({2} untimed, counted at the mean {3:N1} s): {4} shards = ceil(total / ({5} / {6}))" -f `
  ($totalSec / 60.0), $corpus.Count, $untimed.Count, $defaultSec, $shardCount, $budgetMin, $headroom)

$shards = @()
$loads = New-Object 'double[]' $shardCount
for ($i = 0; $i -lt $shardCount; $i++) {
  $shards += ,(New-Object 'System.Collections.Generic.List[string]')
}
# Longest first; ties by name, so the placement is deterministic.
$ordered = $corpus | Sort-Object -Property @{ Expression = { $estSec[$_] }; Descending = $true }, @{ Expression = { $_ }; Ascending = $true }
foreach ($s in $ordered) {
  $best = 0
  for ($i = 1; $i -lt $shardCount; $i++) {
    if ($loads[$i] -lt $loads[$best]) { $best = $i }
  }
  $shards[$best].Add($s)
  $loads[$best] += $estSec[$s]
}
# The longest shard must fit the budget the corpus job enforces.
$maxLoadMin = ($loads | Measure-Object -Maximum).Maximum / 60.0
if ($maxLoadMin -gt $budgetMin) {
  throw ("derive-suites: the longest shard is predicted at {0:N1} min, over the {1}-min budget" -f $maxLoadMin, $budgetMin)
}
# Each shard runs its suites in name order.
for ($i = 0; $i -lt $shardCount; $i++) {
  $sorted = @($shards[$i] | Sort-Object)
  $shards[$i] = New-Object 'System.Collections.Generic.List[string]'
  foreach ($s in $sorted) { $shards[$i].Add($s) }
}

Write-Host "=== derive-suites accounting ==="
Write-Host "total tsymex_* suites in nelli.nimble : $($allTsymex.Count)"
Write-Host "scan-tail matrix (explicit)           : $($matrixSuites.Count)"
Write-Host "skip list (annotated)                 : $($skipReasons.Count)"
Write-Host "derived corpus (shard-eligible)       : $($corpus.Count)"
for ($i = 0; $i -lt $shardCount; $i++) {
  Write-Host ("  shard {0} : {1} suites, {2:N1} min measured" -f $i, $shards[$i].Count, ($loads[$i] / 60.0))
}
Write-Host ""
Write-Host "skip list:"
foreach ($k in $skipReasons.Keys) { Write-Host "  $k -- $($skipReasons[$k])" }

$shardsObj = [ordered]@{}
for ($i = 0; $i -lt $shardCount; $i++) {
  if ($shards[$i].Count -eq 0) {
    throw "derive-suites: shard $i is empty -- $shardCount shards for $($corpus.Count) suites"
  }
  $shardsObj["$i"] = @($shards[$i])
}
$shardsJson = $shardsObj | ConvertTo-Json -Compress -Depth 5
$shardIdsJson = ConvertTo-Json -Compress @(0..($shardCount - 1))

if ($env:GITHUB_OUTPUT) {
  "shards_json=$shardsJson" >> $env:GITHUB_OUTPUT
  "shard_ids=$shardIdsJson" >> $env:GITHUB_OUTPUT
} else {
  # Local/dev run (no GITHUB_OUTPUT env var): print instead of writing to
  # the (nonexistent) GitHub Actions output file, same output contract
  # otherwise -- a developer can pipe/inspect this directly.
  Write-Host ""
  Write-Host "shards_json (no `$env:GITHUB_OUTPUT set -- printing instead of writing to it):"
  Write-Output $shardsJson
  Write-Host "shard_ids:"
  Write-Output $shardIdsJson
}
