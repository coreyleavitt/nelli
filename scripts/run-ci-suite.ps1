<#
.SYNOPSIS
  Builds and runs one symex suite on the Windows CI leg under a wall-clock
  and memory watchdog.

.DESCRIPTION
  RFC-0005 S8r. `corpus (shard 2)` of symex-mingw lost its runner ("The
  hosted runner lost communication with the server") at 6772146, 8b9e4b4
  and 5dc201f. A lost runner uploads no step log, so the suite that starved
  it could not be named. This wrapper keeps a single suite from taking the
  runner down with it:

    - the suite is compiled first (`nim c`), then its binary is started as a
      child process and polled every 2 s;
    - past -TimeoutSec of wall clock, or once the child's peak working set
      passes -MaxWorkingSetMB, the child is killed and the suite is reported
      as failed with the reason, so the shard step still finishes and
      uploads its log;
    - every suite prints one `<== <suite> rc=... wall=... peakWS=...` line,
      so a green run also records where the shard's time and memory go.

  A nonzero exit prints the code in decimal and hex with the NTSTATUS name
  for the common OS exceptions, and the last 40 output lines
  (scripts/ci-exit-report.ps1).

  Exit code: the suite's own exit code, 124 on a wall-clock kill, 125 on a
  memory kill, or the compiler's exit code on a build failure.

.PARAMETER Suite
  Test file stem under tests/ (e.g. tsymex_r6_b3_scanpair).
.PARAMETER TimeoutSec
  Wall-clock limit for the test binary (compile time excluded).
.PARAMETER MaxWorkingSetMB
  Peak working-set limit for the test binary, in MB.
.PARAMETER ExtraNimArgs
  Additional `nim c` arguments (e.g. -d:symexCiLeanB5).
.PARAMETER Cc
  The C compiler: gcc (the symex-mingw default) or vcc (the CI-B symex-msvc
  leg, which needs cl.exe on PATH from vcvars64). vcc links an 8 MB main
  stack with /STACK where gcc uses -Wl,--stack.
.PARAMETER NimCache
  A nimcache directory to build in, shared by the suites of one shard
  (RFC-0005 S8cm). Empty: nim's default, one directory per suite.
#>
param(
  [Parameter(Mandatory = $true)][string]$Suite,
  [int]$TimeoutSec = 240,
  [int]$MaxWorkingSetMB = 6144,
  [string[]]$ExtraNimArgs = @(),
  [string]$NimCache = '',
  [ValidateSet('gcc', 'vcc')][string]$Cc = 'gcc'
)

$ErrorActionPreference = 'Stop'

Write-Host "==> $Suite"
if ($NimCache) { $ExtraNimArgs = @("--nimcache:$NimCache") + $ExtraNimArgs }
# -Wl,--stack: link an 8 MB main-thread stack (Linux parity). Windows
# defaults to 1 MB, and deep walker/Z3 recursion intermittently overflowed it
# as a silent crash (catalog #11 class).
$stackFlag = if ($Cc -eq 'vcc') { '--passL:/link /STACK:8388608' } else { '--passL:-Wl,--stack,8388608' }
nim c "--cc:$Cc" --threads:on --hints:off --colors:off `
  --path:src --path:_deps/z3/src --path:_deps/softlink/src `
  --cincludes:C:/z3/include `
  $stackFlag @ExtraNimArgs "tests/$Suite.nim"
if ($LASTEXITCODE -ne 0) {
  Write-Host "<== $Suite rc=$LASTEXITCODE (compile failed)"
  exit $LASTEXITCODE
}

$exe = Join-Path (Get-Location) "tests/$Suite.exe"
. (Join-Path $PSScriptRoot 'ci-exit-report.ps1')
$sw = [System.Diagnostics.Stopwatch]::StartNew()
# The child's stdout/stderr go to files that this loop streams to the step log
# as they grow, so the last lines are kept for a failure report (the files are
# read, never held open). A suite that dies before a flush loses that text
# exactly as it would on the console.
$outFile = [System.IO.Path]::GetTempFileName()
$errFile = [System.IO.Path]::GetTempFileName()
$pos = @{ out = 0L; err = 0L }
$ring = [System.Collections.Generic.Queue[string]]::new()
$partial = @{ out = ''; err = '' }
function Pump([string]$key, [string]$path) {
  $fs = $null
  try {
    $fs = [System.IO.File]::Open($path, 'Open', 'Read', 'ReadWrite')
    if ($fs.Length -le $pos[$key]) { return }
    [void]$fs.Seek($pos[$key], 'Begin')
    $buf = New-Object byte[] ($fs.Length - $pos[$key])
    $n = $fs.Read($buf, 0, $buf.Length)
    $pos[$key] += $n
    $text = $partial[$key] + [System.Text.Encoding]::UTF8.GetString($buf, 0, $n)
    $lines = $text -split "`r?`n", -1
    $partial[$key] = $lines[-1]
    for ($i = 0; $i -lt $lines.Count - 1; $i++) {
      Write-Host $lines[$i]
      $ring.Enqueue($lines[$i])
      while ($ring.Count -gt 40) { [void]$ring.Dequeue() }
    }
  } finally { if ($fs) { $fs.Dispose() } }
}
function PumpAll {
  Pump 'out' $outFile
  Pump 'err' $errFile
  foreach ($k in 'out', 'err') {
    if ($partial[$k]) {
      Write-Host $partial[$k]
      $ring.Enqueue($partial[$k]); while ($ring.Count -gt 40) { [void]$ring.Dequeue() }
      $partial[$k] = ''
    }
  }
}
$p = Start-Process -FilePath $exe -NoNewWindow -PassThru `
  -RedirectStandardOutput $outFile -RedirectStandardError $errFile
# Touch the handle now: without it, ExitCode reads back as $null after exit.
$null = $p.Handle
$killed = ''
$peakMB = 0
while (-not $p.WaitForExit(2000)) {
  Pump 'out' $outFile
  Pump 'err' $errFile
  $p.Refresh()
  $peakMB = [math]::Max($peakMB, [math]::Round($p.PeakWorkingSet64 / 1MB))
  if ($peakMB -gt $MaxWorkingSetMB) {
    $killed = "memory: peak working set ${peakMB} MB > ${MaxWorkingSetMB} MB"
  } elseif ($sw.Elapsed.TotalSeconds -gt $TimeoutSec) {
    $killed = "wall clock: over ${TimeoutSec} s"
  }
  if ($killed) {
    Stop-Process -Id $p.Id -Force -ErrorAction SilentlyContinue
    $p.WaitForExit()
    break
  }
}
PumpAll
Remove-Item $outFile, $errFile -Force -ErrorAction SilentlyContinue
$wall = [math]::Round($sw.Elapsed.TotalSeconds, 1)
# The peak working set is the largest value polled while the suite ran
# (Windows reports 0 once the process has exited), so a suite that exits
# before the first 2 s poll has none.
$peak = if ($peakMB -gt 0) { "${peakMB}MB" } else { 'n/a' }
if ($killed) {
  $rc = if ($killed.StartsWith('memory')) { 125 } else { 124 }
  Write-Host "<== $Suite rc=$rc wall=${wall}s peakWS=$peak KILLED ($killed)"
  exit $rc
}
$rc = $p.ExitCode
Write-Host "<== $Suite rc=$rc wall=${wall}s peakWS=$peak"
if ($rc -ne 0) { Write-TestFailure -Name $Suite -Code $rc -Tail @($ring) -Phase run }
exit $rc
