## RFC-0016 K9d (W-54, F-03): no verdict suite without a native pin.
##
## A symex suite that asserts a definite verdict (`sxSat`, `sxUnsat`,
## `sxRaised`) and never runs its SUT natively states a claim nothing checks.
## F-03 counted 481 such suites at 83c1d304; K9d pins them by family through
## `pinFind` (s8cu_helpers.nim), which reproduces each definite verdict
## natively and writes a K9 record.
##
## The census. A SUITE is a `tests/tsymex_*.nim` file. It is VERDICT-ASSERTING
## when its code (comments stripped) names `sxSat`, `sxUnsat` or `sxRaised`.
## It is PINNED when its code uses a native idiom: a K9 verb (`pinFind`,
## `pinExact`, `pinCrash`, `pinNever`, `pinCap`, `pinUndefined`,
## `pinRefused`), the shared native helpers (`nativeHits`, `nativeRun`,
## `native(`), the capture frame (`symexCaptureBegin`), the engine's replay
## (`replayWitness`, `assertCoveredBy`, `viaCovered`), or a child process
## (`execCmd`, `startProcess`, `nim c`, `prepareProbe`). F-03's idiom list,
## plus the K9 verbs that postdate it. The census is per file: a pinned suite
## may still hold an unpinned call (`pinFind` returns a decline unpinned).
##
## A suite's code includes the files it `include`s (a fixture is its text).
##
## EXEMPT (K9d-12): a verdict suite with no native truth to pin, by a reason
## that names why: its verdict words are not a claim about a Nim program (a
## log line's text, a hand-built IR program with no source), or its pins are
## made by code it generates. An exemption is permanent and checked: an exempt
## suite that stops asserting a verdict, or becomes pinned, fails, so the list
## holds only what is still true.
##
## WITNESS GRANULARITY (K9d-witness). Pinned somewhere is not pinned
## everywhere: a suite passes the file census on one replayed sibling while
## its other SAT checks state a witness no native run confirmed. A SAT CHECK is
## a `check`/`require`/`doAssert`/`assert` line asserting `X.status == sxSat`
## (or `in {.., sxSat, ..}`). It is REPLAYED when the result `X` was bound
## from a K9 verb (`pinFind`, `pinExact`, ..), or when the statement block
## holding the check, from `X`'s binding to its next rebinding, applies a
## native idiom (`nativeHits`, `replayWitness`, ..) to `X`. A SAT check that
## cannot be replayed says why inline: a `# k9d-witness: <reason>` comment on
## the check's line or the line above (the program is not executable, the
## witness is symbolic-only by design). No list, no ceiling: the count is 0.
##
## THE RATCHET. `ceiling` is the number of unpinned verdict suites allowed,
## exemptions apart. It only falls: the test fails above it (a new unpinned
## verdict suite) and below it (a suite was pinned and the ceiling did not
## follow).
import std/[unittest, os, strutils, algorithm]

const
  ceiling = 0
  exempt = [
    ("tsymex_0016_d3b_walklog.nim",
     "its verdict words are the walk-units log's text (`renderWalkUnits`): " &
     "it runs no SUT, so no native run can disagree"),
    ("tsymex_0016_k8a_gen.nim",
     "the generator's own suite: every generated program is pinned by the " &
     "`pinExactImpl` call `s0016_k8a_gen` writes into its source; the " &
     "verdict words here are record fields of planted fixtures"),
    ("tsymex_0016_k8b_pairs.nim",
     "it runs no walk: its verdict words are the `walker` field of a " &
     "planted record fixture (`pvExact`, \"sxSat\"), a string the pairwise " &
     "figure reads, so there is no SUT to run natively"),
    ("tsymex_rfc0005_s1_lattice.nim",
     "its one verdict is on a hand-built `SymexProgram` (a bare target node), " &
     "an IR with no Nim source, so there is no native program to run; the " &
     "rest is a source scan")]
  testsDir = currentSourcePath().parentDir()
  verdictWords = ["sxSat", "sxUnsat", "sxRaised"]
  idioms = ["pinFind", "pinExact", "pinCrash", "pinNever", "pinCap",
            "pinUndefined", "pinRefused", "nativeHits", "nativeRun",
            "native(", "symexCaptureBegin", "replayWitness",
            "assertCoveredBy", "viaCovered", "execCmd", "startProcess",
            "nim c", "prepareProbe"]

proc codeOf(text: string): string =
  ## `text` without full-line or trailing comments (a `#` outside a string).
  for line in text.splitLines():
    var inStr = false
    var cut = line.len
    for i, c in line:
      if c == '"': inStr = not inStr
      elif c == '#' and not inStr:
        cut = i
        break
    result.add line[0 ..< cut]
    result.add '\n'

proc hasWord(code, w: string): bool =
  var i = code.find(w)
  while i >= 0:
    let before = i == 0 or code[i - 1] notin IdentChars
    let j = i + w.len
    let after = j >= code.len or code[j] notin IdentChars
    if before and after: return true
    i = code.find(w, i + 1)

proc assertsVerdict*(text: string): bool =
  let code = codeOf(text)
  for w in verdictWords:
    if hasWord(code, w): return true

proc pinned*(text: string): bool =
  let code = codeOf(text)
  for w in idioms:
    if w in code: return true

proc withIncludes*(text, dir: string): string =
  ## `text` and, after it, every file it `include`s from `dir` (one level:
  ## a fixture includes nothing).
  result = text
  for line in codeOf(text).splitLines():
    let l = line.strip()
    if l.startsWith("include "):
      for part in l["include ".len .. ^1].split(','):
        let f = dir / (part.strip() & ".nim")
        if fileExists(f): result.add "\n" & readFile(f)

const
  pinVerbs = ["pinFind", "pinExact", "pinCrash", "pinNever", "pinCap",
              "pinUndefined", "pinRefused"]
  replayIdioms = ["nativeHits", "nativeRun", "native(", "symexCaptureBegin",
                  "replayWitness", "assertCoveredBy", "viaCovered", "execCmd",
                  "startProcess", "prepareProbe"]
  checkWords = ["check", "require", "doAssert", "assert"]

proc scrub(line: string): string =
  ## `line` without a trailing comment, string contents blanked.
  var inStr = false
  for c in line:
    if c == '"':
      inStr = not inStr
      result.add c
    elif inStr: result.add ' '
    elif c == '#': break
    else: result.add c

proc scrubLines*(text: string): seq[string] =
  ## `scrub` of every line; the lines of a multi-line triple-quoted string
  ## (generated source, a fixture's text) are blank.
  var inTriple = false
  for line in text.splitLines():
    if inTriple:
      result.add ""
      if line.count("\"\"\"") mod 2 == 1: inTriple = false
    else:
      result.add scrub(line)
      if line.count("\"\"\"") mod 2 == 1: inTriple = true

proc indentOf(s: string): int =
  while result < s.len and s[result] == ' ': inc result

proc isBlank(s: string): bool = s.strip().len == 0

proc hasAny(code: string; words: openArray[string]): bool =
  for w in words:
    if w in code: return true

proc satSubject*(code: string): tuple[sat: bool, subject: string] =
  ## Whether `code` is a check asserting `<subject>.status` is sat. The
  ## subject is an identifier, or empty when the status is an expression's.
  var named = false
  for w in checkWords:
    if hasWord(code, w): named = true
  if not named or hasWord(code, "not"): return   # a negation asserts no sat
  var i = code.find(".status")
  while i >= 0:
    var j = i + ".status".len
    if j >= code.len or code[j] notin IdentChars:
      while j < code.len and code[j] == ' ': inc j
      let rest = code[j .. ^1]
      if (rest.startsWith("==") or rest.startsWith("in ")) and
         hasWord(rest, "sxSat"):
        var k = i
        while k > 0 and code[k - 1] in IdentChars: dec k
        return (true, code[k ..< i])
    i = code.find(".status", i + 1)

proc bindsIdent(code, x: string): bool =
  let t = code.strip()
  if t.startsWith("let (") or t.startsWith("var ("):
    if hasWord(code, x): return true
  elif t.startsWith("for "):
    let p = t.find(" in ")      # the loop variables, not the iterable
    if hasWord(if p >= 0: t[0 ..< p] else: t, x): return true
  var i = code.find(x)
  while i >= 0:
    var j = i + x.len
    if (i == 0 or code[i - 1] notin IdentChars) and
       (j >= code.len or code[j] notin IdentChars):
      while j < code.len and code[j] == ' ': inc j
      if j < code.len and code[j] == '=' and
         not (j + 1 < code.len and code[j + 1] in {'=', '>'}): return true
      if j < code.len and code[j] == ':' and " = " in code[j .. ^1]: return true
    i = code.find(x, i + 1)

proc bindingText(L: seq[string]; j: int): string =
  ## The statement binding at line `j`: its continuation lines, or for a
  ## `for`, its header up to the colon.
  result = L[j]
  if L[j].strip().startsWith("for "):
    var k = j
    while k < L.len and not L[k].strip().endsWith(":"):
      inc k
      if k < L.len: result.add "\n" & L[k]
  else:
    var k = j + 1
    while k < L.len and (isBlank(L[k]) or indentOf(L[k]) > indentOf(L[j])):
      result.add "\n" & L[k]
      inc k

proc declineReason(raw: seq[string]; i: int): string =
  ## The reason of a `# k9d-witness: <reason>` on line `i` or the line above.
  for k in [i, i - 1]:
    if k < 0: continue
    let p = raw[k].find("k9d-witness:")
    if p >= 0 and '#' in raw[k][0 ..< p]:
      return raw[k][p + "k9d-witness:".len .. ^1].strip()

proc unreplayedSat*(text: string): seq[int] =
  ## The 1-based lines of the SAT checks in `text` no native run confirms.
  let raw = text.splitLines()
  let L = scrubLines(text)
  for i in 0 ..< L.len:
    let (sat, x) = satSubject(L[i])
    if not sat: continue
    if declineReason(raw, i).len >= 12: continue
    if x.len == 0:
      if not hasAny(L[i], pinVerbs): result.add i + 1
      continue
    var lo = i       # the block from `x`'s binding on
    var replayed = false
    var j = i
    while j >= 0 and j > i - 80:
      if bindsIdent(L[j], x):
        replayed = hasAny(bindingText(L, j), pinVerbs)
        lo = j
        break
      dec j
    if replayed: continue
    let ind = indentOf(L[i])
    var a = i
    while a > lo and (isBlank(L[a - 1]) or indentOf(L[a - 1]) >= ind): dec a
    var b = i + 1
    while b < L.len and (isBlank(L[b]) or indentOf(L[b]) >= ind) and
          not bindsIdent(L[b], x): inc b
    for k in a ..< b:
      if hasAny(L[k], replayIdioms) and hasWord(L[k], x): replayed = true
    if not replayed: result.add i + 1

proc isExempt(name: string): bool =
  for (f, _) in exempt:
    if f == name: return true

proc unpinnedVerdict(f: string): bool =
  let t = withIncludes(readFile(f), testsDir)
  assertsVerdict(t) and not pinned(t)

proc census(): seq[string] =
  var files: seq[string]
  for f in walkFiles(testsDir / "tsymex_*.nim"): files.add f
  files.sort()
  for f in files:
    if unpinnedVerdict(f) and not isExempt(f.extractFilename):
      result.add f.extractFilename

proc unreplayedCensus(): seq[string] =
  var files: seq[string]
  for f in walkFiles(testsDir / "tsymex_*.nim"): files.add f
  files.sort()
  for f in files:
    if isExempt(f.extractFilename): continue
    for ln in unreplayedSat(withIncludes(readFile(f), testsDir)):
      result.add f.extractFilename & ":" & $ln

suite "K9d: every verdict suite runs its SUT natively":
  test "the census reads the shapes it claims to":
    check assertsVerdict("check r.status == sxSat\n")
    check assertsVerdict("check r.status in {sxUnsat, sxUnknown}\n")
    # (spelt in two parts: K9c's census reads a whole source line as a
    # decline assertion)
    check not assertsVerdict("check r.status " & "== sxUnknown\n")
    check not assertsVerdict("# check r.status == sxSat\n")
    check not assertsVerdict("check r.status == sxSatX\n")
    check pinned("let r = pinFind(f, tLabel(\"hit\"))\n")
    check pinned("discard pinExact(f, k)\n")
    check pinned("let h = nativeHits(f(3))\n")
    check not pinned("# pinFind(f)\nlet r = symexFind(f, tLabel(\"hit\"))\n")

  test "an included fixture is part of the suite's code":
    let dir = getTempDir() / ("k9d_census_" & $getCurrentProcessId())
    createDir(dir)
    writeFile(dir / "fx.nim", "let r = pinFind(f, tLabel(\"hit\"))\n")
    let t = withIncludes("include fx\ncheck r.status == sxSat\n", dir)
    check assertsVerdict(t) and pinned(t)
    check not pinned(withIncludes("# include fx\ncheck r.status == sxSat\n", dir))
    removeDir(dir)

  test "every exemption is still an unpinned verdict suite, with a reason":
    for (f, why) in exempt:
      checkpoint f
      check fileExists(testsDir / f)
      check unpinnedVerdict(testsDir / f)   # pinned or verdict-free: drop it
      check why.len > 0

  test "no verdict suite is left without a native pin, ratcheted":
    let found = census()
    if found.len != ceiling:
      checkpoint "unpinned verdict suites (" & $found.len & "): " &
                 found.join(" ")
    check found.len <= ceiling   # a new unpinned verdict suite
    check found.len >= ceiling   # suites were pinned: lower `ceiling` to match


suite "K9d-witness: every SAT check is confirmed by a native run":
  test "the classifier reads the shapes it claims to":
    let x = "r.status == sxSat"
    check unreplayedSat("let r = symexFind(f, tLabel(\"a\"))\ncheck " & x & "\n") == @[2]
    check unreplayedSat("let r = pinFind(f, tLabel(\"a\"))\ncheck " & x & "\n").len == 0
    check unreplayedSat("let r = symexFind(f, t)\ncheck " & x &
                        "\ncheck \"hit\" in nativeHits(f(r.witness[0]))\n").len == 0
    # a replay of another result does not confirm this one
    check unreplayedSat("let r = symexFind(f, t)\ncheck " & x &
                        "\ncheck 1 in nativeHits(f(q.witness[0]))\n") == @[2]
    # a rebinding ends the block the replay is searched in
    check unreplayedSat("let r = symexFind(f, t)\ncheck " & x &
                        "\nlet r = symexFind(g, t)\ncheck " & x &
                        "\ncheck 1 in nativeHits(g(r.witness[0]))\n") == @[2]
    check unreplayedSat("for (n, r) in [(1, pinExact(f, k))]:\n  check " & x & "\n").len == 0
    check unreplayedSat("check pinFind(f, t).status == sxSat\n").len == 0
    check unreplayedSat("check symexFind(f, t).status == sxSat\n") == @[1]
    check unreplayedSat("let r = symexFind(f, t)\nif " & x & ":\n  discard\n").len == 0
    check unreplayedSat("let r = symexFind(f, t)\ncheck r.status != sxSat\n").len == 0
    check unreplayedSat("let r = symexFind(f, t)\ncheck not (" & x & ")\n").len == 0
    check unreplayedSat("let r = pinFind(f, t)\nfor x in [r]:\n  check x.status == sxSat\n") == @[3]
    check unreplayedSat("let s = \"check " & x & "\"\n").len == 0
    check unreplayedSat("let s = \"\"\"\ncheck " & x & "\n\"\"\"\n").len == 0
    check unreplayedSat("let r = symexFind(f, t)\ncheck " & x &
                        "  # k9d-witness: the program is not executable\n").len == 0
    check unreplayedSat("let r = symexFind(f, t)\ncheck " & x &
                        "  # k9d-witness: n/a\n") == @[2]

  test "no SAT check is left without a native replay":
    let found = unreplayedCensus()
    if found.len > 0:
      checkpoint "unreplayed SAT checks (" & $found.len & "): " &
                 found.join(" ")
    check found.len == 0
