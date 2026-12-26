## RFC-0016 WIN-F1 -- a regex call on a LITERAL subject past `limitReach`'s
## safe length ends on every supported Z3.
##
## `tsymex_0016_crh09_harvest` pins that `match(bigSubject, re"(a|b)*c")` over a
## 100000-byte literal declines by name ("machine stack"). On Z3 4.13.4 the
## walk never reached that decline: the call was lowered to a `str.in_re` over
## the whole literal, and `guardLiteral`'s `Z3_simplify` of the guard
## `k == 1 or <that membership>` ran past 600 s (the Windows legs burned about
## 21 minutes, then `beSolverUndef`); the simplifier polls no rlimit. Z3 5.1
## folds it at once. The call is now read at its no-limit value
## (`literalPastSafe`), a fresh constant the limit world still reads, so the
## term holds no membership over the literal.
##
## WIN-F1f: a call that Nim does not evaluate on the witness is not a crash.
## `k == 1 or <call>(bigSubject, ..)` never runs the call at k == 1 (`or`
## short-circuits), so the five shapes of that form (hit, startsWith, find,
## contains, anchored find) are a trusted `sxSat` with the witness k == 1,
## judged natively by `pinFind`; the walker stamps each over-safe call site with
## the path condition under which it is evaluated (`RegexLimitSite.evalCond`)
## and lets a SAT model stand when that condition is false for every such site.
## The old pins asserted a machine-stack decline for them: conservative, not
## correct. Each decline moved to a twin whose call is evaluated on every
## path to the target (`<call> or k == 1`, `k != 1 and <call>`), which still
## declines by name, as does `rxMiss` (`k != 1 and not match(..)`).
##
## Each shape runs in a child capped at `childCapSecs`: before the fix the
## child is still running at the cap (the RED), after it each ends well inside.
import std/[unittest, strutils, os, osproc, streams, times, re]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/symval
import z3
import z3/ffi
import ./s8cu_helpers

if getEnv("NELLI_PIN_DIR").len == 0:
  putEnv("NELLI_PIN_DIR", getTempDir() / ("winf1_pins_" & $getCurrentProcessId()))

const bigSubject = "ab".repeat(50000)

proc rxHit(k: int) =
  if k == 1 or match(bigSubject, re"(a|b)*c"): symexTarget("hit")
proc rxHitRuns(k: int) =
  if k != 1 and match(bigSubject, re"(a|b)*c"): symexTarget("hit")
proc rxStartsRuns(k: int) =
  if startsWith(bigSubject, re"(a|b)*c") or k == 1: symexTarget("hit")
proc rxFindPosRuns(k: int) =
  if find(bigSubject, re"(a|b)*c") == 5 or k == 1: symexTarget("hit")
proc rxContainsManyRuns(k: int) =
  if contains(bigSubject, re"(a|b)*c") or k == 1: symexTarget("hit")
proc rxFindAnchRuns(k: int) =
  if find(bigSubject, re"^(a|b)*c") == 5 or k == 1: symexTarget("hit")
proc rxMiss(k: int) =
  if k != 1 and not match(bigSubject, re"(a|b)*c"): symexTarget("hit")
proc rxStarts(k: int) =
  if k == 1 or startsWith(bigSubject, re"(a|b)*c"): symexTarget("hit")
proc rxFindPos(k: int) =
  if k == 1 or find(bigSubject, re"(a|b)*c") == 5: symexTarget("hit")
proc rxContainsMany(k: int) =
  if k == 1 or contains(bigSubject, re"(a|b)*c"): symexTarget("hit")
proc rxFindAnch(k: int) =
  if k == 1 or find(bigSubject, re"^(a|b)*c") == 5: symexTarget("hit")
proc rxFindUnsat(k: int) =
  if k > 5 and k < 3 and find(bigSubject, re"(a|b)*c") == 5:
    symexTarget("hit")
proc rxUnsat(k: int) =
  if k > 5 and k < 3 and match(bigSubject, re"(a|b)*c"): symexTarget("hit")

const childCapSecs = 100.0
type ChildRun = tuple[hung: bool, output: string, secs: float]
proc runChild(name: string; cap = childCapSecs): ChildRun =
  putEnv("WINF1_CHILD", name)
  let p = startProcess(getAppFilename(), options = {poStdErrToStdOut})
  delEnv("WINF1_CHILD")
  let t0 = epochTime()
  while p.running and epochTime() - t0 < cap: sleep(25)
  result.secs = epochTime() - t0
  result.hung = p.running
  if result.hung: p.kill()
  else: result.output = p.outputStream.readAll()
  p.close()

proc report[T](r: SymexResult[T]) =
  var msgs = ""
  for e in r.errors:
    if e.kind == beSolverUndef: msgs.add e.msg
  echo "VERDICT ", r.status, " trusted=", r.trusted,
       " machineStack=", ("machine stack" in msgs)

if getEnv("WINF1_CHILD").len > 0:
  case getEnv("WINF1_CHILD")
  of "hit": report pinFind(rxHit, tLabel("hit"), pinSettingsConst)
  of "hitruns": report symexFind(rxHitRuns, tLabel("hit"), pinSettingsConst)
  of "miss": report symexFind(rxMiss, tLabel("hit"), pinSettingsConst)
  of "starts": report pinFind(rxStarts, tLabel("hit"), pinSettingsConst)
  of "startsruns": report symexFind(rxStartsRuns, tLabel("hit"), pinSettingsConst)
  of "findpos": report pinFind(rxFindPos, tLabel("hit"), pinSettingsConst)
  of "findposruns": report symexFind(rxFindPosRuns, tLabel("hit"), pinSettingsConst)
  of "containsmany": report pinFind(rxContainsMany, tLabel("hit"), pinSettingsConst)
  of "containsmanyruns": report symexFind(rxContainsManyRuns, tLabel("hit"), pinSettingsConst)
  of "findanch": report pinFind(rxFindAnch, tLabel("hit"), pinSettingsConst)
  of "findanchruns": report symexFind(rxFindAnchRuns, tLabel("hit"), pinSettingsConst)
  of "findunsat": report pinFind(rxFindUnsat, tLabel("hit"), pinSettingsConst)
  of "unsat": report pinFind(rxUnsat, tLabel("hit"), pinSettingsConst)
  else: discard
  quit(0)

proc judged(name: string): string =
  let c = runChild(name)
  checkpoint name & ": hung=" & $c.hung & " secs=" & $c.secs & "\n" & c.output
  check not c.hung
  c.output

suite "RFC-0016 WIN-F1: a literal subject past the safe length":
  test "the walker is at or past the WIN-F1 version":
    check parseInt(symexWalkerVersion) >= 1008

  test "WIN-F1f: match on a 100000-byte literal skipped by `or` is a trusted sat (the hit side)":
    let o = judged("hit")
    check "VERDICT sxSat trusted=true machineStack=false" in o

  test "match on a 100000-byte literal ends, declining by name (the hit side, call evaluated)":
    let o = judged("hitruns")
    check "machineStack=true" in o
    check "trusted=false" in o

  test "match on a 100000-byte literal ends, declining by name (the miss side)":
    let o = judged("miss")
    check "machineStack=true" in o
    check "trusted=false" in o

  test "WIN-F1f: startsWith on the literal skipped by `or` is a trusted sat":
    let o = judged("starts")
    check "VERDICT sxSat trusted=true machineStack=false" in o

  test "startsWith on the literal ends, declining by name (call evaluated)":
    let o = judged("startsruns")
    check "machineStack=true" in o

  test "WIN-F1f: find on the literal skipped by `or` is a trusted sat":
    let o = judged("findpos")
    check "VERDICT sxSat trusted=true machineStack=false" in o

  test "WIN-F1b: find on the literal ends, declining by name (call evaluated)":
    # A search of many attempts over a literal past the safe length is not
    # run (quadratic) and not a `str.in_re` (4.13.4's simplify): a bare fresh
    # constant under the limit site, so the path declines like `match`.
    let o = judged("findposruns")
    check "machineStack=true" in o
    check "trusted=false" in o

  test "WIN-F1f: contains on the literal skipped by `or` is a trusted sat":
    let o = judged("containsmany")
    check "VERDICT sxSat trusted=true machineStack=false" in o

  test "WIN-F1b: contains (a many-attempt bool search) declines by name (call evaluated)":
    let o = judged("containsmanyruns")
    check "machineStack=true" in o

  test "WIN-F1f: find of an anchored pattern skipped by `or` is a trusted sat":
    let o = judged("findanch")
    check "VERDICT sxSat trusted=true machineStack=false" in o

  test "WIN-F1b: find of an anchored pattern (one attempt) is read and declines (call evaluated)":
    let o = judged("findanchruns")
    check "machineStack=true" in o

  test "WIN-F1b: a refuted path over a find on the literal is a trusted unsat":
    let o = judged("findunsat")
    check "VERDICT sxUnsat trusted=true" in o

  test "WIN-F1b: no walker source calls Z3's simplifier unbounded":
    # `symval.simplifyBounded` is the one `Z3_simplify_ex` under a
    # `timeout` (the simplifier polls no rlimit); a direct `simplify(` or
    # `Z3_simplify(` anywhere else in the walker is an unbounded Z3 call.
    let dir = currentSourcePath().parentDir() / ".." / "src" / "nelli"
    var bare: seq[string]
    for f in walkDirRec(dir):
      if not f.endsWith(".nim") or f.endsWith("symval.nim"): continue
      var n = 0
      for line in readFile(f).splitLines:
        inc n
        let code = line.split('#')[0]
        if code.contains(re"(^|[^A-Za-z0-9_.])simplify\(") or
           code.contains("Z3_simplify"):
          bare.add f.extractFilename & ":" & $n & ": " & line.strip
    check bare.len == 0
    checkpoint bare.join("\n")

  test "WIN-F1b: simplifyBounded returns the unfolded term at its bound":
    # The membership WIN-F1 kept away from the simplifier, handed to it:
    # on Z3 4.13.4 it is cut at `simplifyTimeoutMs` (not folded, not
    # raised); Z3 5.1 folds it at once. Either way it returns, and the term
    # it returns is equivalent: the subject has no `c`, so never true.
    let ctx = newContext()
    let s = mkString(ctx, "ab".repeat(50000))
    let a = mkRegex(mkString(ctx, "a"))
    let b = mkRegex(mkString(ctx, "b"))
    let c = mkRegex(mkString(ctx, "c"))
    let g = matches(s, concat(star(union(a, b)), c))
    let t0 = epochTime()
    let r = simplifyBounded(g)
    check epochTime() - t0 < 2.0 * float(simplifyTimeoutMs) / 1000.0 + 5.0
    check Z3_get_bool_value(ctx.raw, r.raw) != Z3_L_TRUE

  test "a refuted path over the literal is a trusted unsat":
    let o = judged("unsat")
    check "VERDICT sxUnsat trusted=true" in o
