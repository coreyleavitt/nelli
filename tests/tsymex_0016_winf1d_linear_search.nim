## RFC-0016 WIN-F1d -- an unanchored regex search over a concrete subject is
## one pass over it, not an attempt per start position.
##
## `concreteEntry` re-runs the attempt at every start the first-byte filter
## admits: `find(re"(a|b)*c")` over `"ab" * n` fails at every start and cost
## 0.05 s at 1000 bytes, 141 s at 3000. `linearEntry` reads the same call off
## the search language the Z3 encoding is verified against, run once with the
## marks placed at every offset. It must agree with `concreteEntry` wherever
## both read the call, and read a 100000-byte subject at once.
import std/[unittest, strutils, times, os, re]
import nelli
import nelli/symex
import ./s8cu_helpers
import nelli/smt/canonicalize
import nelli/smt/pcre_syntax
import nelli/smt/pcre_select
import nelli/smt/regex_parser

if getEnv("NELLI_PIN_DIR").len == 0:
  putEnv("NELLI_PIN_DIR", getTempDir() / ("winf1d_pins_" & $getCurrentProcessId()))

## 3000 bytes: past what the quadratic engine ran in time (141 s), and
## inside what native PCRE matches without a stack overflow (100000 bytes
## ends the native process, so it cannot be a pin).
const missSubject = "ab".repeat(1500)
const hitSubject = "ab".repeat(1499) & "abc"

proc fMissWrong(k: int) =
  if k == 1 and find(missSubject, re"(a|b)*c") != -1: symexTarget("hit")
proc fHitWrong(k: int) =
  if k == 1 and find(hitSubject, re"(a|b)*c") == -1: symexTarget("hit")

## RFC-0016 WIN-F1f. A call on the right of a short-circuit `or`/`and` the
## witness never evaluates: its limits and its value are both irrelevant.
proc fMissSat(k: int) =
  if k == 1 or find(missSubject, re"(a|b)*c") != -1: symexTarget("hit")
proc fHitSat(k: int) =
  if k == 1 or find(hitSubject, re"(a|b)*c") == -1: symexTarget("hit")
## The same call evaluated on every witness: it may stop at a limit.
proc fMissCallFirst(k: int) =
  if find(missSubject, re"(a|b)*c") != -1 or k == 1: symexTarget("hit")
proc fHitAndRuns(k: int) =
  if k != 1 and find(hitSubject, re"(a|b)*c") != -1: symexTarget("hit")
proc fMissAndRuns(k: int) =
  if k == 1 and find(missSubject, re"(a|b)*c") == -1: symexTarget("hit")

proc declinesByStack[T](r: SymexResult[T]): bool =
  var msgs = ""
  for e in r.errors:
    if e.kind == beSolverUndef: msgs.add e.msg
  checkpoint "status=" & $r.status & " trusted=" & $r.trusted & " " & msgs
  r.status == sxUnknown and not r.trusted and "machine stack" in msgs

const entries = ["contains", "find", "findBoundsFirst", "findBoundsFirstCap",
                 "findBoundsLast"]
const patterns = ["(a|b)*c", "a+b", "b*", "^a", "a$", "(?m)^b", "a|bc",
                  "(?:ab)*$", "c?", "[ab]{2}c", "\\Aab", "x*y"]
const subjects = ["", "a", "ab", "abc", "bab", "ababab", "abab\n", "cc",
                  "b\nab", "aabbc", "xxy", "ccab"]

proc spec(entry, pat: string): (RegexSpec, PcreParse) =
  let sp = RegexSpec(entry: entry, flag: "re", pattern: pat)
  (sp, walkerSpec(sp))

suite "RFC-0016 WIN-F1d: linearEntry reads a search in one pass":
  test "the walker is at or past the WIN-F1d version":
    check parseInt(symexWalkerVersion) >= 1027

  test "linearEntry agrees with concreteEntry wherever both read the call":
    var compared = 0
    for e in entries:
      for p in patterns:
        let (sp, pr) = spec(e, p)
        for s in subjects:
          for st in 0 .. s.len:
            let l = linearEntry(sp, pr, s, st)
            if not l.ok: continue
            let c = concreteEntry(sp, pr, s, st)
            if not c.ok: continue
            inc compared
            checkpoint e & " " & p & " " & s.escape & " @" & $st
            check (l.b, l.i) == (c.b, c.i)
    check compared > 500

  test "RED/GREEN: a 100000-byte search that fails at every start is exact":
    let s = "ab".repeat(50000)
    let (sp, pr) = spec("find", "(a|b)*c")
    let t0 = epochTime()
    let l = linearEntry(sp, pr, s, 0)
    let dt = epochTime() - t0
    checkpoint "secs=" & $dt
    check l.ok
    check l.i == -1
    check dt < 30.0

  test "a 100000-byte hit is exact too":
    let s = "ab".repeat(49999) & "abc"
    let (sp, pr) = spec("find", "(a|b)*c")
    let l = linearEntry(sp, pr, s, 0)
    check l.ok
    check l.i == 0
    let (sp2, pr2) = spec("findBoundsLast", "bc")
    let l2 = linearEntry(sp2, pr2, s, 0)
    check l2.ok
    check l2.i == s.len - 1

  test "an anchored entry is not read here":
    let (sp, pr) = spec("match", "a")
    check not linearEntry(sp, pr, "a", 0).ok

suite "RFC-0016 WIN-F1d: the walker reads a 3000-byte search at its value":
  test "a find that misses at every start is not found elsewhere (refuting twin)":
    let r = pinFind(fMissWrong, tLabel("hit"), pinSettingsConst)
    check r.status == sxUnsat
    check r.trusted
  test "a find that hits is not -1 (refuting twin)":
    let r = pinFind(fHitWrong, tLabel("hit"), pinSettingsConst)
    check r.status == sxUnsat
    check r.trusted
  test "the walker is at or past the WIN-F1f version":
    check parseInt(symexWalkerVersion) >= 1028
  test "WIN-F1f: k == 1 is a witness beside a find that misses (sat twin)":
    let r = pinFind(fMissSat, tLabel("hit"), pinSettingsConst)
    check r.status == sxSat
    check r.trusted
  test "WIN-F1f: k == 1 is a witness beside a find that hits (sat twin)":
    let r = pinFind(fHitSat, tLabel("hit"), pinSettingsConst)
    check r.status == sxSat
    check r.trusted
  test "WIN-F1f: the call before the or runs on the witness, so it declines":
    check declinesByStack(pinFind(fMissCallFirst, tLabel("hit"),
                                  pinSettingsConst))
  test "WIN-F1f: the call after an and runs where the and holds (k != 1)":
    check declinesByStack(pinFind(fHitAndRuns, tLabel("hit"),
                                  pinSettingsConst))
  test "WIN-F1f: the call after an and runs where the and holds (k == 1)":
    check declinesByStack(pinFind(fMissAndRuns, tLabel("hit"),
                                  pinSettingsConst))
