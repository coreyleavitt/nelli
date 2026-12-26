## RFC-0016 CRH-09 -- the harvested crash and hang items, each driven through a
## real `symexFind` entry. K2-0 (`tsymex_0016_k20_probes`) probed N35, the
## `cast[int32]` fault, bitwise `not`, `<` on `ptr`, the char-set and
## `array[Enum, T]` shapes, cumulative Z3 memory and the `mkIntLit(0)`
## placeholder: none reproduces, each is pinned there. This file carries what
## K2-0 left open:
##   HRV-46  the PCRE interpreter's segfault on a long subject: no walker
##           verdict reaches it (a decline by name, below);
##   HRV-48  a ref to a variant with two discriminants;
##   HRV-49  a composite arm field under a discriminant reassignment;
##   HRV-50  the `$simplify(..)` literal tests: a nested `split` hung the walk
##           in the PRINT of its overflow term (fixed: the term is read, not
##           printed, `foldedBoolValue` / `foldedIsZero` in `z3check.nim`);
##   CRH-10  a nonlinear chain, found on the way: four `x = x * x + k` steps
##           ran to `walkRLimit` (267 to 296 s, `beSolverUndef`); fixed in the
##           walker (593): a query with a nonlinear product is asked first over
##           the integers (`bvIntForm`), and each shape below is exact, judged
##           natively, and ends well inside the child's 40 s.
## CRH-09 changed no walker semantics (a literal is read off the term instead
## of off its printed form); CRH-10 bumps the walker to 593.
import std/[unittest, strutils, re, os, osproc, streams, times]
import nelli
import nelli/symex
import ./s8cu_helpers

if getEnv("NELLI_PIN_DIR").len == 0:
  putEnv("NELLI_PIN_DIR", getTempDir() / ("crh09_pins_" & $getCurrentProcessId()))

# --- HRV-46 -------------------------------------------------------------------

const bigSubject = "ab".repeat(50000)

proc rxBigHit(k: int) =
  if k == 1 or match(bigSubject, re"(a|b)*c"): symexTarget("hit")
proc rxBigHitRuns(k: int) =
  if match(bigSubject, re"(a|b)*c") or k == 1: symexTarget("hit")
proc rxBigMiss(k: int) =
  if k != 1 and not match(bigSubject, re"(a|b)*c"): symexTarget("hit")
proc rxSym(s: string) =
  if s.len > 90000 and match(s, re"(a|b)*c"): symexTarget("hit")

# --- HRV-48 / HRV-49 ----------------------------------------------------------

type
  KA = enum ka1, ka2
  KB = enum kb1, kb2
  MV = object
    case a: KA
    of ka1: x: int
    of ka2: y: int
    case b: KB
    of kb1: u: int
    of kb2: v: int
  MVR = ref MV
proc multiRef(p: MVR; k: int) =
  if p != nil and p.a == ka1 and p.b == kb2 and p.x == k and k == 7:
    symexTarget("hit")

type
  CK = enum ck1, ck2
  CO = object
    case k: CK
    of ck1: s: string
    of ck2: q: seq[int]
proc reassign(n: int) =
  var o = CO(k: ck1, s: "ab")
  if n > 3:
    o.k = ck2
    o.q = @[n]
  if o.k == ck2 and o.q.len == 1: symexTarget("hit")

# --- HRV-50 -------------------------------------------------------------------

proc splitNest(s: string) =
  let p = s.split(',', 5)
  let q = p[0].split(';')
  let r = q[0].split(':')
  if r.len == 2 and r[1] == "z": symexTarget("hit")

# --- CRH-10 -------------------------------------------------------------------

template step() = x = x * x + k
proc nonlin4(k: int) =
  var x = k
  step(); step(); step(); step()
  if x == 5 and k > 1: symexTarget("hit")
proc nonlin4unsat(k: int) =
  if k > 1 and k < 6:
    var x = k
    step(); step(); step(); step()
    if x == 5: symexTarget("hit")
proc nonlin4sat(k: int) =
  if k > 1 and k < 6:
    var x = k
    step(); step(); step(); step()
    if x == 2090918: symexTarget("hit")   # k = 2
proc nonlin1sat(k: int) =
  var x = k
  step()
  if x == 12: symexTarget("hit")          # k = 3 or k = -4
proc linear16(k: int) =
  var x = k
  x = x + k + k + k + k + k + k + k + k + k + k + k + k + k + k + k + k
  if x == 5 and k > 1: symexTarget("hit")

const childCapSecs = 40.0
type ChildRun = tuple[hung: bool, output: string]
proc runChild(name: string): ChildRun =
  putEnv("CRH09_CHILD", name)
  let p = startProcess(getAppFilename(), options = {poStdErrToStdOut})
  delEnv("CRH09_CHILD")
  let t0 = epochTime()
  while p.running and epochTime() - t0 < childCapSecs: sleep(25)
  result.hung = p.running
  if result.hung: p.kill()
  else: result.output = p.outputStream.readAll()
  p.close()

if getEnv("CRH09_CHILD").len > 0:
  case getEnv("CRH09_CHILD")
  of "nonlin4":
    echo "VERDICT ", symexFind(nonlin4, tLabel("hit"), pinSettingsConst).status
  of "linear16":
    echo "VERDICT ", symexFind(linear16, tLabel("hit"), pinSettingsConst).status
  of "nonlin4unsat":
    echo "VERDICT ", symexFind(nonlin4unsat, tLabel("hit"), pinSettingsConst).status
  of "nonlin4sat":
    echo "VERDICT ", symexFind(nonlin4sat, tLabel("hit"), pinSettingsConst).status
  else: discard
  quit(0)

suite "RFC-0016 CRH-09: HRV-46 (PCRE interpreter stack)":
  test "a 100000-byte subject is a named decline, never a verdict or a crash":
    # Native: 100000 bytes crash the interpreter (`pinCrash` in
    # `tsymex_0016_k20_probes`). The walker reads PCRE's own limits
    # (`pcre_select.limitReach`, S8cf: match limit, recursion limit, JIT stack,
    # `match()` off the machine stack), so a call past `safe` bytes has no
    # definite verdict. The shape is reached through a concrete subject.
    # WIN-F1f: `k == 1 or match(..)` never runs the call at k == 1, so the
    # trusted sat is Nim's own verdict; the call-first twin runs it on every
    # path and declines.
    let sat = pinFind(rxBigHit, tLabel("hit"), pinSettingsConst)
    check sat.status == sxSat
    check sat.trusted
    pinDecline(rxBigHitRuns,
               cellKey(axBuild, "pcre/interpreter/stackDepth/hitRuns"),
               beSolverUndef, needle = "machine stack")
    pinDecline(rxBigMiss, cellKey(axBuild, "pcre/interpreter/stackDepth/miss"),
               beSolverUndef, needle = "machine stack")

  test "a symbolic subject past 128 bytes is not searched, so no witness can crash":
    # `maxSeqLen` (128) bounds every string the solver builds: a witness is
    # never the 8000+ bytes the interpreter dies on.
    pinDecline(rxSym, cellKey(axBuild, "pcre/interpreter/symbolicLong"),
               beSolverUndef, needle = "maxSeqLen")

suite "RFC-0016 CRH-09: HRV-48 / HRV-49 (variants)":
  test "HRV-48: a ref to a two-discriminant variant gives a replayable witness":
    let r = pinFind(multiRef, tLabel("hit"), pinSettingsConst)
    checkpoint $r.status & show(r.errors)
    check r.status == sxSat
    check not r.errors.named(weInternalWalkerFault)

  test "HRV-49: a discriminant reassignment over composite arm fields is walked":
    let r = pinFind(reassign, tLabel("hit"), pinSettingsConst)
    checkpoint $r.status & show(r.errors)
    check r.status in {sxSat, sxRaised}
    check not r.errors.named(weInternalWalkerFault)

suite "RFC-0016 CRH-09: HRV-50 ($simplify literal tests)":
  test "a nested split terminates, with the verdict native replays":
    # Before the fix this walk was still running at 300 s (the print of the
    # nested overflow term at `runtime_strings` `split`); it now ends in about
    # a minute with a witness.
    let r = pinFind(splitNest, tLabel("hit"), pinSettingsConst)
    checkpoint $r.status & show(r.errors)
    check r.status == sxSat
    check r.trusted
    check not r.errors.named(weInternalWalkerFault)

  test "no literal test of a simplified term prints it":
    var bad: seq[string]
    let dir = currentSourcePath().parentDir.parentDir / "src" / "nelli" / "smt"
    for f in walkFiles(dir / "*.nim"):
      if f.extractFilename == "z3check.nim": continue
      var n = 0
      for line in lines(f):
        inc n
        let t = line.strip
        if t.startsWith("#") or t.startsWith("##"): continue
        if "$simplify(" in t: bad.add f.extractFilename & ":" & $n
    checkpoint bad.join(", ")
    check bad.len == 0

suite "RFC-0016 CRH-10: a nonlinear chain":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 593

  test "control: the linear chain ends inside the cap":
    let c = runChild("linear16")
    checkpoint c.output
    check not c.hung
    check "VERDICT sx" in c.output

  test "four `x = x * x + k` steps end inside the cap, exact":
    # Before 593: `sxRaised` with `beSolverUndef`, the walk ended on
    # `walkRLimit` at 267 to 296 s (each overflow fork's 250M-unit ask
    # undecided). Now 1.5 s on eos.
    for (name, want) in [("nonlin4", "VERDICT sxRaised"),
                         ("nonlin4unsat", "VERDICT sxUnsat"),
                         ("nonlin4sat", "VERDICT sxSat")]:
      let c = runChild(name)
      checkpoint name & ": " & c.output
      check not c.hung
      check want in c.output

  test "each verdict is judged natively":
    let r4 = pinFind(nonlin4, tLabel("hit"), pinSettingsConst)
    check r4.status == sxRaised
    check r4.errors.len == 0
    check pinFind(nonlin4unsat, tLabel("hit"), pinSettingsConst).status == sxUnsat
    check pinFind(nonlin4sat, tLabel("hit"), pinSettingsConst).status == sxSat
    let r1 = pinFind(nonlin1sat, tLabel("hit"), pinSettingsConst)
    check r1.status == sxSat
    check r1.errors.len == 0
