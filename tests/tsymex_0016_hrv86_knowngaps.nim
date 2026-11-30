## RFC-0016 HRV-86 -- the known-gap list of 0.9.0 to 0.9.1, re-verified at
## walker 615 (c, one probe each) and classified.
##
## 1. A proc value with no target (`ceClosureUnknownCallee`): a decline BY
##    NAME, not a gap to close. The callee is an input (a heap field, a
##    parameter nobody bound), so no body exists to run; its effects are
##    havocked and the path is tainted. The proc values the walk can name
##    (a lambda, a proc parameter bound at the call) are exact (twins below).
## 2. `replace` without `str.replace_all` (`seZ3VersionMissing`): ENVIRONMENT
##    bound. The all-occurrence replace has an encoding only on a Z3 with
##    `Z3_mk_seq_replace_all` (4.15.5 and `-d:z3WithSeqReplaceAll`); on every
##    other build it declines, by name, the string and the `char` form.
## 3. A module variable of a type the wire cannot carry: PLATFORM bound.
##    Windows has no `fork`, so its replay re-executes the binary and every
##    global the code reads must cross a wire. A case object crosses since
##    RFC-0016 PRC-01 (the 0.9.0 migration note that lists it is stale); an
##    object that inherits (`object of RootObj`, or a `ref` to one: its
##    dynamic type would be lost) and a type imported from C cannot, so that
##    replay declines (`replay not marshallable`). Linux forks and confirms.
##    Pinned on both: this file's `_reexec` twin runs the Windows path on
##    Linux (`-d:nelliReplayReexec`).
## 4. `succ`/`pred`/`inc`/`dec` on a type whose bounds are not read. FIXED
##    (walker 617) for an enum, `char` or ranged ordinal that is a field or a
##    seq element: it raises `OverflowDefect` outside its type's bounds, as
##    the bare-variable arm did since 0.9.1 (`00101ddb`). Declined by name
##    still: `bool` (`succ`, `pred`, `inc`, `dec`), `succ` of a range over
##    `char` (a hidden narrowing conversion), and a range over an unsigned
##    base under `inc`/`dec` (the out-of-range value is not modelled).
## 5. An accepted PCRE pattern past 65536: a BUDGET ceiling, never raised
##    (`pcreMaxLength`); a pattern whose compiled-size bound passes it
##    declines (`seUnsupportedRegex`), one within it is exact.
## 6. A check-off callee forking a Defect: already exact, since int6 (a
##    routine pushed under `checks: off` is walked with those checks off).
##    It forks no Defect natively raises none of; an undefined access it
##    reaches ends the path with the `ub*` kind, by name.
import std/[unittest, strutils, options]
from std/re import nil
import nelli
import nelli/symex
import nelli/smt/types
import nelli/smt/replayproc
import ./s8cu_helpers

template ck(name: static string): CellKey = cellKey(axConstruct, "hrv86/" & name)

type
  C = enum ca, cb, cc
  Obj = object
    e: C
    ch: char
    n: Natural
  Holder = ref object
    cb: proc (x: int): int {.nimcall.}
  CR = range['a' .. 'c']
  RU8 = range[0'u8 .. 10'u8]
  GK = enum gkA, gkB
  GV = object
    case kind: GK
    of gkA: a: int
    of gkB: b: string
  Inh = object of RootObj
    x: int

# ---- 1. a proc value with no target ------------------------------------------
proc noTarget(h: Holder, n: int) =
  if h != nil and h.cb(n) == 7: symexTarget("hit")

proc known(n: int) =
  let f = proc (x: int): int = x + 4
  if f(n) == 7: symexTarget("hit")
proc knownRef(n: int) =
  let f = proc (x: int): int = x + 4
  if n > -100 and n < 100 and f(n) == 7 and n != 3: symexTarget("hit")

# ---- 2. replace on a Z3 with no replace_all ----------------------------------
proc replStr(s: string, n: int) =
  if n == 5 and s.replace("a", "b") == "bb": symexTarget("hit")
proc replChar(s: string, n: int) =
  if n == 5 and s.replace('a', 'b') == "bb": symexTarget("hit")

# ---- 4. succ / pred / inc / dec ----------------------------------------------
proc incEnumField(x: C) =
  var o = Obj(e: x)
  inc o.e
proc incEnumFieldG(x: C) =
  var o = Obj(e: x)
  if x != cc: inc o.e
proc decEnumField(x: C) =
  var o = Obj(e: x)
  dec o.e
proc decEnumFieldG(x: C) =
  var o = Obj(e: x)
  if x != ca: dec o.e
proc incEnumFieldStep(x: C) =
  var o = Obj(e: x)
  inc o.e, 2
proc incEnumFieldStepG(x: C) =
  var o = Obj(e: x)
  if x == ca: inc o.e, 2
proc incEnumFieldLbl(x: C) =
  var o = Obj(e: x)
  inc o.e
  if o.e == cc: symexTarget("hit")
proc incEnumFieldLblRef(x: C) =
  var o = Obj(e: x)
  if x != cc:
    inc o.e
    if o.e == ca: symexTarget("hit")      # only a wrap reaches it
proc incEnumElem(x: C, i: int) =
  var s = @[x, x]
  if i >= 0 and i < 2: inc s[i]
proc incEnumElemG(x: C, i: int) =
  var s = @[x, x]
  if i >= 0 and i < 2 and x != cc: inc s[i]
proc incCharField(c: char) =
  var o = Obj(ch: c)
  inc o.ch
proc incCharFieldG(c: char) =
  var o = Obj(ch: c)
  if c != '\xff': inc o.ch
proc decCharField(c: char) =
  var o = Obj(ch: c)
  dec o.ch
proc decCharFieldG(c: char) =
  var o = Obj(ch: c)
  if c != '\0': dec o.ch
proc decNatField(x: Natural) =
  var o = Obj(n: x)
  dec o.n
proc decNatFieldG(x: Natural) =
  var o = Obj(n: x)
  if x > 0: dec o.n
proc succBool(x: bool) =
  if succ(x): symexTarget("hit")
proc incBool(x: bool) =
  var b = x
  inc b
  if b: symexTarget("hit")
proc succRangeChar(x: CR) =
  if succ(x) == 'd': symexTarget("hit")
proc incRangeUnsigned(x: RU8) =
  var y = x
  inc y
  if y == 11: symexTarget("hit")

# ---- 5. PCRE patterns past 65536 ---------------------------------------------
proc rePast(s: string) =
  if re.contains(s, re.re"(?:abc){25000}"): symexTarget("hit")
proc reWithin(s: string) =
  if re.contains(s, re.re"a{3}"): symexTarget("hit")
proc reWithinRef(s: string) =
  if re.contains(s, re.re"a{3}") and s.len < 3: symexTarget("hit")

# ---- 6. a check-off callee ---------------------------------------------------
type R10 = range[0 .. 10]
{.push checks: off.}
proc cvOff(x: int): int = int(R10(x))
proc gdOff(a: seq[int], i: int): int =
  if i >= 0 and i < a.len: a[i] else: -1
proc rdOff(a: seq[int], i: int): int = a[i]
proc ovOff(x: int): int = x + 1
{.pop.}
proc cvOn(x: int): int = int(R10(x))
proc gdOn(a: seq[int], i: int): int = a[i]

proc cvOffUse(x: int) = discard cvOff(x)
proc cvOnUse(x: int) = discard cvOn(x)
proc gdOffLbl(a: seq[int], i: int) =
  if gdOff(a, i) == 5: symexTarget("hit")
proc gdOffUse(a: seq[int], i: int) = discard gdOff(a, i)
proc gdOnUse(a: seq[int], i: int) = discard gdOn(a, i)
proc rdOffUse(a: seq[int], i: int) = discard rdOff(a, i)
proc ovOffUse(x: int) = discard ovOff(x)

suite "RFC-0016 HRV-86 item 1: a proc value with no target":
  test "an input's proc field has no target, declined by name":
    pinDecline(noTarget, ck("closure_no_target"), ceClosureUnknownCallee)
  test "a lambda the walk built is exact (sat)":
    check pinFind(known, tLabel("hit")).status == sxSat
  test "a lambda the walk built is exact (refuted)":
    check pinFind(knownRef, tLabel("hit")).status == sxUnsat

suite "RFC-0016 HRV-86 item 2: replace on a Z3 without replace_all":
  test "replace of a string declines on this Z3 build (environment)":
    pinDecline(replStr, ck("replace_str"), seZ3VersionMissing,
               needle = "requires Z3")
  test "replace of a char declines on this Z3 build (environment)":
    pinDecline(replChar, ck("replace_char"), seZ3VersionMissing,
               needle = "requires Z3")

suite "RFC-0016 HRV-86 item 4: succ / pred / inc / dec past a type's bounds":
  test "inc of an enum field past its last (sat)":
    check pinFind(incEnumField, tRaisedExn("OverflowDefect")).status == sxRaised
  test "inc of an enum field not at its last (refuted)":
    check pinFind(incEnumFieldG, tRaisedExn("OverflowDefect")).status == sxUnsat
  test "dec of an enum field before its first (sat)":
    check pinFind(decEnumField, tRaisedExn("OverflowDefect")).status == sxRaised
  test "dec of an enum field not at its first (refuted)":
    check pinFind(decEnumFieldG, tRaisedExn("OverflowDefect")).status == sxUnsat
  test "inc by a step of an enum field (sat)":
    check pinFind(incEnumFieldStep, tRaisedExn("OverflowDefect")).status ==
      sxRaised
  test "inc by a step of an enum field from its first (refuted)":
    check pinFind(incEnumFieldStepG, tRaisedExn("OverflowDefect")).status ==
      sxUnsat
  test "an enum field reaches its last by inc (sat)":
    check pinFind(incEnumFieldLbl, tLabel("hit")).status == sxSat
  test "an enum field never wraps to its first (refuted)":
    check pinFind(incEnumFieldLblRef, tLabel("hit")).status == sxUnsat
  test "inc of an enum seq element past its last (sat)":
    check pinFind(incEnumElem, tRaisedExn("OverflowDefect")).status == sxRaised
  test "inc of an enum seq element not at its last (refuted)":
    check pinFind(incEnumElemG, tRaisedExn("OverflowDefect")).status == sxUnsat
  test "inc of a char field at 255 (sat)":
    check pinFind(incCharField, tRaisedExn("OverflowDefect")).status == sxRaised
  test "inc of a char field below 255 (refuted)":
    check pinFind(incCharFieldG, tRaisedExn("OverflowDefect")).status == sxUnsat
  test "dec of a char field at 0 (sat)":
    check pinFind(decCharField, tRaisedExn("OverflowDefect")).status == sxRaised
  test "dec of a char field above 0 (refuted)":
    check pinFind(decCharFieldG, tRaisedExn("OverflowDefect")).status == sxUnsat
  test "dec of a Natural field at 0 (sat)":
    check pinFind(decNatField, tRaisedExn("OverflowDefect")).status == sxRaised
  test "dec of a Natural field above 0 (refuted)":
    check pinFind(decNatFieldG, tRaisedExn("OverflowDefect")).status == sxUnsat
  test "succ of a bool declines by name":
    pinDecline(succBool, ck("succ_bool"), feUnsupportedOp)
  test "inc of a bool declines by name":
    pinDecline(incBool, ck("inc_bool"), feUnsupportedOp)
  test "succ of a range over char declines by name (a narrowing conversion)":
    pinDecline(succRangeChar, ck("succ_range_char"), feUnsupportedExprKind)
  test "inc of a range over an unsigned base declines by name":
    pinDecline(incRangeUnsigned, ck("inc_range_unsigned"), feUnsupportedOp,
               needle = "bounds of its type are not modelled")

suite "RFC-0016 HRV-86 item 5: a PCRE pattern past the 65536 ceiling":
  test "a pattern whose size bound passes 65536 declines by name":
    pinDecline(rePast, ck("pcre_past_ceiling"), seUnsupportedRegex,
               needle = "limit of 65536")
  test "a pattern within it is exact (sat)":
    check pinFind(reWithin, tLabel("hit")).status == sxSat
  test "a pattern within it is exact (refuted)":
    check pinFind(reWithinRef, tLabel("hit")).status == sxUnsat

suite "RFC-0016 HRV-86 item 6: a callee under checks: off":
  test "a range conversion forks no RangeDefect (refuted)":
    check pinFind(cvOffUse, tRaisedExn("RangeDefect")).status == sxUnsat
  test "the same conversion with checks on does (sat)":
    check pinFind(cvOnUse, tRaisedExn("RangeDefect")).status == sxRaised
  test "a guarded index forks no IndexDefect (refuted)":
    check pinFind(gdOffUse, tRaisedExn("IndexDefect")).status == sxUnsat
  test "a guarded index reaches its label (sat)":
    check pinFind(gdOffLbl, tLabel("hit")).status == sxSat
  test "the unguarded index with checks on raises (sat)":
    check pinFind(gdOnUse, tRaisedExn("IndexDefect")).status == sxRaised
  test "an unguarded index with checks off is undefined, not a Defect":
    pinDecline(rdOffUse, ck("checks_off_index"), ubArrayOutOfBounds,
               target = tRaisedExn("IndexDefect"))
  test "a signed overflow with checks off is undefined, not a Defect":
    pinDecline(ovOffUse, ck("checks_off_overflow"), ubSignedOverflow,
               target = tRaisedExn("OverflowDefect"))

# ---- 3. a module variable of a type the wire cannot carry --------------------
var gCase = GV(kind: gkA, a: 1)
var gInh = Inh(x: 1)
var gPlain = 5
proc sutCase(v: int) =
  if gCase.kind == gkA and v == 3: symexTarget("t")
proc sutInh(v: int) =
  if gInh.x == 1 and v == 3: symexTarget("t")
proc sutPlain(v: int) =
  if gPlain == 5 and v == 3: symexTarget("t")

suite "RFC-0016 HRV-86 item 3: a module variable the wire cannot carry":
  test "a case-object global crosses the wire on every platform":
    let r = replayWitness(sutCase, (3,), tLabel("t"), {})
    checkpoint r.detail
    check r.outcome == roConfirmed
  test "an inheriting-object global (the Windows replay declines, Linux forks)":
    let r = replayWitness(sutInh, (3,), tLabel("t"), {})
    checkpoint r.detail
    when replayReexecs:
      check r.outcome == roDeclined
      check "replay not marshallable" in r.detail
      check "the wire cannot carry" in r.detail
    else:
      check r.outcome == roConfirmed
  test "a plain global replays on every platform (sat)":
    let r = replayWitness(sutPlain, (3,), tLabel("t"), {})
    checkpoint r.detail
    check r.outcome == roConfirmed
  test "a plain global replays on every platform (refuted)":
    let r = replayWitness(sutPlain, (4,), tLabel("t"), {})
    checkpoint r.detail
    check r.outcome == roRefuted

suite "RFC-0016 HRV-86: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 617
