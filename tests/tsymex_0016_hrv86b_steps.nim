## RFC-0016 HRV-86b -- ordinal steps and ranged stores the HRV-86 list left
## declined, made exact (walker 687). Every verdict is `pinFind` against the
## compiled run; each `sxSat`/`sxRaised` has an `sxUnsat` twin.
##
## 1. `succ` / `pred` / `inc` / `dec` of a `bool`: the ordinal is 0 / 1 and a
##    step outside it raises `OverflowDefect` natively (probed, c).
## 2. `succ` / `pred` of a `range['a' .. 'c']`: checked against the BASE
##    type `char`, so `succ('c')` is `'d'` and nothing raises (probed).
## 3. `inc` / `dec` of a range over an unsigned base: unchecked natively, the
##    value wraps modulo 2^width and stays in the range-typed slot
##    (probed: `inc` of 10 in `range[0'u8..10'u8]` reads 11, `dec` of 0
##    reads 255, `inc 250` of 10 reads 4).
## 4. `a[0] = 5` for `a: array[2, range[0..5]]`: a literal inside the range
##    needs no check; a value outside raises `RangeDefect`.
## 5. A proc value with no target stays declined by name: the domain of an
##    input's proc is open (see the native probe below).
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/types
import ./s8cu_helpers

template ck(name: static string): CellKey = cellKey(axConstruct, "hrv86b/" & name)

type
  CR = range['a' .. 'c']
  RU8 = range[0'u8 .. 10'u8]
  RU64 = range[0'u64 .. 10'u64]
  R5 = range[0 .. 5]
  BObj = object
    f: bool
    n: int
  UObj = object
    u: RU8
  Holder = ref object
    cb: proc (x: int): int {.nimcall.}

# ---- 1. bool ----------------------------------------------------------------
proc succBoolRaise(x: bool) = discard succ(x)
proc succBoolG(x: bool) = (if not x: discard succ(x))
proc succBoolVal(x: bool) = (if succ(x): symexTarget("hit"))
proc succBoolValRef(x: bool) = (if not x and not succ(x): symexTarget("hit"))
proc succBoolStep0(x: bool) = discard succ(x, 0)
proc succBoolStep2(x: bool) = discard succ(x, 2)
proc predBoolRaise(x: bool) = discard pred(x)
proc predBoolG(x: bool) = (if x: discard pred(x))
proc predBoolVal(x: bool) = (if not pred(x): symexTarget("hit"))
proc predBoolValRef(x: bool) = (if x and pred(x): symexTarget("hit"))
proc predBoolStep2(x: bool) = discard pred(x, 2)
proc incBoolRaise(x: bool) = (var b = x; inc b)
proc incBoolG(x: bool) = (var b = x; if not x: inc b)
proc incBoolVal(x: bool) = (var b = x; inc b; if b: symexTarget("hit"))
proc incBoolValRef(x: bool) = (var b = x; if not x: (inc b; if not b: symexTarget("hit")))
proc incBoolStep2(x: bool) = (var b = x; inc b, 2)
proc incBoolStep0(x: bool) = (var b = x; inc b, 0)
proc decBoolRaise(x: bool) = (var b = x; dec b)
proc decBoolG(x: bool) = (var b = x; if x: dec b)
proc decBoolVal(x: bool) = (var b = x; dec b; if not b: symexTarget("hit"))
proc decBoolValRef(x: bool) = (var b = x; if x: (dec b; if b: symexTarget("hit")))
proc incBoolField(x: bool) = (var o = BObj(f: x); inc o.f)
proc incBoolFieldG(x: bool) = (var o = BObj(f: x); if not x: inc o.f)
proc incBoolFieldVal(x: bool) =
  var o = BObj(f: x)
  if not x:
    inc o.f
    if o.f: symexTarget("hit")
proc incBoolFieldValRef(x: bool) =
  var o = BObj(f: x)
  if not x:
    inc o.f
    if not o.f: symexTarget("hit")
proc decBoolElem(x: bool, i: int) = (var s = @[x, x]; if i >= 0 and i < 2: dec s[i])
proc decBoolElemG(x: bool, i: int) =
  var s = @[x, x]
  if i >= 0 and i < 2 and x: dec s[i]

# ---- 2. a range over char ---------------------------------------------------
proc succRCVal(x: CR) = (if succ(x) == 'd': symexTarget("hit"))
proc succRCValRef(x: CR) = (if succ(x) == 'e': symexTarget("hit"))
proc succRCNoRaise(x: CR) = discard succ(x)
proc predRCVal(x: CR) = (if pred(x) == '`': symexTarget("hit"))
proc predRCValRef(x: CR) = (if pred(x) == '_': symexTarget("hit"))
proc predRCNoRaise(x: CR) = discard pred(x)
proc succRCStepRaise(x: CR) = discard succ(x, 200)
proc succRCStepOk(x: CR) = discard succ(x, 100)
proc succRCStepOkVal(x: CR) = (if succ(x, 100) == '\xc7': symexTarget("hit"))
proc succRCStepOkRef(x: CR) = (if succ(x, 100) == 'f': symexTarget("hit"))

# ---- 3. a range over an unsigned base ---------------------------------------
proc incUVal(x: RU8) = (var y = x; inc y; if y == 11: symexTarget("hit"))
proc incUValG(x: RU8) = (var y = x; if x < 10: (inc y; if y == 11: symexTarget("hit")))
proc incUNoRaise(x: RU8) = (var y = x; inc y)
proc incURangeDefect(x: RU8) = (var y = x; inc y)
proc decUWrap(x: RU8) = (var y = x; dec y; if y == 255: symexTarget("hit"))
proc decUWrapG(x: RU8) = (var y = x; if x > 0: (dec y; if y == 255: symexTarget("hit")))
proc incUStep(x: RU8) = (var y = x; inc y, 250; if y == 4: symexTarget("hit"))
proc incUStepRef(x: RU8) = (var y = x; inc y, 250; if y == 5: symexTarget("hit"))
proc decUStep(x: RU8) = (var y = x; dec y, 5; if y == 254: symexTarget("hit"))
proc decUStepRef(x: RU8) = (var y = x; dec y, 5; if x >= 5 and y == 254: symexTarget("hit"))
proc incU64Val(x: RU64) = (var y = x; inc y; if y == 11: symexTarget("hit"))
proc decU64Wrap(x: RU64) = (var y = x; dec y; if y == high(uint64): symexTarget("hit"))
proc decU64WrapG(x: RU64) =
  var y = x
  if x > 0:
    dec y
    if y == high(uint64): symexTarget("hit")
proc incUField(x: RU8) =
  var o = UObj(u: x)
  inc o.u
  if o.u == 11: symexTarget("hit")
proc incUFieldG(x: RU8) =
  var o = UObj(u: x)
  if x < 10:
    inc o.u
    if o.u == 11: symexTarget("hit")

# ---- 4. a ranged array element store ----------------------------------------
proc arrLit(n: int) =
  var a: array[2, R5]
  a[0] = 5
  if n == 1 and a[0] == 5: symexTarget("hit")
proc arrLitRef(n: int) =
  var a: array[2, R5]
  a[0] = 5
  if n == 1 and a[0] == 4: symexTarget("hit")
proc arrLitNoRaise(n: int) =
  var a: array[2, R5]
  a[0] = 5
proc arrVar(v: int) =
  var a: array[2, R5]
  a[0] = v
proc arrVarG(v: int) =
  var a: array[2, R5]
  if v >= 0 and v <= 5: a[0] = v
proc arrVarVal(v: int) =
  var a: array[2, R5]
  a[1] = v
  if a[1] == 3: symexTarget("hit")
proc arrVarValRef(v: int) =
  var a: array[2, R5]
  if v >= 0 and v <= 5:
    a[1] = v
    if a[1] == 7: symexTarget("hit")

# ---- 5. a proc value with no target -----------------------------------------
proc noTarget(h: Holder, n: int) =
  if h != nil and h.cb(n) == 7: symexTarget("hit")

suite "HRV-86b item 1: bool steps":
  test "succ of true raises (sat)":
    check pinFind(succBoolRaise, tRaisedExn("OverflowDefect")).status == sxRaised
  test "succ of false does not (refuted)":
    check pinFind(succBoolG, tRaisedExn("OverflowDefect")).status == sxUnsat
  test "succ(x) is true (sat)":
    check pinFind(succBoolVal, tLabel("hit")).status == sxSat
  test "succ of false is never false (refuted)":
    check pinFind(succBoolValRef, tLabel("hit")).status == sxUnsat
  test "succ(x, 0) raises nothing (refuted)":
    check pinFind(succBoolStep0, tRaisedExn("OverflowDefect")).status == sxUnsat
  test "succ(x, 2) always raises (sat)":
    check pinFind(succBoolStep2, tRaisedExn("OverflowDefect")).status == sxRaised
  test "pred of false raises (sat)":
    check pinFind(predBoolRaise, tRaisedExn("OverflowDefect")).status == sxRaised
  test "pred of true does not (refuted)":
    check pinFind(predBoolG, tRaisedExn("OverflowDefect")).status == sxUnsat
  test "pred(x) is false (sat)":
    check pinFind(predBoolVal, tLabel("hit")).status == sxSat
  test "pred of true is never true (refuted)":
    check pinFind(predBoolValRef, tLabel("hit")).status == sxUnsat
  test "pred(x, 2) always raises (sat)":
    check pinFind(predBoolStep2, tRaisedExn("OverflowDefect")).status == sxRaised
  test "inc of true raises (sat)":
    check pinFind(incBoolRaise, tRaisedExn("OverflowDefect")).status == sxRaised
  test "inc of false does not (refuted)":
    check pinFind(incBoolG, tRaisedExn("OverflowDefect")).status == sxUnsat
  test "inc of false reads true (sat)":
    check pinFind(incBoolVal, tLabel("hit")).status == sxSat
  test "inc of false never reads false (refuted)":
    check pinFind(incBoolValRef, tLabel("hit")).status == sxUnsat
  test "inc by 2 always raises (sat)":
    check pinFind(incBoolStep2, tRaisedExn("OverflowDefect")).status == sxRaised
  test "inc by 0 raises nothing (refuted)":
    check pinFind(incBoolStep0, tRaisedExn("OverflowDefect")).status == sxUnsat
  test "dec of false raises (sat)":
    check pinFind(decBoolRaise, tRaisedExn("OverflowDefect")).status == sxRaised
  test "dec of true does not (refuted)":
    check pinFind(decBoolG, tRaisedExn("OverflowDefect")).status == sxUnsat
  test "dec of true reads false (sat)":
    check pinFind(decBoolVal, tLabel("hit")).status == sxSat
  test "dec of true never reads true (refuted)":
    check pinFind(decBoolValRef, tLabel("hit")).status == sxUnsat
  test "inc of a bool field raises at true (sat)":
    check pinFind(incBoolField, tRaisedExn("OverflowDefect")).status == sxRaised
  test "inc of a bool field at false does not (refuted)":
    check pinFind(incBoolFieldG, tRaisedExn("OverflowDefect")).status == sxUnsat
  test "a bool field steps to true (sat)":
    check pinFind(incBoolFieldVal, tLabel("hit")).status == sxSat
  test "a bool field never steps to false (refuted)":
    check pinFind(incBoolFieldValRef, tLabel("hit")).status == sxUnsat
  test "dec of a bool seq element at false raises (sat)":
    check pinFind(decBoolElem, tRaisedExn("OverflowDefect")).status == sxRaised
  test "dec of a bool seq element at true does not (refuted)":
    check pinFind(decBoolElemG, tRaisedExn("OverflowDefect")).status == sxUnsat

suite "HRV-86b item 2: succ / pred of a range over char":
  test "succ of 'c' is 'd' (sat)":
    check pinFind(succRCVal, tLabel("hit")).status == sxSat
  test "succ never reaches 'e' (refuted)":
    check pinFind(succRCValRef, tLabel("hit")).status == sxUnsat
  test "succ raises nothing, the base type's bounds are the char's (refuted)":
    check pinFind(succRCNoRaise, tRaisedExn("OverflowDefect")).status == sxUnsat
  test "succ does not raise a RangeDefect either (refuted)":
    check pinFind(succRCNoRaise, tRaisedExn("RangeDefect")).status == sxUnsat
  test "pred of 'a' is '`' (sat)":
    check pinFind(predRCVal, tLabel("hit")).status == sxSat
  test "pred never reaches '_' (refuted)":
    check pinFind(predRCValRef, tLabel("hit")).status == sxUnsat
  test "pred raises nothing (refuted)":
    check pinFind(predRCNoRaise, tRaisedExn("OverflowDefect")).status == sxUnsat
  test "succ by 200 passes the char's top (sat)":
    check pinFind(succRCStepRaise, tRaisedExn("OverflowDefect")).status == sxRaised
  test "succ by 100 stays inside the char (refuted)":
    check pinFind(succRCStepOk, tRaisedExn("OverflowDefect")).status == sxUnsat
  test "succ by 100 of 'c' is 199 (sat)":
    check pinFind(succRCStepOkVal, tLabel("hit")).status == sxSat
  test "succ by 100 never reads 'f' (refuted)":
    check pinFind(succRCStepOkRef, tLabel("hit")).status == sxUnsat

suite "HRV-86b item 3: inc / dec of a range over an unsigned base":
  test "inc of 10 reads 11 (sat)":
    check pinFind(incUVal, tLabel("hit")).status == sxSat
  test "inc reads 11 only from 10 (refuted)":
    check pinFind(incUValG, tLabel("hit")).status == sxUnsat
  test "inc raises no OverflowDefect (refuted)":
    check pinFind(incUNoRaise, tRaisedExn("OverflowDefect")).status == sxUnsat
  test "inc raises no RangeDefect (refuted)":
    check pinFind(incURangeDefect, tRaisedExn("RangeDefect")).status == sxUnsat
  test "dec of 0 wraps to 255 (sat)":
    check pinFind(decUWrap, tLabel("hit")).status == sxSat
  test "dec wraps only from 0 (refuted)":
    check pinFind(decUWrapG, tLabel("hit")).status == sxUnsat
  test "inc by 250 of 10 reads 4 (sat)":
    check pinFind(incUStep, tLabel("hit")).status == sxSat
  test "inc by 250 never reads 5 (refuted)":
    check pinFind(incUStepRef, tLabel("hit")).status == sxUnsat
  test "dec by 5 of 3 reads 254 (sat)":
    check pinFind(decUStep, tLabel("hit")).status == sxSat
  test "dec by 5 reads 254 with no wrap only from nowhere (refuted)":
    check pinFind(decUStepRef, tLabel("hit")).status == sxUnsat
  test "inc of a uint64 range reads 11 (sat)":
    check pinFind(incU64Val, tLabel("hit")).status == sxSat
  test "dec of a uint64 range at 0 wraps to high (sat)":
    check pinFind(decU64Wrap, tLabel("hit")).status == sxSat
  test "dec of a uint64 range wraps only from 0 (refuted)":
    check pinFind(decU64WrapG, tLabel("hit")).status == sxUnsat
  test "inc of an unsigned-range field reads 11 (sat)":
    check pinFind(incUField, tLabel("hit")).status == sxSat
  test "inc of an unsigned-range field reads 11 only from 10 (refuted)":
    check pinFind(incUFieldG, tLabel("hit")).status == sxUnsat

suite "HRV-86b item 4: a ranged array element store":
  test "a literal store reads back (sat)":
    check pinFind(arrLit, tLabel("hit")).status == sxSat
  test "a literal store never reads another value (refuted)":
    check pinFind(arrLitRef, tLabel("hit")).status == sxUnsat
  test "a literal store raises nothing (refuted)":
    check pinFind(arrLitNoRaise, tRaisedExn("RangeDefect")).status == sxUnsat
  test "a value past the range raises RangeDefect (sat)":
    check pinFind(arrVar, tRaisedExn("RangeDefect")).status == sxRaised
  test "a guarded value does not (refuted)":
    check pinFind(arrVarG, tRaisedExn("RangeDefect")).status == sxUnsat
  test "a stored value reads back (sat)":
    check pinFind(arrVarVal, tLabel("hit")).status == sxSat
  test "a stored value is never 7 (refuted)":
    check pinFind(arrVarValRef, tLabel("hit")).status == sxUnsat

suite "HRV-86b item 5: a proc value with no target":
  test "the domain of an input's proc is open: a proc the walk never names reaches it":
    # Native probe. The program (`noTarget`) names no proc; any proc of the
    # signature is a possible input, so a havoc over the procs it names
    # would answer `sxUnsat` for a reachable label.
    proc seven(x: int): int {.nimcall.} = 7
    proc other(x: int): int {.nimcall.} = x + 1
    var hits = 0
    template run(p: proc (x: int): int {.nimcall.}) =
      let h = Holder(cb: p)
      if h.cb(1) == 7: inc hits
    run(seven)
    run(other)
    check hits == 1
  test "stays declined by name":
    pinDecline(noTarget, ck("closure_no_target"), ceClosureUnknownCallee)

suite "HRV-86b: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 687
