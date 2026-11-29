## RFC-0016 CRH-11: an assignment whose target's index is a call
## (`a[abs(x) mod 4] = 2`, `a[f(x)] = v`, `a[next()] = v`, `inc a[f(x)]`)
## was the `unsupported nnkAsgn shape` decline. Every shape is judged
## natively (`pinFind`), on both backends, with a sat and an unsat twin; the
## evaluation order of the index call against the value's is pinned where
## the two builds agree.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

var gN: int       ## calls of the counted index proc
var gOrder: int   ## the index call's and the value's, in the order they ran

proc stampIdx(): int =
  gOrder = gOrder * 10 + 1
  1
proc stampVal(): int =
  gOrder = gOrder * 10 + 2
  7
proc nextIdx(): int =
  inc gN
  gN             # 1 on the first call
proc dbl(x: int): int = x * 2 + 1
proc ci(x: int): int = (if x < 0: 1 else: 0)
proc cj(x: int): int = (if x > 5: 1 else: 0)
proc big(x: int): int = x + 100

# builtin call in the index
proc arrAbsMod(k: int8) =
  var a: array[4, int]
  let x = int(k) + 1
  a[abs(x) mod 4] = 2
  if a[0] == 2 and k > 1: symexTarget("hit")             # k = 3
proc arrAbsModUnsat(k: int8) =
  var a: array[4, int]
  let x = int(k) + 1
  a[abs(x) mod 4] = 2
  if a[1] == 2 and a[2] == 2: symexTarget("hit")
proc arrAbs(k: int8) =
  var a: array[4, int]
  let x = int(k) + 1
  a[abs(x)] = 2
  if a[0] == 2: symexTarget("hit")                       # k = -1
proc arrAbsUnsat(k: int8) =
  var a: array[4, int]
  if k < -4 or k > 2: return
  let x = int(k) + 1
  a[abs(x)] = 2
  if a[0] == 2 and a[1] == 2: symexTarget("hit")
proc arrAbsNl(k: int8) =
  var a: array[4, int]
  var x = int(k)
  x = x * x + int(k)
  a[abs(x) mod 4] = 2
  if a[0] == 2 and k > 1: symexTarget("hit")             # k = 3

# user proc in the index
proc seqUser(k: int8) =
  var s = @[0, 0, 0, 0]
  s[dbl(int(k)) mod 4] = 5
  if s[3] == 5 and k > 0: symexTarget("hit")             # k = 1
proc seqUserUnsat(k: int8) =
  var s = @[0, 0, 0, 0]
  if k < 0: return
  s[dbl(int(k)) mod 4] = 5
  if s[0] == 5 and s[2] == 5: symexTarget("hit")
proc arrUser(k: int8) =
  var a: array[4, int]
  a[ci(int(k))] = 5
  if a[1] == 5: symexTarget("hit")
proc arrUserUnsat(k: int8) =
  var a: array[4, int]
  a[ci(int(k))] = 5
  if a[2] == 5: symexTarget("hit")

# a side effect in the index: evaluated once
proc sideOnce(k: int8) =
  var a: array[4, int]
  gN = 0
  a[nextIdx()] = int(k)
  if gN == 1 and a[1] == 3 and k == 3: symexTarget("hit")
proc sideOnceUnsat(k: int8) =
  var a: array[4, int]
  gN = 0
  a[nextIdx()] = int(k)
  if gN != 1 or a[0] != 0: symexTarget("hit")

# the order of the index call and the value's
proc ordIdxFirst(k: int8) =
  var a: array[4, int]
  gOrder = 0
  a[stampIdx()] = stampVal()
  if gOrder == 12 and k == 3: symexTarget("hit")
proc ordValFirst(k: int8) =
  var a: array[4, int]
  gOrder = 0
  a[stampIdx()] = stampVal()
  if gOrder == 21 and k == 3: symexTarget("hit")
proc ordSeqIdxFirst(k: int8) =
  var a = @[0, 0, 0, 0]
  gOrder = 0
  a[stampIdx()] = stampVal()
  if gOrder == 12 and k == 3: symexTarget("hit")
proc ordSeqValFirst(k: int8) =
  var a = @[0, 0, 0, 0]
  gOrder = 0
  a[stampIdx()] = stampVal()
  if gOrder == 21 and k == 3: symexTarget("hit")

# nested
proc nested(k: int8) =
  var a: array[2, array[2, int]]
  a[ci(int(k))][cj(int(k))] = 9
  if a[0][1] == 9: symexTarget("hit")                    # k = 6
proc nestedNeg(k: int8) =
  var a: array[2, array[2, int]]
  a[ci(int(k))][cj(int(k))] = 9
  if a[1][0] == 9: symexTarget("hit")                    # k = -1
proc nestedUnsat(k: int8) =
  var a: array[2, array[2, int]]
  a[ci(int(k))][cj(int(k))] = 9
  if a[1][1] == 9: symexTarget("hit")                    # never both

# inc / compound
proc incCall(k: int8) =
  var a: array[4, int]
  inc a[ci(int(k))]
  if a[1] == 1: symexTarget("hit")
proc incCallUnsat(k: int8) =
  var a: array[4, int]
  inc a[ci(int(k))]
  if a[1] == 1 and a[0] == 1: symexTarget("hit")
proc plusEq(k: int8) =
  var a: array[4, int]
  a[ci(int(k))] += 3
  if a[1] == 3: symexTarget("hit")
proc plusEqUnsat(k: int8) =
  var a: array[4, int]
  a[ci(int(k))] += 3
  if a[1] == 3 and a[0] == 3: symexTarget("hit")
proc plusEqSide(k: int8) =
  var a: array[4, int]
  gN = 0
  a[nextIdx()] += 3
  if gN == 1 and a[1] == 3: symexTarget("hit")
proc plusEqSideUnsat(k: int8) =
  var a: array[4, int]
  gN = 0
  a[nextIdx()] += 3
  if gN != 1 or a[1] != 3: symexTarget("hit")

# out of range from the call
proc oob(k: int8) =
  var a: array[4, int]
  a[big(int(k))] = 1
  if a[0] == 1: symexTarget("hit")
proc noOob(k: int8) =
  var a: array[4, int]
  a[ci(int(k))] = 1
proc oobBuiltin(k: int8) =
  var a: array[4, int]
  a[abs(int(k))] = 1
  symexTarget("hit")


template judged(fn: untyped; want: SymexStatusKind;
                tgt: untyped = tLabel("hit")) =
  let res = pinFind(fn, tgt, pinSettingsConst)
  checkpoint astToStr(fn) & ": " & $res.status & " trusted=" & $res.trusted &
    " " & $res.errors
  check res.status == want
  check res.trusted

suite "CRH-11 (1): a builtin call in the index":
  test "a[abs(x) mod 4] = v, sat and unsat":
    judged(arrAbsMod, sxSat)
    judged(arrAbsModUnsat, sxUnsat)
  test "a[abs(x)] = v, sat and unsat":
    judged(arrAbs, sxSat)
    judged(arrAbsUnsat, sxUnsat)
  test "after a nonlinear step (CRH-10's form)":
    judged(arrAbsNl, sxSat)
  test "the index out of range from the call":
    judged(oobBuiltin, sxRaised, tRaisedExn("IndexDefect"))

suite "CRH-11 (2): a user proc in the index":
  test "s[f(x)] = v on a seq":
    judged(seqUser, sxSat)
    judged(seqUserUnsat, sxUnsat)
  test "a[f(x)] = v on an array":
    judged(arrUser, sxSat)
    judged(arrUserUnsat, sxUnsat)
  test "the index out of range from the call":
    judged(oob, sxRaised, tRaisedExn("IndexDefect"))
    judged(noOob, sxUnsat, tRaisedExn("IndexDefect"))

suite "CRH-11 (3): a side effect in the index runs once":
  test "a[next()] = v":
    judged(sideOnce, sxSat)
    judged(sideOnceUnsat, sxUnsat)
  test "a[next()] += v":
    judged(plusEqSide, sxSat)
    judged(plusEqSideUnsat, sxUnsat)

suite "CRH-11 (4): the index call is evaluated before the value":
  ## Pinned natively on the build the suite runs on (c and cpp): the index
  ## call, then the value's, for an array and for a seq.
  test "array":
    judged(ordIdxFirst, sxSat)
    judged(ordValFirst, sxUnsat)
  test "seq":
    judged(ordSeqIdxFirst, sxSat)
    judged(ordSeqValFirst, sxUnsat)

suite "CRH-11 (5): nested and compound":
  test "a[i(x)][j(x)] = v":
    judged(nested, sxSat)
    judged(nestedNeg, sxSat)
    judged(nestedUnsat, sxUnsat)
  test "inc a[f(x)]":
    judged(incCall, sxSat)
    judged(incCallUnsat, sxUnsat)
  test "a[f(x)] += v":
    judged(plusEq, sxSat)
    judged(plusEqUnsat, sxUnsat)

suite "CRH-11 (6): the walker floor":
  test "symexWalkerVersion >= 607 (an index call in a target is bound once)":
    check parseInt(symexWalkerVersion) >= 607
