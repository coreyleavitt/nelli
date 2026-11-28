## RFC-0016 PRC-STR-a (W-35): `==` and `!=` on seq, array and tuple. Each
## shape goes through `symexFind` and its definite verdict is pinned against
## the compiled program's own run (`pinExact`): a seq of atoms (the
## quantifier-free length-and-element form), an array, a tuple of mixed
## atoms, nested seq, array and tuple elements, float elements (IEEE `==`:
## NaN is unequal to itself, +0.0 equals -0.0), a symbolic length, and an
## element type with a user's `==` (walked through the instance Nim
## resolved, so the user's runs). A seq compared with itself over a float
## element declines by name: Nim answers that by payload address.
import std/[unittest, strutils, math]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  Ev = enum evA, evB
  Uo = object
    v: int
  Pair = tuple[a: int, b: seq[int]]

proc `==`(x, y: Uo): bool = x.v mod 3 == y.v mod 3

proc seqInt(a: int) =
  if @[a, 2] == @[4, 2]: symexTarget("hit")
proc seqIntNe(a: int) =
  if @[a, 2] != @[4, 2] and a == 4: symexTarget("hit")
proc arrInt(a: int) =
  let x = [a, 2, 3]
  if x == [4, 2, 3]: symexTarget("hit")
proc arrNe(a: int) =
  let x = [a, 2]
  if x != [4, 2] and a == 4: symexTarget("hit")
proc arrNeHit(a: int) =
  let x = [a, 2]
  if x != [4, 2]: symexTarget("hit")
proc tupMixed(a: int) =
  if (a, "x", 1.5) == (4, "x", 1.5): symexTarget("hit")
proc tupNe(a: int) =
  if (a, "x", 1.5) != (4, "x", 1.5) and a == 4: symexTarget("hit")
proc tupSeq(a: int) =
  let t: Pair = (a, @[1, 2])
  if t == (4, @[1, 2]): symexTarget("hit")
proc nestSeq(a: int) =
  if @[@[a], @[2, 3]] == @[@[4], @[2, 3]]: symexTarget("hit")
proc nestSeqDead(a: int) =
  if @[@[a], @[2, 3]] == @[@[4], @[2, 3]] and a != 4: symexTarget("hit")
proc nestSeqLen(a: int) =
  if @[@[a]] == @[@[4, 5]]: symexTarget("hit")
proc seqOfTup(a: int) =
  if @[(a, 1), (2, 3)] == @[(4, 1), (2, 3)]: symexTarget("hit")
proc arrOfArr(a: int) =
  if [[a, 1], [2, 3]] == [[4, 1], [2, 3]]: symexTarget("hit")
proc arrOfArrDead(a: int) =
  if [[a, 1], [2, 3]] == [[4, 1], [2, 3]] and a != 4: symexTarget("hit")
proc seqOfArr(a: int) =
  if @[[a, 1]] == @[[4, 1]]: symexTarget("hit")
proc enumSeq(a: bool) =
  if @[evA, (if a: evB else: evA)] == @[evA, evB]: symexTarget("hit")
proc strSeqNest(a: string) =
  if @[@[a, "b"]] == @[@["a", "b"]]: symexTarget("hit")

proc nanSeq(a: float) =
  if not (@[a] == @[a]): symexTarget("hit")
proc nanArr(a: float) =
  if not ([a, 1.0] == [a, 1.0]): symexTarget("hit")
proc nanTup(a: float) =
  if not ((a, 1) == (a, 1)): symexTarget("hit")
proc nanNest(a: float) =
  if not (@[@[a]] == @[@[a]]): symexTarget("hit")
proc zeroArr(a: float) =
  if [a] == [0.0] and 1.0 / a < 0.0: symexTarget("hit")
proc zeroSeq(a: float) =
  if @[a] == @[0.0] and 1.0 / a < 0.0: symexTarget("hit")
proc zeroNest(a: float) =
  if @[[a]] == @[[0.0]] and 1.0 / a < 0.0: symexTarget("hit")
proc selfSeqNan(a: float) =
  let s = @[a]
  if s == s and a != a: symexTarget("hit")

proc symLen(s: seq[int]) =
  if s == @[1, 2, 3] and s.len == 3: symexTarget("hit")
proc symLenDead(s: seq[int]) =
  if s == @[1, 2, 3] and s.len != 3: symexTarget("hit")
proc symLenCat(s: seq[int]) =
  if s == s & @[0]: symexTarget("hit")
proc symLenNest(s: seq[seq[int]]) =
  if s == @[@[1], @[2, 3]]: symexTarget("hit")
proc symLenNestDead(s: seq[seq[int]]) =
  if s == @[@[1], @[2, 3]] and s.len != 2: symexTarget("hit")

proc userSeq(a: int) =
  if @[Uo(v: a)] == @[Uo(v: 4)]: symexTarget("hit")
proc userSeqNe(a: int) =
  if @[Uo(v: a)] != @[Uo(v: 4)] and a mod 3 == 1: symexTarget("hit")
proc userArr(a: int) =
  if [Uo(v: a)] == [Uo(v: 4)]: symexTarget("hit")
proc userTup(a: int) =
  if (Uo(v: a), 1) == (Uo(v: 4), 1): symexTarget("hit")
proc userNest(a: int) =
  if @[[Uo(v: a)]] == @[[Uo(v: 4)]]: symexTarget("hit")

let eqCell = cellKey(axStdlibBody, "system.==")
let idom = sampled([low(int), -3, 0, 1, 4, 7, 10, 13, high(int)])
let fdom = sampled([NaN, 0.0, -0.0, 1.0, -1.5, Inf, NegInf])
let bdom = exhaustive([false, true])
let sdom = sampled(["", "a", "b", "ab"])
let sqdom = sampled(@[@[1, 2, 3], @[], @[1, 2], @[1, 2, 3, 4], @[0]])
let sqqdom = sampled(@[@[@[1], @[2, 3]], @[], @[@[1]], @[@[1], @[2]],
                       @[@[1], @[2, 3], @[]]])

suite "PRC-STR-a: == and != on seq, array and tuple":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 514

  test "seq of int: sat":
    check pinExact(seqInt, eqCell, domain = idom).status == sxSat
    check pinExact(seqIntNe, eqCell, domain = idom).status == sxUnsat

  test "array: element-wise over the index range":
    check pinExact(arrInt, eqCell, domain = idom).status == sxSat
    check pinExact(arrNe, eqCell, domain = idom).status == sxUnsat
    check pinExact(arrNeHit, eqCell, domain = idom).status == sxSat

  test "tuple of mixed atoms":
    check pinExact(tupMixed, eqCell, domain = idom).status == sxSat
    check pinExact(tupNe, eqCell, domain = idom).status == sxUnsat

  test "tuple holding a seq":
    check pinExact(tupSeq, eqCell, domain = idom).status == sxSat

  test "nested seq":
    check pinExact(nestSeq, eqCell, domain = idom).status == sxSat
    check pinExact(nestSeqDead, eqCell, domain = idom).status == sxUnsat
    check pinExact(nestSeqLen, eqCell, domain = idom).status == sxUnsat

  test "seq of tuple, array of array, seq of array":
    check pinExact(seqOfTup, eqCell, domain = idom).status == sxSat
    check pinExact(arrOfArr, eqCell, domain = idom).status == sxSat
    check pinExact(arrOfArrDead, eqCell, domain = idom).status == sxUnsat
    check pinExact(seqOfArr, eqCell, domain = idom).status == sxSat

  test "enum and nested string elements":
    check pinExact(enumSeq, eqCell, domain = bdom).status == sxSat
    check pinExact(strSeqNest, eqCell, domain = sdom).status == sxSat

  test "float elements compare as IEEE: NaN unequal to itself":
    check pinExact(nanSeq, eqCell, domain = fdom).status == sxSat
    check pinExact(nanArr, eqCell, domain = fdom).status == sxSat
    check pinExact(nanTup, eqCell, domain = fdom).status == sxSat
    check pinExact(nanNest, eqCell, domain = fdom).status == sxSat

  test "float elements compare as IEEE: -0.0 equals 0.0":
    check pinExact(zeroArr, eqCell, domain = fdom).status == sxSat
    check pinExact(zeroSeq, eqCell, domain = fdom).status == sxSat
    check pinExact(zeroNest, eqCell, domain = fdom).status == sxSat

  test "a seq compared with itself over a float element declines (PRC-STR-a2)":
    pinDecline(selfSeqNan, eqCell, feUnsupportedOp, needle = "payload")

  test "symbolic length: the length conjunct and the element-wise formula":
    check pinExact(symLen, eqCell, domain = sqdom).status == sxSat
    check pinExact(symLenDead, eqCell, domain = sqdom).status == sxUnsat
    check pinExact(symLenCat, eqCell, domain = sqdom).status == sxUnsat
    check pinExact(symLenNest, eqCell, domain = sqqdom).status == sxSat
    check pinExact(symLenNestDead, eqCell, domain = sqqdom).status == sxUnsat

  test "an element type with a user's ==: the user's runs":
    check pinExact(userSeq, eqCell, domain = idom).status == sxSat
    check pinExact(userSeqNe, eqCell, domain = idom).status == sxUnsat
    check pinExact(userArr, eqCell, domain = idom).status == sxSat
    check pinExact(userTup, eqCell, domain = idom).status == sxSat
    check pinExact(userNest, eqCell, domain = idom).status == sxSat
