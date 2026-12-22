## RFC-0016 PRC-STR-b (W-34): `$` of a seq, array, tuple, object, set and
## cstring. system's generic `$` (dollars.nim `collectionToString`,
## objectdollar, the tuple `$`) is walked as ordinary code through the
## routine-call path; `addQuoted` of a string or a char is modelled for the
## bytes it leaves alone and `addInt` is `$` of the integer. Every definite
## verdict is pinned against the compiled run (`pinExact`).
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  Pt = object
    x: int
    name: string
  Tn = tuple[a: int, b: string]
  Tu = (int, char)

proc seqI(a: int) =
  let s = @[a, 2]
  if $s == "@[1, 2]": symexTarget("hit")
proc seqIDead(a: int) =
  let s = @[a, 2]
  if $s == "@[1, 2]" and a != 1: symexTarget("hit")
proc seqNeg(a: int) =
  let s = @[a, -3]
  if $s == "@[-7, -3]": symexTarget("hit")
proc seqS(a: string) =
  let s = @[a, "b"]
  if $s == "@[\"x\", \"b\"]": symexTarget("hit")
proc seqSLit(a: int) =
  let s = @["x", "b"]
  if $s == "@[\"x\", \"b\"]" and a == 1: symexTarget("hit")
proc seqSLitDead(a: int) =
  let s = @["x", "b"]
  if $s == "@['x', 'b']" and a == 1: symexTarget("hit")
proc seqC(a: char) =
  let s = @[a, 'b']
  if $s == "@['x', 'b']": symexTarget("hit")
proc seqE(a: int) =
  let s: seq[int] = @[]
  if $s == "@[]" and a == 1: symexTarget("hit")
proc seqEDead(a: int) =
  let s: seq[int] = @[]
  if $s == "@[ ]" and a == 1: symexTarget("hit")
proc arrI(a: int) =
  let s = [a, 2, 3]
  if $s == "[1, 2, 3]": symexTarget("hit")
proc arrIDead(a: int) =
  let s = [a, 2, 3]
  if $s == "[1, 2, 3]" and a != 1: symexTarget("hit")
proc tupN(a: int) =
  let s: Tn = (a, "x")
  if $s == "(a: 1, b: \"x\")": symexTarget("hit")
proc tupU(a: int) =
  let s: Tu = (a, 'x')
  if $s == "(1, 'x')": symexTarget("hit")
proc tupUDead(a: int) =
  let s: Tu = (a, 'x')
  if $s == "(1, 'x')" and a != 1: symexTarget("hit")
proc objP(a: int) =
  let s = Pt(x: a, name: "x")
  if $s == "(x: 1, name: \"x\")": symexTarget("hit")
proc setR(a: int) =
  if a in 0 .. 7:
    let s = {range[0 .. 7](a), range[0 .. 7](3)}
    if $s == "{1, 3}": symexTarget("hit")
proc setRDead(a: int) =
  if a in 0 .. 7:
    let s = {range[0 .. 7](a), range[0 .. 7](3)}
    if $s == "{1, 3}" and a != 1: symexTarget("hit")
proc cstr(a: int) =
  let s: cstring = "hi"
  if $s == "hi" and a == 1: symexTarget("hit")
proc lenS(a: int) =
  let s = @[a, 2]
  if len($s) == 7: symexTarget("hit")
proc lenSDead(a: int) =
  let s = @[a, 22]
  if len($s) == 7 and a < 10 and a >= 0: symexTarget("hit")

let dollarCell = cellKey(axStdlibBody, "dollars.$")
let quoteCell = cellKey(axStdlibBody, "system.addQuoted")
let idom = sampled([low(int), -7, -3, 0, 1, 2, 4, 7, 10, 13, high(int)])
let cdom = sampled(['a', 'b', 'x', '\'', '"', '\\', '\n', '\0'])
let sdom = sampled(["", "a", "x", "b", "xy", "q\"q"])

suite "PRC-STR-b: $ of seq, array, tuple, object, set, cstring":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 537

  test "seq of int, a negative element, and the dead conjunct":
    check pinExact(seqI, dollarCell, domain = idom).status == sxSat
    check pinExact(seqI, cellKey(axStdlibBody, "dollars.collectionToString"), domain = idom).status == sxSat
    check pinExact(seqIDead, dollarCell, domain = idom).status == sxUnsat
    check pinExact(seqNeg, dollarCell, domain = idom).status == sxSat

  test "seq of string: the quotes addQuoted adds":
    check pinExact(seqS, quoteCell, domain = sdom).status == sxSat
    check pinExact(seqSLit, quoteCell, domain = idom).status == sxSat
    check pinExact(seqSLitDead, quoteCell, domain = idom).status == sxUnsat

  test "seq of char: single quotes":
    check pinExact(seqC, quoteCell, domain = cdom).status == sxSat

  test "empty seq":
    check pinExact(seqE, dollarCell, domain = idom).status == sxSat
    check pinExact(seqEDead, dollarCell, domain = idom).status == sxUnsat

  test "array":
    check pinExact(arrI, dollarCell, domain = idom).status == sxSat
    check pinExact(arrIDead, dollarCell, domain = idom).status == sxUnsat

  test "tuple, named and unnamed fields":
    check pinExact(tupN, dollarCell, domain = idom).status == sxSat
    check pinExact(tupU, dollarCell, domain = idom).status == sxSat
    check pinExact(tupUDead, dollarCell, domain = idom).status == sxUnsat

  test "object":
    check pinExact(objP, dollarCell, domain = idom).status == sxSat
    check pinExact(objP, cellKey(axStdlibBody, "objectdollar.$"), domain = idom).status == sxSat

  test "set of a range":
    check pinExact(setR, dollarCell, domain = idom).status == sxSat
    check pinExact(setRDead, dollarCell, domain = idom).status == sxUnsat

  test "cstring":
    check pinExact(cstr, dollarCell, domain = idom).status == sxSat

  test "$ under len":
    check pinExact(lenS, dollarCell, domain = idom).status == sxSat
    check pinExact(lenSDead, dollarCell, domain = idom).status == sxUnsat
