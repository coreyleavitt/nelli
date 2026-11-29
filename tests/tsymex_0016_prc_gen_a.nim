## RFC-0016 PRC-GEN (PRC-42), part a: `std/options.Option[T]`. For a value
## type T it is the object `(val: T, has: bool)`, read as a user generic
## object and walked by `options`' own bodies (`some`, `none`, `isSome`,
## `isNone`, `get`, `get(default)`, `==`). `get` of a `none` raises
## `UnpackDefect`. An `Option` of a pointer type stores `none` as `nil` in a
## one-field object and declines by name. Each definite verdict is pinned
## against the compiled program's own run.
import std/[unittest, strutils, options]
import nelli
import nelli/symex
import ./s8cu_helpers

type R = ref object
  a: int

proc o1(n: int) =
  let o = some(n)
  if o.isSome and o.get == 5: symexTarget("hit")
proc o1d(n: int) =
  let o = some(n)
  if o.isNone: symexTarget("hit")
proc o2(n: int) =
  let o = none(int)
  if o.isNone and n == 1: symexTarget("hit")
proc o2d(n: int) =
  let o = none(int)
  if o.isSome and n == 1: symexTarget("hit")
proc o3(n: int) =
  let o = if n > 3: some(n) else: none(int)
  if o.isSome and o.get == 9: symexTarget("hit")
proc o3d(n: int) =
  let o = if n > 3: some(n) else: none(int)
  if o.isSome and o.get == 2: symexTarget("hit")
proc o4(n: int) =
  let o = if n > 3: some(n) else: none(int)
  if o.get(7) == 7 and n == 2: symexTarget("hit")
proc o4d(n: int) =
  let o = if n > 3: some(n) else: none(int)
  if o.get(7) == 7 and n == 5: symexTarget("hit")
proc o5(n: int) =
  if some(n) == some(4): symexTarget("hit")
proc o5d(n: int) =
  if some(n) == some(4) and n != 4: symexTarget("hit")
proc o6(n: int) =
  if some(n) == none(int) and n == 4: symexTarget("hit")
proc o7(n: int) =
  if none(int) == none(int) and n == 4: symexTarget("hit")
proc o8(s: string) =
  let o = some(s)
  if o.isSome and o.get == "ab": symexTarget("hit")
proc o9(n: int) =
  let o = if n > 3: some(n) else: none(int)
  if o.get == 9: symexTarget("hit")
proc o9d(n: int) =
  let o = if n > 3: some(n) else: none(int)
  if n > 3 and o.get == 2: symexTarget("hit")
proc o10(n: int) =
  var o = some(n)
  o = none(int)
  if o.isNone and n == 0: symexTarget("hit")
proc o11(n: int) =
  let a = some(n)
  let b = a
  if b == a and b.get == 8: symexTarget("hit")
proc o12(n: int) =
  let o = option(n)
  if o.isSome and o.get == 6: symexTarget("hit")
proc o13(n: int) =
  var o = some(n)
  o.get = 5
  if o.get == 5 and n == 1: symexTarget("hit")

suite "PRC-GEN a: std/options.Option":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 534

  test "the rows' cells are exact":
    discard pinExact(o1, cellKey(axStdlibBody, "options.Option"))
    discard pinExact(o2, cellKey(axStdlibBody, "options.none"))
    discard pinExact(o12, cellKey(axStdlibBody, "options.option"))
    discard pinExact(o5, cellKey(axStdlibBody, "options.=="))

  test "some and the queries":
    check pinFind(o1, tLabel("hit")).status == sxSat
    check pinFind(o1d, tLabel("hit")).status == sxUnsat
    check pinFind(o8, tLabel("hit")).status == sxSat

  test "none":
    check pinFind(o2, tLabel("hit")).status == sxSat
    check pinFind(o2d, tLabel("hit")).status == sxUnsat
    check pinFind(o10, tLabel("hit")).status == sxSat

  test "an option chosen on a branch":
    check pinFind(o3, tLabel("hit")).status == sxSat
    check pinFind(o3d, tLabel("hit")).status == sxUnsat

  test "get with a default":
    check pinFind(o4, tLabel("hit")).status == sxSat
    check pinFind(o4d, tLabel("hit")).status == sxUnsat

  test "equality compares presence, then the values":
    check pinFind(o5, tLabel("hit")).status == sxSat
    check pinFind(o5d, tLabel("hit")).status == sxUnsat
    check pinFind(o6, tLabel("hit")).status == sxUnsat
    check pinFind(o7, tLabel("hit")).status == sxSat
    check pinFind(o11, tLabel("hit")).status == sxSat

  test "option(x) of a value type is some":
    check pinFind(o12, tLabel("hit")).status == sxSat

  test "get of a none raises UnpackDefect":
    check pinFind(o9, tRaisedExn("UnpackDefect")).status == sxRaised
    check pinFind(o9d, tLabel("hit")).status == sxUnsat

  test "an assignment to the var result of get declines by name (PRC-36)":
    let r = symexFind(o13, tLabel("hit"))
    check not r.trusted
    check r.errors.named(feUnsupportedStmtKind)
    check "get(o) = 5" in show(r.errors)

  test "an Option parameter is a free (val, has) pair":
    proc op(o: Option[int]) =
      if o.isSome and o.get == 3: symexTarget("hit")
    let r = symexFind(op, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat

  test "an Option of a proc type declines by name":
    # PRC-42b made an Option of a ref/ptr exact; a proc stays declined.
    proc orf(o: Option[proc (x: int): int {.closure.}]) =
      if o.isSome: symexTarget("hit")
    let r = symexFind(orf, tLabel("hit"))
    check not r.trusted
    check r.errors.named(feUnsupportedParamType)
    check "pointer type" in show(r.errors)
