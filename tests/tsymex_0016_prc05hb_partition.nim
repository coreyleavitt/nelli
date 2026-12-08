## RFC-0016 PRC-05h-b: more than one may-alias pair in one call, and a
## generic callee's pair.
##
## Nim passes each `var` actual by address, so every `var` formal bound to one
## location reads the others' writes. Measured natively (c and cpp, orc,
## identical): `g3(x, x, x)` with `a = 99` reads `b == 99`, `c == 99`, then
## `c = 7` reads `a == 7` and leaves `x == 7`; the same through a caller's
## `var` formal passed on three times; `f4(x, x, y, y)` with `a = 1; c = 2`
## reads `b == 1`, `d == 2`, and `b = 3` leaves `x == 3`, `y == 2`;
## `t3(s[i], s[j], s[k], s)` over `s = @[10, 20]` reads, for (i, j, k) =
## (0,0,0): `b == c == 99`, `s == @[5, 20]`; (0,1,0): `b == 20`, `c == 99`,
## `s == @[5, 20]`; (1,1,0): `b == 99`, `c == 10`, `s == @[5, 99]`; (0,0,1):
## `s == @[99, 5]`; (1,0,1): `b == 10`, `s == @[10, 5]`. A generic
## `gen[T](a, b: var T)` with `a = 99` reads `b == 99` for `int` and `float`
## (the `int16` instantiation is pinned under `pinFind`'s native judge).
##
## The call forks on every set partition of the candidate actuals the index
## constraints allow, each arm a copy of the callee whose formals in one class
## are spelled as the class's first (`varAliasClasses`).
import std/unittest
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05hb_partition")

template guardN(): untyped {.dirty.} =
  if n > 50 or n < -50 or n == 1 or n == 2 or n == 3 or n == 5 or n == 7:
    return

# ---- 1. one variable three times ----------------------------------------------
proc g3w(a, b, c: var int) =
  a = 99
  if b == 99 and c == 99: symexTarget("hit")
  c = 7
proc g3wRef(a, b, c: var int) =
  a = 99
  if b != 99 or c != 99: symexTarget("hit")
  c = 7
  if a != 7: symexTarget("hit")
proc x3(n: int) =
  guardN()
  var x = n
  g3w(x, x, x)
  if x != 7: symexTarget("after")
proc x3Ref(n: int) =
  guardN()
  var x = n
  g3wRef(x, x, x)
proc passOn(a: var int) = g3w(a, a, a)
proc p3(n: int) =
  guardN()
  var p = n
  passOn(p)
  if p != 7: symexTarget("after")
proc passOnRef(a: var int) = g3wRef(a, a, a)
proc p3Ref(n: int) =
  guardN()
  var p = n
  passOnRef(p)

# ---- 2. two pairs -------------------------------------------------------------
proc f4w(a, b, c, d: var int) =
  a = 1
  c = 2
  if b == 1 and d == 2: symexTarget("hit")
  if b != 1 or d != 2: symexTarget("ref")
  b = 3
proc x4(n, m: int) =
  guardN()
  if m > 50 or m < -50 or m == 1 or m == 2 or m == 3 or m == 5 or m == 7:
    return
  var x = n
  var y = m
  f4w(x, x, y, y)
  if x != 3 or y != 2: symexTarget("after")
  if x == 3 and y == 2: symexTarget("same")

# ---- 3. three elements of one seq at computed indices -------------------------
proc t3w(a, b, c: var int; s: var seq[int]) =
  a = 99
  if b == 99 and c == 99: symexTarget("hit")
  c = 5
proc t3wRef(a, b, c: var int; s: var seq[int]) =
  a = 99
  if b == 99 and s[1] != 99 and s[0] != 99: symexTarget("hit")
  c = 5
proc tri(n, i, j, k: int) =
  guardN()
  if i < 0 or i > 1 or j < 0 or j > 1 or k < 0 or k > 1: return
  var s = @[n, n]
  t3w(s[i], s[j], s[k], s)
  if s[k] != 5: symexTarget("after")
  if i != k and s[i] != 99: symexTarget("after")
  if i == 1 and j == 1 and k == 0 and s[0] == 5 and s[1] == 99:
    symexTarget("shape")
proc triRef(n, i, j, k: int) =
  guardN()
  if i < 0 or i > 1 or j < 0 or j > 1 or k < 0 or k > 1: return
  var s = @[n, n]
  t3wRef(s[i], s[j], s[k], s)

# ---- 4. a generic callee -----------------------------------------------------
proc gen[T](a, b: var T) =
  a = T(99)
  if b == T(99): symexTarget("hit")
proc genRef[T](a, b: var T) =
  a = T(99)
  if b != T(99): symexTarget("hit")
proc gen3[T](a, b: var T; c: var T) =
  b = T(42)
  if a == T(42) and c == T(42): symexTarget("hit")
proc gz(n: int) =
  guardN()
  var z = n
  gen(z, z)
  if z != 99: symexTarget("after")
proc gzRef(n: int) =
  guardN()
  var z = n
  genRef(z, z)
proc gs(n: int) =
  guardN()
  var z = int16(n)
  gen(z, z)
  if z != 99'i16: symexTarget("after")
proc gsRef(n: int) =
  guardN()
  var z = int16(n)
  genRef(z, z)
proc g3u(n, m: int) =
  guardN()
  if m == 42: return
  var u = n
  var v = m
  gen3(u, u, v)
  if u != 42: symexTarget("after")
  if v == 42: symexTarget("v")
proc gIdx(n, i: int) =
  guardN()
  if i < 0 or i > 1: return
  var s = @[n, n]
  gen(s[i], s[0])
  if i == 0 and s[0] != 99: symexTarget("after")
  if i == 1 and s[0] != n: symexTarget("after")

# ---- 5. more candidates than the partition covers ----------------------------
proc f5(a, b, c, d, e: var int) =
  a = 99
  if e == 99: symexTarget("hit")
proc x5(n: int) =
  guardN()
  var x = n
  f5(x, x, x, x, x)

# ---- 6. a magic with two `var` formals ----------------------------------------
proc swapLocal(n: int) =
  guardN()
  var x = n
  swap(x, x)
  if x != n: symexTarget("after")
  if x == n: symexTarget("same")
proc swapOn(a: var int) = swap(a, a)
proc swapPass(n: int) =
  guardN()
  var x = n
  swapOn(x)
  if x != n: symexTarget("after")
  if x == n: symexTarget("same")

suite "RFC-0016 PRC-05h-b: more than one may-alias pair":
  test "one variable three times":
    check pinFind(x3, tLabel("hit")).status == sxSat
    check pinFind(x3, tLabel("after")).status == sxUnsat
    check pinFind(x3Ref, tLabel("hit")).status == sxUnsat

  test "a caller's var formal passed on three times":
    check pinFind(p3, tLabel("hit")).status == sxSat
    check pinFind(p3, tLabel("after")).status == sxUnsat
    check pinFind(p3Ref, tLabel("hit")).status == sxUnsat

  test "two pairs":
    check pinFind(x4, tLabel("hit")).status == sxSat
    check pinFind(x4, tLabel("ref")).status == sxUnsat
    check pinFind(x4, tLabel("after")).status == sxUnsat
    check pinFind(x4, tLabel("same")).status == sxSat

  test "three elements at computed indices":
    check pinFind(tri, tLabel("hit")).status == sxSat
    check pinFind(tri, tLabel("shape")).status == sxSat
    check pinFind(tri, tLabel("after")).status == sxUnsat
    check pinFind(triRef, tLabel("hit")).status == sxUnsat

  test "a generic callee":
    check pinFind(gz, tLabel("hit")).status == sxSat
    check pinFind(gz, tLabel("after")).status == sxUnsat
    check pinFind(gzRef, tLabel("hit")).status == sxUnsat
    check pinFind(gs, tLabel("hit")).status == sxSat
    check pinFind(gs, tLabel("after")).status == sxUnsat
    check pinFind(gsRef, tLabel("hit")).status == sxUnsat
    check pinFind(g3u, tLabel("hit")).status == sxUnsat
    check pinFind(g3u, tLabel("after")).status == sxUnsat
    check pinFind(g3u, tLabel("v")).status == sxUnsat
    check pinFind(gIdx, tLabel("hit")).status == sxSat
    check pinFind(gIdx, tLabel("after")).status == sxUnsat

  test "more than four candidates decline by name, with the count":
    pinDecline(x5, declKey, feUnsupportedOp, needle = "in 52 ways")

  test "a magic's two var formals: swap(a, a) passed on is exact":
    # `swap` is lowered by the magic axis, not specialised (`varAliasLinks`
    # skips a magic); native: `swap(x, x)` leaves `x` as it was.
    check pinFind(swapLocal, tLabel("after")).status == sxUnsat
    check pinFind(swapLocal, tLabel("same")).status == sxSat
    check pinFind(swapPass, tLabel("after")).status == sxUnsat
    check pinFind(swapPass, tLabel("same")).status == sxSat
