## RFC-0016 PRC-05e. The cases `tsymex_0016_prc05e_orc` and
## `tsymex_0016_prc05e_arc` pin, one file per memory manager (each with its
## `.nim.cfg`), so no test branches on the build. Included, never compiled
## alone.
##
## `let c = s` over a by-value formal `s` while a pointer or a ref the callee
## also gets writes the actual. Under orc and arc the formal is the caller's
## seq header, its payload shared, and cursor inference (Nim 2.2.10
## `compiler/varpartitions.nim` `deps` l. 675) lets `c` borrow from a formal:
## `c` reads the payload the pointer writes. Measured natively (c and cpp;
## orc and arc, each at default, `-d:release`, `-d:danger`): an element write
## through `p[]` or `r.s` is read through `c` (9); a small final object with
## no managed memory is a copy at the call (1); a whole assignment, an `add`
## or a string write through the pointer reads freed or copy-on-write memory
## (no model: declined).
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05e")

type
  R = ref object
    s: seq[int]
  Sm = object
    a, b: int
  H = object
    s: seq[int]

template guardN(): untyped {.dirty.} =
  if n > 100 or n < -100 or n == 9: return

# 1. A pointer reaches the actual: the element write is read through `c`.
proc lfPtr(s: seq[int]; p: ptr seq[int]) =
  let c = s
  p[][0] = 9
  if c[0] == 9: symexTarget("new")
  if c[0] != 9: symexTarget("old")
proc ptrElem(n: int) =
  guardN()
  var s = @[n]
  lfPtr(s, addr s)

# 1h. The formal is an object holding the seq (copied header, shared payload).
proc lfHolder(h: H; p: ptr H) =
  let c = h.s
  p[].s[0] = 9
  if c[0] == 9: symexTarget("new")
  if c[0] != 9: symexTarget("old")
proc ptrHolder(n: int) =
  guardN()
  var h = H(s: @[n])
  lfHolder(h, addr h)

# 2. A ref reaches the actual: the actual is a field of the ref object.
proc lfRef(s: seq[int]; r: R) =
  let c = s
  r.s[0] = 9
  if c[0] == 9: symexTarget("new")
  if c[0] != 9: symexTarget("old")
proc refElem(n: int) =
  guardN()
  let r = R(s: @[n])
  lfRef(r.s, r)

# 3. A small final object is a copy at the call: the pointer write is unseen.
proc lfSmall(o: Sm; p: ptr Sm) =
  let c = o
  p[].a = 9
  if c.a == 9: symexTarget("new")
  if c.a != 9: symexTarget("old")
proc smallObj(n: int) =
  guardN()
  var o = Sm(a: n, b: 2)
  lfSmall(o, addr o)

# 4. No pointer or ref reaches the actual: a copy and a cursor agree.
proc lfPlain(s: seq[int]) =
  var other = @[0]
  let c = s
  other[0] = 9
  if c[0] == 9: symexTarget("new")
  if c[0] != 9: symexTarget("old")
proc plainFormal(n: int) =
  guardN()
  var s = @[n]
  lfPlain(s)

# Declined by name: a whole assignment or an `add` through the pointer frees
# or moves the payload `c` still reads; a string's payload may be a literal
# the write copies first.
proc lfWhole(s: seq[int]; p: ptr seq[int]) =
  let c = s
  p[] = @[9]
  if c[0] == 9: symexTarget("new")
proc ptrWhole(n: int) =
  guardN()
  var s = @[n]
  lfWhole(s, addr s)
proc lfAdd(s: seq[int]; p: ptr seq[int]) =
  let c = s
  p[].add 9
  if c.len == 2: symexTarget("new")
proc ptrAdd(n: int) =
  guardN()
  var s = @[n]
  lfAdd(s, addr s)
proc lfRefWhole(s: seq[int]; r: R) =
  let c = s
  r.s = @[9]
  if c[0] == 9: symexTarget("new")
proc refWhole(n: int) =
  guardN()
  let r = R(s: @[n])
  lfRefWhole(r.s, r)
proc lfStr(s: string; p: ptr string) =
  let c = s
  p[][0] = 'z'
  if c[0] == 'z': symexTarget("new")
proc ptrStr(n: int) =
  guardN()
  var s = "a" & $n
  lfStr(s, addr s)

template twinsNew(p: untyped) =
  check pinFind(p, tLabel("new")).status == sxSat
  check pinFind(p, tLabel("old")).status == sxUnsat

template twinsOld(p: untyped) =
  check pinFind(p, tLabel("old")).status == sxSat
  check pinFind(p, tLabel("new")).status == sxUnsat

proc prc05eSuite*(mmName: string) =
  suite "PRC-05e: a `let` over a by-value formal a pointer writes (" & mmName & ")":
    test "walker version floor":
      check parseInt(symexWalkerVersion) >= 773
    test "a pointer reaches the actual: `c` reads the element write":
      twinsNew(ptrElem)
      twinsNew(ptrHolder)
    test "a ref reaches the actual":
      twinsNew(refElem)
    test "a small final object is a copy at the call":
      twinsOld(smallObj)
    test "no pointer or ref reaches the actual":
      twinsOld(plainFormal)
    test "a whole assignment, an add or a string write: declined by name":
      pinDecline(ptrWhole, declKey, feUnsupportedOp, needle = "memory")
      pinDecline(ptrAdd, declKey, feUnsupportedOp, needle = "memory")
      pinDecline(ptrStr, declKey, feUnsupportedOp, needle = "memory")
      pinDecline(refWhole, declKey, feUnsupportedOp, needle = "memory")
