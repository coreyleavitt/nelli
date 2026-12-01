## RFC-0016 PRC-HEAPC (W-45b). `x of D` where `x` is a value slot of static
## type `B` and `D` a descendant. Natively a value assignment, a conversion
## (`B(d)`), a by-value argument, a returned value, a seq element and a field
## all copy the object header, so `of D` is true on a sliced value (probed on
## c and cpp, 2026-11-28). A hierarchy a program tests so carries the run-type
## tag as hidden fields (`@lvl<j>`) of its value objects: a constructor sets
## it, every copy keeps it, a free value ranges over the type and its
## descendants. Every shape here is judged against the native run.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  B = object of RootObj
    x: int
  D = object of B
    y: int
  E = object of D
    z: int
  H = object
    b: B


proc a1(k: int) =
  let d = D(x: k, y: 7)
  let b: B = d
  if b of D and k == 3: symexTarget("hit")
proc a1d(k: int) =
  let b = B(x: k)
  if b of D and k == 3: symexTarget("hit")
proc a2(k: int) =
  let d = D(x: k, y: 7)
  var b = B(x: 1)
  if k > 5: b = d
  if b of D and k == 7: symexTarget("hit")
proc a3(k: int) =
  let e = E(x: k, y: 7, z: 1)
  let b: B = e
  if b of D and b of E and k == 3: symexTarget("hit")
proc a5(k: int) =
  var h = H(b: B(x: 1))
  h.b = D(x: k, y: 1)
  if h.b of D and k == 3: symexTarget("hit")
proc f6(b: B): bool = b of D
proc a6(k: int) =
  let d = D(x: k, y: 7)
  if f6(d) and k == 3: symexTarget("hit")
proc mk(k: int): B = D(x: k, y: 1)
proc a7(k: int) =
  if mk(k) of D and k == 3: symexTarget("hit")
proc a8(k: int) =
  let d = D(x: k, y: 7)
  let b = B(d)
  if b of D and k == 3: symexTarget("hit")

proc a1u(k: int) =
  let b: B = D(x: k, y: 7)
  if b of E and k == 3: symexTarget("hit")
proc a2u(k: int) =
  let d = D(x: k, y: 7)
  var b = B(x: 1)
  if k > 5: b = d
  if b of D and k == 2: symexTarget("hit")
proc a6u(k: int) =
  if f6(B(x: k)) and k == 3: symexTarget("hit")
proc a9(k: int) =
  var s: seq[B]
  s.add D(x: k, y: 1)
  if s[0] of D and k == 3: symexTarget("hit")
proc a9u(k: int) =
  var s: seq[B]
  s.add B(x: k)
  if s[0] of D and k == 3: symexTarget("hit")
# a free value ranges over the type and its descendants
proc c1(b: B) =
  if b of D and b.x == 3: symexTarget("hit")
proc c2(b: D) =
  if b of E and b.x == 3: symexTarget("hit")
proc c3(b: D) =
  if b of D and b.x == 3: symexTarget("hit")
proc c4(b: B) =
  if b of E and not (b of D): symexTarget("hit")
# a zero value is the type's own object
proc z1(k: int) =
  var b: B
  if b of D and k == 3: symexTarget("hit")
proc z2(k: int) =
  var d: D
  let b: B = d
  if b of D and k == 3: symexTarget("hit")
# `==` compares the fields, not the header
proc q1(k: int) =
  let b: B = D(x: k, y: 7)
  let c = B(x: k)
  if b == c and b of D and k == 3: symexTarget("hit")
proc q2(k: int) =
  let b: B = D(x: k, y: 7)
  let c = B(x: 3)
  if b == c and k == 3: symexTarget("hit")
# a witness of a tagged value sets its fields too
proc w1(b: B) =
  let c = b
  if c of D and c.x == 3 and b.x == 3: symexTarget("hit")
# a program with no such test keeps its terms
proc n1(b: B) =
  if b.x == 3: symexTarget("hit")

# a ref and a value of one hierarchy in one program
type R = ref B
proc m1(r: R; k: int) =
  let b: B = D(x: k, y: 1)
  if b of D and r != nil and r.x == 3 and k == 4: symexTarget("hit")
proc m2(r: R; k: int) =
  if r of D and r != nil: symexTarget("hit")

# the `of` test lives in an iterator the entry runs (static audit gates A: the
# reachability walk once skipped iterator symbols)
iterator itOf(b: B): int =
  if b of D: yield 1 else: yield 0
proc i1(k: int) =
  let d = D(x: k, y: 7)
  for v in itOf(d):
    if v == 1 and k == 3: symexTarget("hit")
proc i1d(k: int) =
  let b = B(x: k)
  for v in itOf(b):
    if v == 1 and k == 3: symexTarget("hit")

suite "PRC-HEAPC":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 548
  test "W-45b: a copy of a descendant keeps its tag":
    check pinFind(a1, tLabel("hit")).status == sxSat
    check pinFind(a1d, tLabel("hit")).status == sxUnsat
    check pinFind(a1u, tLabel("hit")).status == sxUnsat
    check pinFind(a2, tLabel("hit")).status == sxSat
    check pinFind(a2u, tLabel("hit")).status == sxUnsat
    check pinFind(a3, tLabel("hit")).status == sxSat
    check pinFind(a8, tLabel("hit")).status == sxSat
  test "W-45b: a field, an argument, a return, an element":
    check pinFind(a5, tLabel("hit")).status == sxSat
    check pinFind(a6, tLabel("hit")).status == sxSat
    check pinFind(a6u, tLabel("hit")).status == sxUnsat
    check pinFind(a7, tLabel("hit")).status == sxSat
    check pinFind(a9, tLabel("hit")).status == sxSat
    check pinFind(a9u, tLabel("hit")).status == sxUnsat
  test "W-45b: a free value ranges over its descendants":
    check pinFind(c1, tLabel("hit")).status == sxSat
    check pinFind(c2, tLabel("hit")).status == sxSat
    check pinFind(c3, tLabel("hit")).status == sxSat
    check pinFind(c4, tLabel("hit")).status == sxUnsat
    check pinFind(w1, tLabel("hit")).status == sxSat
  test "W-45b: a zero value is the type's own object":
    check pinFind(z1, tLabel("hit")).status == sxUnsat
    check pinFind(z2, tLabel("hit")).status == sxSat
  test "W-45b: structural equality ignores the header":
    check pinFind(q1, tLabel("hit")).status == sxSat
    check pinFind(q2, tLabel("hit")).status == sxSat
  test "W-45b: a ref and a value of one hierarchy":
    check pinFind(m1, tLabel("hit")).status == sxSat
    check pinFind(m2, tLabel("hit")).status == sxSat
  test "W-45b: a program without the test is unchanged":
    check pinFind(n1, tLabel("hit")).status == sxSat
  test "an `of` test inside an iterator the entry runs gates its hierarchy":
    check parseInt(symexWalkerVersion) >= 693
    check pinFind(i1, tLabel("hit")).status == sxSat
    check pinFind(i1d, tLabel("hit")).status == sxUnsat
