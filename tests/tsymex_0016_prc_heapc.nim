## RFC-0016 PRC-HEAPC (W-45b). `x of D` where `x` is a value slot of static
## type `B` and `D` a descendant. Natively a value assignment, a conversion
## (`B(d)`), a by-value argument, a returned value, a seq element and a field
## all copy the object header, so `of D` is true on a sliced value (probed on
## c and cpp, 2026-11-28). The model keeps no tag for a value, so every shape
## declines by name; these pins hold the decline until the tag is modelled
## (see the PRC-HEAPC handoff entry for the design).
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

let objCell = cellKey(axTypeClass, "object")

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

suite "PRC-HEAPC":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 546
  test "W-45b: of a descendant on a value slot declines by name":
    pinDecline(a1, objCell, feUnsupportedExprKind, needle = "descendant")
    pinDecline(a1d, objCell, feUnsupportedExprKind, needle = "descendant")
    pinDecline(a2, objCell, feUnsupportedExprKind, needle = "descendant")
    pinDecline(a3, objCell, feUnsupportedExprKind, needle = "descendant")
    pinDecline(a5, objCell, feUnsupportedExprKind, needle = "descendant")
    pinDecline(a6, objCell, feUnsupportedExprKind, needle = "descendant")
    pinDecline(a7, objCell, feUnsupportedExprKind, needle = "descendant")
    pinDecline(a8, objCell, feUnsupportedExprKind, needle = "descendant")
