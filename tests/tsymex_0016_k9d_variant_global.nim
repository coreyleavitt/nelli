## RFC-0016 K9d-gN9. A module-level `var` of a case-object (variant) type is
## CARRIED by the witness when every field of every arm is: the walk's entry
## value is a discriminator plus the active arm's fields (as a variant
## parameter's), the witness renders it so, and the replay child assigns the
## whole object (`g = v`, which legally switches the discriminator). A read of
## its entry value is then not ambient: the hit stays a trusted `rsConfirmed`.
## A variant with an arm the witness cannot carry (a `distinct` field, which
## the reader renders as its base, as `GDist` in `s8cd_globals`) stays
## ambient: the child runs with the host's value and confirms a witness that
## does not set it.
import std/[unittest, strutils]
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/soundness
from ./s8cu_helpers import pinFind, show

proc hasKind(errs: seq[SymexErrorInfo]; k: SymexErrorKind): bool =
  for e in errs:
    if e.kind == k: return true
  false

type
  VK = enum vkA, vkB
  VG = object
    n: int
    case kind: VK
    of vkA: a: int
    of vkB: b: string
  VD = distinct int
  VR = object
    case kind: VK
    of vkA: d: VD   # not carriable: `entryValueCarriable` is false for a distinct
    of vkB: s: string

var gV: VG
var gR: VR

proc variantB(k: int) =
  if gV.kind == vkB and gV.b == "hi" and gV.n == 7 and k == 3:
    symexTarget("k9v_b")

proc variantA(k: int) =
  if gV.kind == vkA and gV.a == 41 and k == 3:
    symexTarget("k9v_a")

proc variantDistinct(k: int) =
  if gR.kind == vkB and gR.s == "hi" and k == 3:
    symexTarget("k9v_dist")

suite "K9d-gN9: a variant global's entry value is carried":
  test "the kB arm with a string is carried: trusted, replay-confirmed":
    gV = VG(n: 0, kind: vkA, a: 0)   # the host holds the other arm
    let r = pinFind(variantB, tLabel("k9v_b"))
    checkpoint $r.status & " " & $r.soundness.replay
    check r.status == sxSat
    check r.soundness.replay == rsConfirmed
    check r.trusted
    check scAmbient notin r.soundness.pathTaint
    # The witness carries the global: applying it sets the whole object.
    check r.entryApply.apply != nil
    r.entryApply.apply()
    check gV.kind == vkB
    check gV.b == "hi"
    check gV.n == 7
    r.entryApply.restore()
    check gV.kind == vkA
    check gV.a == 0

  test "the kA arm is carried: trusted, replay-confirmed":
    gV = VG(n: 0, kind: vkB, b: "zz")   # the host holds the other arm
    let r = pinFind(variantA, tLabel("k9v_a"))
    checkpoint $r.status & " " & $r.soundness.replay
    check r.status == sxSat
    check r.soundness.replay == rsConfirmed
    check r.trusted
    check scAmbient notin r.soundness.pathTaint
    r.entryApply.apply()
    check gV.kind == vkA
    check gV.a == 41
    r.entryApply.restore()
    check gV.kind == vkB
    check gV.b == "zz"

  test "a variant with a distinct-field arm stays ambient, not trusted":
    gR = VR(kind: vkB, s: "hi")   # the host's value is what the child holds
    let r = pinFind(variantDistinct, tLabel("k9v_dist"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsAmbient
    check not r.trusted
    check r.errors.hasKind(feGlobalHavoc)
    gR = VR(kind: vkA, d: VD(0))

suite "K9d-gN9":
  test "walker floor":
    check parseInt(symexWalkerVersion) >= 984
