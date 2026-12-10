## RFC-0016 PRC-07 slice B: the union image is carried only for a variant type
## that is plain bits (`supportsCopyMem`). A discriminator write on a type with
## lifetime hooks runs the old arm's destructor/reset, so the old bytes are not
## the new arm's slots; the new arm is the sound havoc (`dwmHavoc`,
## `feUncheckedDiscBytes`). Built with `--fieldChecks:off` (its `.nim.cfg`).
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/errorkind
import ./s8cu_helpers

type
  K = enum ka, kb
  Plain = object
    case k: K
    of ka: a: int
    of kb: b: int
  Hooked = object
    case k: K
    of ka: a: int
    of kb: b: int

var copies = 0
proc `=copy`(d: var Hooked; s: Hooked) =
  inc copies
  d.k = s.k

proc sutPlain(v: int) =
  var x = Plain(k: ka, a: v)
  x.k = kb
  if x.b == 3: symexTarget("hit")

proc sutHooked(v: int) =
  var x = Hooked(k: ka, a: v)
  x.k = kb
  if x.b == 3: symexTarget("hit")

suite "PRC-07 slice B: the union image needs supportsCopyMem":
  test "a plain-bits variant stays exact on a branch-changing write":
    # c holds the union image, so its verdict is pinned (the witness replays
    # with field checks off); cpp's havoc model is not a definite verdict
    let r = when defined(cpp): symexFind(sutPlain, tLabel("hit"))
            else: pinFind(sutPlain, tLabel("hit"))
    checkpoint show(r.errors)
    when defined(cpp):
      # cpp holds no image. RFC-0016 PRC-53b: the old member stays the active
      # one, so the read through the new arm is the inactive member, decided
      # undefined (it was the havoc model, `feUncheckedDiscBytes`, before)
      check not r.errors.named(feUncheckedDiscBytes)
      check symexFind(sutPlain,
                      tUndefined({UbKind(ubInactiveVariantField)})).status ==
            sxSat
    else:
      check r.status == sxSat
      check r.witness[0] == 3
      check not r.errors.named(feUncheckedDiscBytes)

  test "a variant with a user copy hook is never a trusted exact verdict":
    # RFC-0016 PRC-53b models the discriminator write of a scalar-only hooked
    # variant (it zeroes the case), so the havoc model (`feUncheckedDiscBytes`)
    # is no longer reached: the program declines earlier. The hook copies only
    # the discriminator, so it is not the plain copy the walk models an
    # assignment by, and every read it may reach declines on the hook
    # (`hookcopy/unlisted`), which is right: it may also write a global.
    let r = symexFind(sutHooked, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status notin {sxSat, sxUnsat}
    var named = false
    for e in r.errors:
      if e.kind == feGlobalRouteUnproved and "`=copy`" in e.msg: named = true
    check named
