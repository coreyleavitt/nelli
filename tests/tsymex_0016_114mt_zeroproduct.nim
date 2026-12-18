## RFC-0016 slice 114mt: `float(n) * 0.0` is a signed zero, not a multiply.
## A float converted from a machine integer is finite, and IEEE 754 makes the
## product of a finite value and a zero that zero with the XOR of the two
## signs, in every rounding mode; the sign of `float(n)` is `n < 0` (0
## converts to +0.0). `arithFloat` lowered it as `fp.mul` over `to_fp`, which
## Z3 bit-blasts as a 53-bit multiplier: the HRV-13h zero-key pin
## (`Table[float, int]` keyed `float(-a - 1) * 0.0`) ran 116 flip attempts to
## `cfoTimedOut`, about 390 s of `tsymex_0016_hrv13h_mappedtbl`'s run.
##
## Pinned by verdicts (each sign, each zero, an UNSAT) and by cost against a
## twin that states the rewrite in the source: the walks differ only in the
## product, so the product program's Z3 units are bounded by twice the twin's
## plus a fixed slack. Measured (Z3 5.1.0) before the rewrite: 226357 / 419
## units on `neg`, 86432 / 454 on `pos`, 89655 / 28 on `never`.
import std/[unittest, strutils, math]
import nelli
import nelli/symex
import nelli/smt/runtime
import nelli/smt/canonicalize
import ./s8cu_helpers

proc prodPos(a: int) =
  let z = float(a) * 0.0
  if signbit(z): symexTarget("neg")
  else: symexTarget("pos")
  if a >= 0 and signbit(z): symexTarget("never")

proc twinPos(a: int) =
  let z = (if a < 0: -0.0 else: 0.0)
  if signbit(z): symexTarget("neg")
  else: symexTarget("pos")
  if a >= 0 and signbit(z): symexTarget("never")

proc prodNeg(a: int) =
  # a negative zero factor, on the left: the sign flips
  let z = -0.0 * float(a)
  if signbit(z): symexTarget("neg")
  if a < 0 and signbit(z): symexTarget("never")

proc prodU(a: uint32) =
  # an unsigned source is never negative
  let z = float(a) * -0.0
  if not signbit(z): symexTarget("never")

const slackUnits = 10_000
  ## Z3's own variation between two equal queries; far under one multiply.

template spend(body: untyped): int =
  block:
    let u0 = ownContextUnits
    body
    ownContextUnits - u0

suite "114mt: the product of an integer-sourced float and a zero":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 973

  template twins(lab: static string; want: SymexStatusKind) =
    test "the product's " & lab & " target costs what the stated zero's does":
      var ps, ts: SymexStatusKind
      let pu = spend:
        let r = symexFind(prodPos, tLabel(lab))
        ps = r.status
        if lab == "neg" and r.status == sxSat: check r.witness[0] < 0
        if lab == "pos" and r.status == sxSat: check r.witness[0] >= 0
        if r.status == sxSat:
          check lab in nativeHits(prodPos(r.witness[0]))   # native replay
      let tu = spend:
        ts = symexFind(twinPos, tLabel(lab)).status
      echo "114mt ", lab, ": product units=", pu, " twin units=", tu
      check ps == want
      check ts == want
      check pu <= 2 * tu + slackUnits

  twins("neg", sxSat)
  twins("pos", sxSat)
  twins("never", sxUnsat)

  test "a negative zero factor flips the sign":
    let r = symexFind(prodNeg, tLabel("neg"))
    check r.status == sxSat
    if r.status == sxSat:
      check r.witness[0] >= 0   # -0.0 * +0.0 is -0.0
      check "neg" in nativeHits(prodNeg(r.witness[0]))   # native replay
    check symexFind(prodNeg, tLabel("never")).status == sxUnsat

  test "an unsigned source times -0.0 is -0.0":
    check symexFind(prodU, tLabel("never")).status == sxUnsat
