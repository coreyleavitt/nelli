## Phase 16 A8 — `toHex` / `toBin` fixed-width radix formatting.
##
## Implements BV-nibble-extract + ITE digit-table encoding for fixed-width int
## types (int8/16/32/64, uint8/16/32/64 under ADR-0001 BV abstraction).
## Result is an svString so `toHex(x) == "FF"` dispatches to string-eq
## (cmpString), not BV-eq (eqBV) — the critical dispatch property.
##
## Supported:
##   toHex(x: uint8)         → 2-char uppercase hex (raw two's-complement bits)
##   toHex(x: uint16)        → 4-char hex (same)
##   toBin(x: uint8, 8)      → 8-char binary with literal-len arg
##
## RFC-0016 HRV-73b (walker 647): `toOct` with a signed operand past its
## width and `toHex(x, n)` with a symbolic `n` lower too (the native 64-bit
## digit loop); `tsymex_0016_hrv73b_radix` pins the rest.
##
## Walker version pin: "35" (A7-S1 Rune codepoint model bumped 34→35; A8 landed at 33).

import std/[unittest, strutils]
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

# ---- SUT 1: toHex(x: uint8) full-width, 2 hex chars -------------------------
# toHex(255'u8) == "FF" under Nim std/strutils (raw bits, uppercase, no sign)
proc hexU8(x: uint8) =
  if toHex(x) == "FF":
    symexTarget("hex8")

# ---- SUT 2: toHex(x: uint16) full-width, 4 hex chars ------------------------
# Use "0000" (x=0) — all nibbles = 0, the simplest possible 4-digit constraint.
# This validates the 4-digit zero-padded format for uint16 without complex multi-theory.
proc hexU16(x: uint16) =
  if toHex(x) == "0000":
    symexTarget("hex16")

# ---- SUT 3: toBin(x: int64, 8) → 8-char binary ------------------------------
# toBin takes BiggestInt (= int64 on 64-bit). Use int64 directly to avoid the
# Nim implicit coercion that confuses classifyType. int64 = BV64 under ADR-0001.
# toBin(10'i64, 8) == "00001010": base-2 with 8 literal digits, MS bit first.
proc binLow(x: int64) =
  if toBin(x, 8) == "00001010":
    symexTarget("bin8")

# ---- SUT 4a: toOct past the operand's 64 bits -------------------------------
# toOct takes BiggestInt (= int64). 22 digits read 66 bits: the 22nd digit is
# bit 63 alone (native mask), so "377" (3 chars) never matches 22 digits and
# the 22-digit image of -1 does.
proc octDegrade(x: int64) =
  if toOct(x, 22) == "377":
    symexTarget("oct")
proc octWide(x: int64) =
  if toOct(x, 22) == "1777777777777777777777":
    symexTarget("oct")

# ---- SUT 4b: toHex with symbolic (non-literal) len --------------------------
# `n` is a runtime param: HRV-73b lowers it (a suffix of the 16 digits, or a
# pad over them); `1 <= n <= 100` keeps the `Positive` conversion's raise
# and the allocation bound (a native run past it fails to allocate) off the path.
# toHex is generic (SomeInteger), so uint8 works here.
proc hexDynLen(x: uint8, n: int) =
  if n >= 1 and n <= 100 and toHex(x, n) == "FF":
    symexTarget("hexDyn")
proc hexDynLenD(x: uint8, n: int) =
  if n >= 1 and n <= 100 and toHex(x, n) == "FF" and x != 255:
    symexTarget("hexDyn")

suite "symex Phase 16 A8 — toHex/toBin BV-nibble radix formatting":

  test "toHex(x: uint8) == \"FF\" → sxSat, witness x == 255":
    ## toHex(-1'u8) / toHex(255'u8) produces "FF" — raw two's-complement bits,
    ## uppercase, no sign. The BV-nibble-extract + ITE digit table picks x=255.
    let r = pinFind(hexU8, tLabel("hex8"))
    check r.status == sxSat
    # Witness: x == 255 (the unique uint8 with toHex == "FF")
    check r.witness[0] == 255

  test "toHex(x: uint16) == \"0000\" → sxSat, witness x == 0":
    ## Full-width 4-char hex for uint16: toHex(0'u16) == "0000".
    ## Validates 4-digit zero-padding; all nibbles are 0, simplest 4-char case.
    let r = pinFind(hexU16, tLabel("hex16"))
    check r.status == sxSat
    check r.witness[0] == 0

  test "toBin(x: int64, 8) == \"00001010\" → sxSat, witness x == 10":
    ## toBin takes BiggestInt (= int64); BV64 under ADR-0001.
    ## toBin(10, 8) == "00001010" (binary with literal len=8, MS bit first).
    ## The 1-bit ITE chain covers 8 positions; bits 3 and 1 are set for 10 = 0b1010.
    let r = pinFind(binLow, tLabel("bin8"))
    check r.status == sxSat
    check r.witness[0] == 10

  test "toOct past the operand's 64 bits (HRV-73b)":
    ## A signed toOct past its width lowers: 22 digits never equal "377".
    check pinFind(octDegrade, tLabel("oct")).status == sxUnsat
    check pinFind(octWide, tLabel("oct")).status == sxSat

  test "toHex with a symbolic len (HRV-73b)":
    ## The digits of a symbolic len are a suffix of the 16 digits of the
    ## operand's 64-bit value (n <= 16), or a pad over them.
    let r = pinFind(hexDynLen, tLabel("hexDyn"))
    check r.status == sxSat
    check r.witness[0] == 255
    check pinFind(hexDynLenD, tLabel("hexDyn")).status == sxUnsat

suite "symex Phase 16 A8 — walker version pin":

  test "walker version floor >= 33 (A8 iekRadixFmt introduced at 33)":
    ## A8 (iekRadixFmt) bumped 32→33.
    ## SW pin idiom (RFC §Version-pin discipline, Corey-decided synthesis
    ## 2026-07-12): this incidental feature-test pin migrates to a tolerant
    ## `>=` floor (only the canonical tsymex_phase15_CR2_cachekey.nim keeps
    ## brittle `==`).
    check parseInt(symexWalkerVersion) >= 33
