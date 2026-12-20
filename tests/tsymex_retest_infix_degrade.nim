## Chapulin round-3 natural-form probe follow-up (§0 clause (b)), walker
## v64. An UNMODELED infix operator in expression position — e.g. `a .. b`
## building an HSlice VALUE in a let/argument position, which the
## bracket-slice interceptors never see — used to abort the whole file's
## compilation at `binopForInfix`'s macro-time `error()` (observed on
## chapulin's real `parseTftpUri`). It now degrades CR-2a-style: a
## classified `feUnsupportedOp` parse error (sevError forces the whole-run
## verdict to sxUnknown), an `mkUnsupported` SND-1 taint, and a typed zero
## dummy so parsing continues. THIS FILE COMPILING is half the pin; the
## classified sxUnknown is the other half.
import std/[unittest, strutils, sequtils]
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/types
import ./s8cu_helpers

proc sliceValue(x: int) =
  if x > 0:
    let r = 1 .. x          # bare `..` infix — an HSlice VALUE, unmodeled
    discard r
    symexTarget("after-slice")

proc sliceValueNo(x: int) =
  ## The refuting twin: the slice is built only for `x > 0`.
  if x > 0:
    let r = 1 .. x
    discard r
    if x < 0: symexTarget("after-slice-no")

suite "symex re-test — unmodeled infix degrades instead of aborting compile":

  test "`a .. b` in expression position: an HSlice value, exact (was a macro error, then a decline)":
    ## An int-bounded `1 .. x` is an `HSlice[int, int]` value the walker now
    ## models (RFC-0016 W-27b/W-27c, 0f18cf81), so the run is exact where it
    ## once declined with `feUnsupportedOp`. Native (c and cpp, `pinFind`)
    ## reaches the label for any `x > 0` (plain Nim c and cpp: `sl(1)`,
    ## `sl(5)` true, `sl(0)` false, the twin false for every x tried); the twin needs `x < 0` under
    ## `x > 0` and is `sxUnsat`.
    let r = pinFind(sliceValue, tLabel("after-slice"))
    check r.status == sxSat
    check r.errors.len == 0
    let no = pinFind(sliceValueNo, tLabel("after-slice-no"))
    check no.status == sxUnsat

suite "symex re-test infix degrade — walker version pin":

  test "walker version floor >= 64":
    check parseInt(symexWalkerVersion) >= 64
