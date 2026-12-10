## RFC-0016 PRC-05u (walker 874, placeholder) -- `inc`, `dec` and `swap` on a
## character of a string reached through a pointer (`inc(p[][k])`, `p: ptr
## string`): the character's read and store through the plain assignment's arm
## (`readWriteTarget` takes a string pointee, `iekStrSetAt`), exact where each
## declined. `char` ordinal bounds keep a step past '\255' or below '\0' an
## `OverflowDefect`; the index is checked. Split out of `k6a_maywrite` (its
## PRC-05t home) because the swap pins' solver and replay cost doubled that
## suite's time on the cpp backend under load.
##
## RFC-0016 INT-112 (open): a step on a LITERAL-BACKED string crashes natively
## where the walker through a pointer answers reachable; recorded at the end.
import std/[unittest, strutils]
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

# PRC-05u: a character of a string through a pointer
var gstr: string
var gps: ptr string
proc wStrInc(n: int) =
  if n < 0 or n > 3: return
  gstr = "a"
  gstr[0] = gstr[0]  # unshare the literal: a cpp literal is read-only
  gps = addr gstr
  inc(gps[][0])
  symexTarget("wStrInc_ok")
proc wStrIncVal(n: int) =
  ## the stepped byte is read back: the old byte is gone
  if n < 0 or n > 200: return
  gstr = "x"
  gstr[0] = char(n)
  gps = addr gstr
  inc(gps[][0])
  if gstr[0] == char(n + 1): symexTarget("wStrIncVal_new")
  if gstr[0] == char(n): symexTarget("wStrIncVal_old")
proc wStrDecVal(n: int) =
  if n < 1 or n > 200: return
  gstr = "x"
  gstr[0] = char(n)
  gps = addr gstr
  dec(gps[][0])
  if gstr[0] == char(n - 1): symexTarget("wStrDecVal_new")
  if gstr[0] == char(n): symexTarget("wStrDecVal_old")
proc wStrIncN(n: int) =
  if n < 0 or n > 100: return
  gstr = "xy"
  gstr[1] = char(n)
  gps = addr gstr
  inc(gps[][1], 5)
  if gstr[1] == char(n + 5) and gstr[0] == 'x': symexTarget("wStrIncN_new")
  if gstr[1] == char(n): symexTarget("wStrIncN_old")
proc wStrIncVar(n: int) =
  ## the index is a variable
  if n < 0 or n > 2: return
  gstr = "abc"
  gstr[0] = gstr[0]  # unshare the literal: a cpp literal is read-only
  gps = addr gstr
  inc(gps[][n])
  if gstr[n] == char(ord("abc"[n]) + 1): symexTarget("wStrIncVar_new")
  if gstr[n] == "abc"[n]: symexTarget("wStrIncVar_old")
proc wStrOvf(n: int) =
  ## past '\255': n in 0 .. 1 is a defect, 2 .. 3 steps
  if n < 0 or n > 3: return
  gstr = "x"
  gstr[0] = char(255 - n)
  gps = addr gstr
  inc(gps[][0], 2)
  symexTarget("wStrOvf_ok")
proc wStrOvfAll(n: int) =
  if n < 0 or n > 1: return
  gstr = "x"
  gstr[0] = char(255 - n)
  gps = addr gstr
  inc(gps[][0], 2)
  symexTarget("wStrOvfAll_ok")
proc wStrOvfSafe(n: int) =
  if n < 2 or n > 3: return
  gstr = "x"
  gstr[0] = char(255 - n)
  gps = addr gstr
  inc(gps[][0], 2)
  symexTarget("wStrOvfSafe_ok")
proc wStrOvfEdge(n: int) =
  ## '\255' itself is a character: a step to it is not a defect
  if n != 0: return
  gstr = "x"
  gstr[0] = '\254'
  gps = addr gstr
  inc(gps[][0])
  if gstr[0] == '\255': symexTarget("wStrOvfEdge_top")
proc wStrUnder(n: int) =
  ## below '\0': n in 0 .. 1 is a defect, 2 .. 3 steps
  if n < 0 or n > 3: return
  gstr = "x"
  gstr[0] = char(n)
  gps = addr gstr
  dec(gps[][0], 2)
  symexTarget("wStrUnder_ok")
proc wStrUnderAll(n: int) =
  if n < 0 or n > 1: return
  gstr = "x"
  gstr[0] = char(n)
  gps = addr gstr
  dec(gps[][0], 2)
  symexTarget("wStrUnderAll_ok")
proc wStrUnderSafe(n: int) =
  if n < 2 or n > 3: return
  gstr = "x"
  gstr[0] = char(n)
  gps = addr gstr
  dec(gps[][0], 2)
  symexTarget("wStrUnderSafe_ok")
proc wStrSwapAlias(n: int) =
  ## n == 0: both operands are the one character
  if n < 0 or n > 1: return
  gstr = "ab"
  gstr[0] = gstr[0]  # unshare the literal: a cpp literal is read-only
  gps = addr gstr
  swap(gps[][0], gps[][n])
  if gstr[0] == 'b': symexTarget("wStrSwapAlias_swapped")
  if gstr[0] == 'a': symexTarget("wStrSwapAlias_same")
proc wStrSwapAliasSame(n: int) =
  if n != 0: return
  gstr = "ab"
  gstr[0] = gstr[0]  # unshare the literal: a cpp literal is read-only
  gps = addr gstr
  swap(gps[][0], gps[][n])
  if gstr == "ab": symexTarget("wStrSwapAliasSame_same")
  if gstr == "ba": symexTarget("wStrSwapAliasSame_swapped")
proc wStrSwapTwo(n: int) =
  ## two characters, both read before either store
  if n < 0 or n > 200: return
  gstr = "xz"
  gstr[0] = char(n)
  gps = addr gstr
  swap(gps[][0], gps[][1])
  if gstr[0] == 'z' and gstr[1] == char(n): symexTarget("wStrSwapTwo_new")
  if gstr[0] == char(n) and n != ord('z'): symexTarget("wStrSwapTwo_old")
proc wStrSwapOob(n: int) =
  ## the index is checked: a defect, not a no-op
  if n < 0 or n > 2: return
  gstr = "ab"
  gstr[0] = gstr[0]  # unshare the literal: a cpp literal is read-only
  gps = addr gstr
  swap(gps[][0], gps[][n])
  symexTarget("wStrSwapOob_ok")
proc wStrSwapIdx(n: int) =
  if n < 0 or n > 1: return
  gstr = "ab"
  gstr[0] = gstr[0]  # unshare the literal: a cpp literal is read-only
  gps = addr gstr
  swap(gps[][0], gps[][n])
  symexTarget("wStrSwapIdx_ok")
proc wStrIncOob(n: int) =
  if n < 0 or n > 1: return
  gstr = "a"
  gstr[0] = gstr[0]  # unshare the literal: a cpp literal is read-only
  gps = addr gstr
  inc(gps[][n])
  symexTarget("wStrIncOob_ok")
proc wStrIncIdx(n: int) =
  if n != 0: return
  gstr = "a"
  gstr[0] = gstr[0]  # unshare the literal: a cpp literal is read-only
  gps = addr gstr
  inc(gps[][n])
  symexTarget("wStrIncIdx_ok")
# INT-112: the same step on a LITERAL-BACKED string. The literal's bytes are
# shared static storage, and `inc(s[i])` through an address does not unshare
# them (an `[]=` does), so natively the step writes read-only memory and the
# program dies with SIGSEGV. The walker models the character as plain writable
# storage and answers that the label after the step is reachable.
proc wStrIncLit(n: int) =
  if n != 0: return
  gstr = "a"
  gps = addr gstr
  inc(gps[][n])
  symexTarget("wStrIncLit_ok")
proc lStrInc(n: int) =
  ## the local shape: no pointer, the same native crash; the walker declines
  if n != 0: return
  var s = "ab"
  inc(s[n])
  symexTarget("lStrInc_ok")
proc lStrDec(n: int) =
  if n != 0: return
  var s = "ab"
  dec(s[n])
  symexTarget("lStrDec_ok")
crashForms:
  case crashForm()
  of "strlit_inc": wStrIncLit(0)
  of "local_inc": lStrInc(0)
  of "local_dec": lStrDec(0)
  else: discard
suite "PRC-05u: a character through a pointer to a string":
  let k = cellKey(faGeneric, "prc05u_strderefstep")
  test "walker 874 or later":
    check parseInt(symexWalkerVersion) >= 874
  test "inc: the stepped byte replaces the old one":
    check pinExact(wStrInc, k, tLabel("wStrInc_ok")).status == sxSat
    check pinExact(wStrIncVal, k, tLabel("wStrIncVal_new")).status == sxSat
    check pinExact(wStrIncVal, k, tLabel("wStrIncVal_old")).status == sxUnsat
  test "dec: the stepped byte replaces the old one":
    check pinExact(wStrDecVal, k, tLabel("wStrDecVal_new")).status == sxSat
    check pinExact(wStrDecVal, k, tLabel("wStrDecVal_old")).status == sxUnsat
  test "inc with a count touches its own character only":
    check pinExact(wStrIncN, k, tLabel("wStrIncN_new")).status == sxSat
    check pinExact(wStrIncN, k, tLabel("wStrIncN_old")).status == sxUnsat
  test "a variable index":
    check pinExact(wStrIncVar, k, tLabel("wStrIncVar_new")).status == sxSat
    check pinExact(wStrIncVar, k, tLabel("wStrIncVar_old")).status == sxUnsat
  test "inc past '\\255' is the defect, decided; a step short of it is not":
    check pinExact(wStrOvf, k, tLabel("wStrOvf_ok")).status == sxSat
    check pinExact(wStrOvf, k, tRaisedExn("OverflowDefect")).status == sxRaised
    check pinExact(wStrOvfAll, k, tLabel("wStrOvfAll_ok")).status == sxRaised
    check pinExact(wStrOvfSafe, k, tLabel("wStrOvfSafe_ok")).status == sxSat
    check pinExact(wStrOvfSafe, k,
                   tRaisedExn("OverflowDefect")).status == sxUnsat
    check pinExact(wStrOvfEdge, k, tLabel("wStrOvfEdge_top")).status == sxSat
    check pinExact(wStrOvfEdge, k,
                   tRaisedExn("OverflowDefect")).status == sxUnsat
  test "dec below '\\0' is the defect as well":
    check pinExact(wStrUnder, k, tLabel("wStrUnder_ok")).status == sxSat
    check pinExact(wStrUnder, k,
                   tRaisedExn("OverflowDefect")).status == sxRaised
    check pinExact(wStrUnderAll, k, tLabel("wStrUnderAll_ok")).status == sxRaised
    check pinExact(wStrUnderSafe, k, tLabel("wStrUnderSafe_ok")).status == sxSat
    check pinExact(wStrUnderSafe, k,
                   tRaisedExn("OverflowDefect")).status == sxUnsat
  test "swap with aliasing indices: a character swapped with itself":
    check pinExact(wStrSwapAlias, k,
                   tLabel("wStrSwapAlias_swapped")).status == sxSat
    check pinExact(wStrSwapAlias, k,
                   tLabel("wStrSwapAlias_same")).status == sxSat
    check pinExact(wStrSwapAliasSame, k,
                   tLabel("wStrSwapAliasSame_same")).status == sxSat
    check pinExact(wStrSwapAliasSame, k,
                   tLabel("wStrSwapAliasSame_swapped")).status == sxUnsat
  test "swap of two characters reads both before either store":
    check pinExact(wStrSwapTwo, k, tLabel("wStrSwapTwo_new")).status == sxSat
    check pinExact(wStrSwapTwo, k, tLabel("wStrSwapTwo_old")).status == sxUnsat
  test "the index is checked":
    check pinExact(wStrSwapOob, k, tLabel("wStrSwapOob_ok")).status == sxSat
    check pinExact(wStrSwapOob, k, tRaisedExn("IndexDefect")).status == sxRaised
    check pinExact(wStrSwapIdx, k, tLabel("wStrSwapIdx_ok")).status == sxSat
    check pinExact(wStrSwapIdx, k, tRaisedExn("IndexDefect")).status == sxUnsat
    check pinExact(wStrIncOob, k, tLabel("wStrIncOob_ok")).status == sxSat
    check pinExact(wStrIncOob, k, tRaisedExn("IndexDefect")).status == sxRaised
    check pinExact(wStrIncIdx, k, tLabel("wStrIncIdx_ok")).status == sxSat
    check pinExact(wStrIncIdx, k, tRaisedExn("IndexDefect")).status == sxUnsat

suite "INT-112: a literal-backed string stepped in place (soundness gap)":
  test "native: SIGSEGV; the walker: reachable (the unsound answer, recorded)":
    # Deliberately NOT pinExact: its native replay is the crash. When INT-112
    # lands, the verdict changes (a decline, or a crash verdict) and this
    # pin is repinned with it.
    let r = symexFind(wStrIncLit, tLabel("wStrIncLit_ok"), pinSettingsConst)
    check r.status == sxSat
    when not defined(windows):
      let c = runCrashForm("strlit_inc")
      check not c.timedOut
      check c.rc == 128 + 11
  test "the local shape (`var s = \"ab\"; inc(s[0])`) is not decided, and dec":
    # At b70c8700 (no PRC-05u) and here alike: the walker answers sxUnknown
    # (the local string element is no `readWriteTarget`), so the gap is NOT on
    # the local shape; natively it crashes, so a lift of this shape must
    # settle INT-112 first.
    check symexFind(lStrInc, tLabel("lStrInc_ok"),
                    pinSettingsConst).status == sxUnknown
    check symexFind(lStrDec, tLabel("lStrDec_ok"),
                    pinSettingsConst).status == sxUnknown
    when not defined(windows):
      for f in ["local_inc", "local_dec"]:
        let c = runCrashForm(f)
        check not c.timedOut
        check c.rc == 128 + 11
