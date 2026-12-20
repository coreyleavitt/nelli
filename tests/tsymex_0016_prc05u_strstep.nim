## RFC-0016 PRC-05u (walker 874, placeholder) -- `inc`, `dec` and `swap` on a
## character of a string reached through a pointer (`inc(p[][k])`, `p: ptr
## string`): the character's read and store through the plain assignment's arm
## (`readWriteTarget` takes a string pointee, `iekStrSetAt`), exact where each
## declined. `char` ordinal bounds keep a step past '\255' or below '\0' an
## `OverflowDefect`; the index is checked. Split out of `k6a_maywrite` (its
## PRC-05t home) because the swap pins' solver and replay cost doubled that
## suite's time on the cpp backend under load.
##
## RFC-0016 INT-112 (walker 878, placeholder): a step on a LITERAL-BACKED
## string crashes natively (the write goes through the character's address and
## makes no copy), so the walker steps only a string it knows owns its memory
## and declines the rest by name; the shapes are pinned at the end.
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
# program dies with SIGSEGV. The walker holds whose memory a string is
# (`StrBuf`, `iekStrOwned`) and steps only a string it knows owns its memory;
# the rest declines by name, as a `var char` actual does (SND-STRLIT).
proc wStrIncLit(n: int) =
  if n != 0: return
  gstr = "a"
  gps = addr gstr
  inc(gps[][n])
  symexTarget("wStrIncLit_ok")
proc wStrDecLit(n: int) =
  if n != 0: return
  gstr = "b"
  gps = addr gstr
  dec(gps[][n])
  symexTarget("wStrDecLit_ok")
proc lStrInc(n: int) =
  if n != 0: return
  var s = "ab"
  inc(s[n])
  symexTarget("lStrInc_ok")
proc lStrDec(n: int) =
  if n != 0: return
  var s = "ab"
  dec(s[n])
  symexTarget("lStrDec_ok")
# the local shape on a string that owns its memory: exact
proc lStrIncOwn(n: int) =
  if n != 0: return
  var s = "ab"
  s[0] = s[0]
  inc(s[n])
  if s == "bb": symexTarget("lStrIncOwn_new")
  if s == "ab": symexTarget("lStrIncOwn_old")
proc lStrDecOwn(n: int) =
  if n != 0: return
  var s = "bb"
  s[1] = s[1]
  dec(s[n])
  if s == "ab": symexTarget("lStrDecOwn_new")
  if s == "bb": symexTarget("lStrDecOwn_old")
proc lStrIncVar(n: int) =
  ## a variable index
  if n < 0 or n > 1: return
  var s = "ab"
  s[0] = s[0]
  inc(s[n])
  if s[n] == char(ord("ab"[n]) + 1): symexTarget("lStrIncVar_new")
  if s[n] == "ab"[n]: symexTarget("lStrIncVar_old")
proc lStrIncStore(n: int) =
  ## after a `[]=` store anywhere in the string: owned
  if n != 0: return
  var s = "ab"
  s[1] = 'z'
  inc(s[n])
  if s == "bz": symexTarget("lStrIncStore_new")
  if s == "az": symexTarget("lStrIncStore_old")
proc lStrIncAdd(n: int) =
  ## after an `add`: owned
  if n != 0: return
  var s = "ab"
  s.add 'c'
  inc(s[n])
  if s == "bbc": symexTarget("lStrIncAdd_new")
  if s == "abc": symexTarget("lStrIncAdd_old")
proc lStrIncSetLen(n: int) =
  if n != 0: return
  var s = "ab"
  s.setLen(2)
  inc(s[n])
  if s == "bb": symexTarget("lStrIncSetLen_new")
  if s == "ab": symexTarget("lStrIncSetLen_old")
proc lStrIncFresh(n: int) =
  ## a string built by `&` owns its memory
  if n != 0: return
  let a = "a"
  var s = a & "b"
  inc(s[n])
  if s == "bb": symexTarget("lStrIncFresh_new")
  if s == "ab": symexTarget("lStrIncFresh_old")
proc lStrIncAgain(n: int) =
  ## a literal assigned over an owned string is a literal's again
  if n != 0: return
  var s = "ab"
  s[0] = 'a'
  s = "cd"
  inc(s[n])
  symexTarget("lStrIncAgain_ok")
proc lStrIncBranch(n: int) =
  ## the bit depends on the path: `n == 1` stores first
  if n < 0 or n > 1: return
  var s = "ab"
  if n == 1: s[0] = 'a'
  inc(s[0])
  if n == 1: symexTarget("lStrIncBranch_owned")
proc lStrIncBranchLit(n: int) =
  ## the same program, a label only the literal side reaches
  if n < 0 or n > 1: return
  var s = "ab"
  if n == 1: s[0] = 'a'
  inc(s[0])
  if n == 0: symexTarget("lStrIncBranchLit_lit")
proc lStrIncBranchOwnedOnly(n: int) =
  ## a label the owned side cannot reach (refuted there; the literal side
  ## is the decline)
  if n < 0 or n > 1: return
  var s = "ab"
  if n == 1: s[0] = 'a'
  inc(s[0])
  if s[0] == 'z': symexTarget("lStrIncBranchOwnedOnly_never")
const kcLit = "ab"
proc lStrIncCopy(n: int) =
  ## a by-value copy of a literal's string shares its bytes (probed: crashes)
  if n != 0: return
  var s = "ab"
  var t = s
  inc(t[n])
  symexTarget("lStrIncCopy_ok")
proc lStrIncCopyStored(n: int) =
  ## a copy stored to is its own memory, and the original stays a literal's
  if n != 0: return
  var s = "ab"
  var t = s
  t[0] = 'x'
  inc(t[n])
  if t == "yb": symexTarget("lStrIncCopyStored_new")
proc lStrIncCopyOrig(n: int) =
  if n != 0: return
  var s = "ab"
  var t = s
  t[0] = 'x'
  inc(s[n])
  symexTarget("lStrIncCopyOrig_ok")
proc lStrIncConst(n: int) =
  ## a `const` string is a literal
  if n != 0: return
  var s = kcLit
  inc(s[n])
  symexTarget("lStrIncConst_ok")
proc lStrIncFolded(n: int) =
  ## `"ab" & "cd"` is folded by the compiler into one literal (probed)
  if n != 0: return
  var s = "ab" & "cd"
  inc(s[n])
  symexTarget("lStrIncFolded_ok")
proc lStrIncFoldedEmpty(n: int) =
  if n != 0: return
  var s = "ab" & ""
  inc(s[n])
  symexTarget("lStrIncFoldedEmpty_ok")
proc lStrIncRet(n: int): string =
  ## a callee's literal result stays a literal in the caller (probed)
  result = "ab"
proc lStrIncFromCall(n: int) =
  if n != 0: return
  var s = lStrIncRet(n)
  inc(s[n])
  symexTarget("lStrIncFromCall_ok")
proc lStrSwap(n: int) =
  ## `swap` stores through `[]=` and copies: no crash on a literal's string
  if n != 0: return
  var s = "ab"
  swap(s[0], s[1])
  if s == "ba": symexTarget("lStrSwap_new")
  if s == "ab": symexTarget("lStrSwap_old")
proc stepFormal(s: var string) = inc(s[0])
proc fStrLit(n: int) =
  ## a `var` formal stepped, the caller's string a literal's
  if n != 0: return
  var s = "ab"
  stepFormal(s)
  symexTarget("fStrLit_ok")
proc fStrOwn(n: int) =
  if n != 0: return
  var s = "ab"
  s[1] = 'z'
  stepFormal(s)
  if s == "bz": symexTarget("fStrOwn_new")
  if s == "az": symexTarget("fStrOwn_old")
# INT-118: the pointee written by a callee, a path the walk does not record
proc ptrWrite(p: ptr string) =
  p[] = "xy"
  p[][1] = 'z'
proc ptrCalleeInc(n: int) =
  if n != 0: return
  var s = "ab"
  s[1] = 'z'
  let p = addr s
  ptrWrite(p)
  inc(p[][n])
  symexTarget("ptrCalleeInc_ok")
proc ptrWrite2(p: ptr string) =
  p[][1] = 'q'
proc ptrCalleeInc2(n: int) =
  if n != 0: return
  var s = "ab"
  s[1] = 'z'
  let p = addr s
  ptrWrite2(p)
  inc(p[][n])
  symexTarget("ptrCalleeInc2_ok")
crashForms:
  case crashForm()
  of "strlit_inc": wStrIncLit(0)
  of "strlit_dec": wStrDecLit(0)
  of "local_inc": lStrInc(0)
  of "local_dec": lStrDec(0)
  of "formal_inc": fStrLit(0)
  of "again_inc": lStrIncAgain(0)
  of "copy_inc": lStrIncCopy(0)
  of "copy_orig": lStrIncCopyOrig(0)
  of "const_inc": lStrIncConst(0)
  of "folded_inc": lStrIncFolded(0)
  of "folded_empty_inc": lStrIncFoldedEmpty(0)
  of "call_inc": lStrIncFromCall(0)
  else: discard
suite "PRC-05u: a character through a pointer to a string":
  let k = cellKey(faGeneric, "prc05u_strderefstep")
  test "walker 874 or later":
    check parseInt(symexWalkerVersion) >= 772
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

suite "INT-112: a literal-backed string stepped in place":
  let k = cellKey(faGeneric, "int112_strlitstep")
  test "walker 878 or later":
    check parseInt(symexWalkerVersion) >= 773
  test "a literal's string stepped in place is the native SIGSEGV: the crash":
    # Natively each of these dies with SIGSEGV (the replay of the forms
    # below); the walker takes it as the crash (INT-116: `sxRaised(NilAccessDefect)`,
    # judged against the crash-isolated native child by `pinExact`).
    check pinExact(wStrIncLit, k, tLabel("wStrIncLit_ok")).status == sxRaised
    check pinExact(wStrDecLit, k, tLabel("wStrDecLit_ok")).status == sxRaised
    check pinExact(lStrInc, k, tLabel("lStrInc_ok")).status == sxRaised
    check pinExact(lStrDec, k, tLabel("lStrDec_ok")).status == sxRaised
    check pinExact(lStrIncAgain, k, tLabel("lStrIncAgain_ok")).status == sxRaised
    check pinExact(fStrLit, k, tLabel("fStrLit_ok")).status == sxRaised
    # literal-ness travels with the value: a copy, a `const`, a folded `&`,
    # a callee's literal result (each probed natively: SIGSEGV)
    check pinExact(lStrIncCopy, k, tLabel("lStrIncCopy_ok")).status == sxRaised
    check pinExact(lStrIncCopyOrig, k, tLabel("lStrIncCopyOrig_ok")).status == sxRaised
    check pinExact(lStrIncConst, k, tLabel("lStrIncConst_ok")).status == sxRaised
    check pinExact(lStrIncFolded, k, tLabel("lStrIncFolded_ok")).status == sxRaised
    check pinExact(lStrIncFoldedEmpty, k, tLabel("lStrIncFoldedEmpty_ok")).status == sxRaised
    # a callee's result is of unknown provenance to the walk: still declined
    pinDecline(lStrIncFromCall, k, feUnsupportedOp,
               tLabel("lStrIncFromCall_ok"))
    for f in ["strlit_inc", "strlit_dec", "local_inc", "local_dec",
              "formal_inc", "again_inc", "copy_inc", "copy_orig",
              "const_inc", "folded_inc", "folded_empty_inc", "call_inc"]:
      # A literal-backed write faults natively: SIGSEGV on POSIX, the access
      # violation (raw, or Nim's SIGSEGV report) on Windows (`nativeCrashIs`).
      let c = runCrashForm(f)
      checkpoint f & ": rc=" & $c.rc & "\n" & c.output
      check not c.timedOut
      check nativeCrashIs(c.rc, c.output, ceSegv)
  test "a local string that owns its memory is stepped exactly":
    check pinExact(lStrIncOwn, k, tLabel("lStrIncOwn_new")).status == sxSat
    check pinExact(lStrIncOwn, k, tLabel("lStrIncOwn_old")).status == sxUnsat
    check pinExact(lStrDecOwn, k, tLabel("lStrDecOwn_new")).status == sxSat
    check pinExact(lStrDecOwn, k, tLabel("lStrDecOwn_old")).status == sxUnsat
    check pinExact(lStrIncVar, k, tLabel("lStrIncVar_new")).status == sxSat
    check pinExact(lStrIncVar, k, tLabel("lStrIncVar_old")).status == sxUnsat
  test "the bit is cleared by a store, an add, a setLen, a fresh string":
    check pinExact(lStrIncStore, k, tLabel("lStrIncStore_new")).status == sxSat
    check pinExact(lStrIncStore, k, tLabel("lStrIncStore_old")).status == sxUnsat
    check pinExact(lStrIncAdd, k, tLabel("lStrIncAdd_new")).status == sxSat
    check pinExact(lStrIncAdd, k, tLabel("lStrIncAdd_old")).status == sxUnsat
    check pinExact(lStrIncSetLen, k, tLabel("lStrIncSetLen_new")).status == sxSat
    check pinExact(lStrIncSetLen, k, tLabel("lStrIncSetLen_old")).status == sxUnsat
    check pinExact(lStrIncFresh, k, tLabel("lStrIncFresh_new")).status == sxSat
    check pinExact(lStrIncFresh, k, tLabel("lStrIncFresh_old")).status == sxUnsat
  test "a path-dependent bit: the owned side runs, the literal side crashes":
    check pinExact(lStrIncBranch, k, tLabel("lStrIncBranch_owned")).status == sxSat
    # the label only the literal side reaches is not reached: the literal
    # side dies first (INT-116), judged against the native child
    check pinExact(lStrIncBranchLit, k,
                   tLabel("lStrIncBranchLit_lit")).status == sxRaised
    # refuted on the owned side, the crash on the literal side: not unsat
    check pinExact(lStrIncBranchOwnedOnly, k,
                   tLabel("lStrIncBranchOwnedOnly_never")).status == sxRaised
  test "a copy that is stored to owns its memory":
    check pinExact(lStrIncCopyStored, k,
                   tLabel("lStrIncCopyStored_new")).status == sxSat
  test "swap stores through `[]=`: exact on a literal's string":
    check pinExact(lStrSwap, k, tLabel("lStrSwap_new")).status == sxSat
    check pinExact(lStrSwap, k, tLabel("lStrSwap_old")).status == sxUnsat
  test "a `var` formal stepped: the caller's ownership goes with it":
    check pinExact(fStrOwn, k, tLabel("fStrOwn_new")).status == sxSat
    check pinExact(fStrOwn, k, tLabel("fStrOwn_old")).status == sxUnsat

suite "INT-117, INT-118: shapes once declined, now exact":
  let k = cellKey(faGeneric, "int117_118_strstep_decline")
  # INT-117 (a string character in a field or seq element) now steps exactly:
  # see tsymex_0016_i117_fieldstrstep.
  test "INT-118: a pointee a callee wrote is stepped exactly":
    # The callee's write through the pointer (a whole-pointee store, or a
    # character store) records the ownership of the string in the heaps it
    # returns, so `inc(p[][i])` reads it (INT-118; tsymex_0016_int118_heapown).
    check pinExact(ptrCalleeInc, k, tLabel("ptrCalleeInc_ok")).status == sxSat
    check pinExact(ptrCalleeInc2, k, tLabel("ptrCalleeInc2_ok")).status == sxSat

# RFC-0016 PRC-05u': a character store into a string a byte store built.
# `s[0] = s[n]` makes `s` the one-character string of a byte followed by
# "b", whose length `Z3_simplify` does not fold, so the store `s[n] = 'a'`
# after it took `seq.mapi` where the store into "ab" itself unrolls. Its
# length is now read off its structure (`knownStrLen`) and the second store
# unrolls as the first. The pointer swap above (`wStrSwapAlias`) is the shape
# that went undecided through `seq.mapi` (`beSolverUndef`); this local twin
# was decided either way and pins that the unrolled form keeps it so.
proc lStrStoreByteBuilt(n: int) =
  if n < 0 or n > 1: return
  var s = "ab"
  s[0] = s[n]
  s[n] = 'a'
  if s[0] == 'b': symexTarget("lStrStoreByteBuilt_b")
  if s[0] == 'a': symexTarget("lStrStoreByteBuilt_a")
  if s == "aa": symexTarget("lStrStoreByteBuilt_aa")

suite "PRC-05u': a character store into a string a byte store built":
  let k = cellKey(faGeneric, "prc05u_bytebuilt")
  test "walker 993 or later":
    check parseInt(symexWalkerVersion) >= 993
  test "the second store unrolls: each verdict decided":
    check pinExact(lStrStoreByteBuilt, k,
                   tLabel("lStrStoreByteBuilt_b")).status == sxSat
    check pinExact(lStrStoreByteBuilt, k,
                   tLabel("lStrStoreByteBuilt_a")).status == sxSat
    check pinExact(lStrStoreByteBuilt, k,
                   tLabel("lStrStoreByteBuilt_aa")).status == sxUnsat
