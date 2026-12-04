## RFC-0016 HRV-07i items 5 and 6: routine identity in a build with stack
## traces off (this file's `.nim.cfg`: `--stackTrace:off`), where no routine's
## prologue names it (`check_options.routineFrameKey` is "" for every one).
##
## Native first (Nim 2.2.10, gcc 16.1 and g++, `-d:release --stackTrace:off`,
## `-d:danger`, `-d:release`, `--stackTrace:off`, with `-flto`, and with
## `-fipa-icf -O3`): every pair below compares unequal, also two routines of
## one body (`fa`, `fb`), two of equivalent bodies (`fa`, `fc`), two with
## `{.exportc.}` names and two one-line lambdas of one body. gcc's own IPA ICF
## keeps an address-taken routine's address apart (it emits a thunk), and GNU
## ld folds nothing. MSVC differs: `/O2` implies `/Gy` and link.exe's
## `/OPT:ICF` folds COMDAT functions whose bytes and relocations are identical
## whatever their names, their `exportc` names or whether their address is
## taken (the linker documents that `/OPT:ICF` may give different functions one
## address); gold's and lld's `--icf=all` likewise. So nothing a declaration
## shows (a name, an `exportc` name, a signature, the text of the body) proves
## two routines apart: `x * 2` and `x + x` are one `lea` under `-d:danger`.
##
## The evidence the walker takes instead is the build's own: the program under
## test is linked into the binary the walk runs in, so the address each
## module-level routine has there is the address `==` compares natively. A
## module-level, non-generic `nimcall` routine of the main module with a body
## carries it in its frame key (`check_options.nativeRoutineKey`, the code
## offset from a fixed routine of the runtime, stable from run to run of one
## binary); two such routines at different addresses are exact unequal, two
## the linker folded decline by name (`identity/routine`). A lambda or a
## nested routine has no name the emitted code can take the address of, so a
## pair holding one still declines under this build.
##
## Item 6: `routineFrameKey` has no `compilerCheckOptions` branch. It reads
## its position from the text scan alone (`scannedPosition(impl)`, the
## one-argument overload, on every toolchain); `compilerCheckOptions` branches
## only `routineChecks`. The pin below holds the toolchain this repo builds
## with to `defined(nimHasGetCheckOptions) == false` (patch 0010 is not in the
## pinned image), and that the frame key does not depend on it.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/check_options
import nelli/smt/definedness
import ./s8cu_helpers

type
  Fn = proc (x: int): int {.nimcall.}

proc f0(x: int): int = x + 1
proc f1(x: int): int = x * 2 + 1
proc fa(x: int): int = x * 2
proc fb(x: int): int = x * 2
proc fc(x: int): int = x + x

# 1. a seq of routines (`procSeqEqIR`)
proc n1(i: int) =
  ## two routines of different behaviour: never one address
  var fs = @[f0, f1]
  if i >= 0 and i < 2 and fs[i] != f0: symexTarget("hit")
proc n1d(i: int) =
  var fs = @[f0, f1]
  if i >= 0 and i < 2 and fs[i] == f0 and i == 1: symexTarget("hit")
proc n2(i: int) =
  ## two routines of one body: apart on gcc, folded by /OPT:ICF
  var fs = @[fa, fb]
  if i >= 0 and i < 2 and fs[i] != fa: symexTarget("hit")
proc n2d(i: int) =
  var fs = @[fa, fb]
  if i >= 0 and i < 2 and fs[i] == fa and i == 1: symexTarget("hit")
proc n3(i: int) =
  ## an element compared with a routine the seq never holds
  var fs = @[fa, f0]
  if i >= 0 and i < 2 and fs[i] != fc: symexTarget("hit")
proc n3d(i: int) =
  var fs = @[fa, f0]
  if i >= 0 and i < 2 and fs[i] == fc: symexTarget("hit")

# 2. a plain proc value (`closureEq`)
proc q1(i: int) =
  var p: Fn = fa
  var q: Fn = fc
  if i > 0: q = fb
  if p != q and i > 0: symexTarget("hit")
proc q1d(i: int) =
  var p: Fn = fa
  var q: Fn = fc
  if i > 0: q = fb
  if p == q: symexTarget("hit")
proc q2(i: int) =
  ## a lambda: no address the emitted code can name
  var p: Fn = proc (x: int): int = x * 3
  var q: Fn = fa
  if i > 0 and p == q: symexTarget("hit")
proc q3(i: int) =
  ## a routine with itself: exact under any build
  var p: Fn = fa
  var q: Fn = fa
  if i > 0 and p == q: symexTarget("hit")
proc q3d(i: int) =
  var p: Fn = fa
  var q: Fn = fa
  if i > 0 and p != q: symexTarget("hit")

template sat(f: untyped) =
  block:
    let r = pinFind(f, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat
template unsat(f: untyped) =
  block:
    let r = pinFind(f, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxUnsat

const idKey = cellKey(axDefinedness, "identity/routine")

template apartOrDecline(a, b: Fn; fs, fd: untyped) =
  ## The model follows the binary: two routines at different addresses are
  ## exact unequal, two the linker folded decline by name.
  if cast[pointer](a) != cast[pointer](b):
    sat(fs); unsat(fd)
  else:
    pinDecline(fs, idKey, feUnsupportedOp, needle = "defined:identity/routine")

suite "HRV-07i (5): routine identity with stack traces off":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 733
  test "this build has stack traces off":
    check not compileOption("stackTrace")
  test "native: the measured pairs":
    let fs: seq[Fn] = @[f0, f1, fa, fb, fc]
    check fs[0] != fs[1]
    # fa, fb and fc may share an address where the linker folds identical
    # code (MSVC /OPT:ICF); the tests below follow the placement either way.
  test "two routines of different behaviour: exact (was identity/routine)":
    sat(n1); unsat(n1d)
  test "two routines of one body: as the linker placed them":
    apartOrDecline(fa, fb, n2, n2d)
  test "a routine the seq never holds: as the linker placed it":
    if cast[pointer](fc) != cast[pointer](fa) and
       cast[pointer](fc) != cast[pointer](f0):
      sat(n3); unsat(n3d)
    else:
      pinDecline(n3, idKey, feUnsupportedOp, needle = "defined:identity/routine")
  test "a plain proc value ==: as the linker placed them":
    if cast[pointer](fa) != cast[pointer](fb) and
       cast[pointer](fa) != cast[pointer](fc):
      sat(q1); unsat(q1d)
    else:
      pinDecline(q1d, idKey, feUnsupportedOp, needle = "defined:identity/routine")
  test "a lambda compared with a routine still declines by name":
    pinDecline(q2, idKey, feUnsupportedOp, needle = "defined:identity/routine")
  test "a routine compared with itself: exact":
    sat(q3); unsat(q3d)

suite "HRV-07i (5): the rule on keys (folded routines, which gcc never makes)":
  test "native offsets decide; equal offsets do not answer":
    let off = "\x1fcode@16"
    check routineIdentityExact(off, "\x1fcode@48")
    check not routineIdentityExact(off, off)            # folded: one address
    check not routineIdentityExact("", off)             # no evidence on one side
    check not routineIdentityExact(":anonymous@f.nim", off)  # kinds differ
    check routineIdentityExact("fa@f.nim" & off, "fb@f.nim")  # stack keys
    check routineIdentityExact("fa@f.nim" & off, "fb@f.nim\x1fcode@48")

suite "HRV-07i (6): the frame key and the compiler's recorded options":
  test "the pinned toolchain records no per-symbol options":
    # patch 0010 (`macros.getCheckOptions`) is not in the pinned image, so
    # `compilerCheckOptions` is false in every build this repo produces.
    check not defined(nimHasGetCheckOptions)
    check not compilerCheckOptions
