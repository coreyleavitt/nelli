## RFC-0016 K2-0 -- the probe batch, part 1 (the fast probes; the hangs and the
## child-process probes are `tsymex_0016_k20_probes_child`). One smallest SUT per
## claim, run through `symexFind` and natively with K9a's verbs. A probe that
## reproduces a defect pins the CURRENT behaviour: the test passes while the
## defect stands and fails the day it is fixed, which is the cue to re-pin the
## row with `pinExact` or `pinDecline`. Rows: SND-13 (re-pinned: `pinExact`
## with the compiler's check options, `pinDecline` without), CRH-06, CRH-09,
## INT-11, INT-12, W-19b, W-19c, W-24.
import std/[unittest, os, strutils, sets, tables, macros, sequtils]
import system/ansi_c
import nelli
import nelli/symex
import nelli/smt/check_options   ## `compilerCheckOptions`: the resolver's own switch
import ./s8cu_helpers
import ./s8cu_fix_k20_nopop

if getEnv("NELLI_PIN_DIR").len == 0:
  putEnv("NELLI_PIN_DIR", getTempDir() / ("k20_pins_" & $getCurrentProcessId()))

proc faulted(r: SymexResult; needle: string): bool =
  ## The walker's verdict is `sxUnknown` and an internal walker fault naming
  ## `needle` was recorded: a crash-class stop, not a named decline.
  if r.status != sxUnknown: return false
  for e in r.errors:
    if e.kind == weInternalWalkerFault and needle in e.msg: return true

# --- CRH-06: zeroMem / copyMem on `addr x` ------------------------------------

proc zm(k: int) =
  var x = k
  zeroMem(addr x, sizeof(x))
  if x == 0: symexTarget("hit")
proc cm(k: int) =
  var x = k
  var y = 0
  copyMem(addr y, addr x, sizeof(int))
  if y == k: symexTarget("hit")

# --- INT-11 / W-19b: the cycle collector and a dynamic-subtype hook -----------

var gA5: int
type
  HT = object
    v: int
  TCell = ref object
    h: HT
    next: TCell
proc `=trace`(a: var HT; env: pointer) = gA5 = gA5 + 1
proc cycle(k: int) =
  var c = TCell(h: HT(v: k))
  c.next = c
proc trace1(k: int) =
  let a = gA5
  cycle(k)
  GC_fullCollect()
  if gA5 != a: symexTarget("hit")

var gD: int
type
  BObj = object of RootObj
  SObj = object of BObj
    v: int
proc `=destroy`(x: SObj) = gD += 1
proc dynSut(v: int) =
  gD = 0
  block:
    var r: ref BObj = (ref SObj)(v: v)
    r = nil
  GC_fullCollect()
  if gD > 0: symexTarget("hit")

# --- W-19b: threads, signals, an opaque proc with a `var T` parameter ----------

var gT: int
var thr: Thread[int]
proc thrBody(v: int) {.thread.} = gT = v
proc thrSut(v: int) =
  gT = 0
  createThread(thr, thrBody, 7)
  joinThread(thr)
  if gT == 7: symexTarget("hit")

# ISO C <signal.h> through the stdlib's `system/ansi_c` (POSIX `kill` has no
# Windows form), so the probe runs on every row: `c_raise` delivers SIGTERM to
# this process synchronously, through the handler `c_signal` registered.
# `ansi_c` declares SIGTERM on Windows without exporting it; 15 is its value
# in the Windows CRT's <signal.h>, as in glibc's.
const sigTerm = when declared(SIGTERM): SIGTERM else: cint(15)
var gS: int
proc sigH(sig: cint) {.noconv.} = gS = 9
proc sigSut(v: int) =
  gS = 0
  c_signal(sigTerm, sigH)
  discard c_raise(sigTerm)
  if gS == 9: symexTarget("hit")

proc cmemset(p: var int; c: cint; n: csize_t): pointer
  {.importc: "memset", header: "<string.h>", discardable.}
proc opqZero(v: int) =
  var x = v
  cmemset(x, 0, 8)
  if x == 0: symexTarget("hit")
proc opqNonzero(v: int) =
  var x = v
  cmemset(x, 0, 8)
  if x != 0: symexTarget("hit")

# --- W-19c: S1b block/break binding, S7 expression-position drains -------------

proc s1b(k: int) =
  block a:
    block b:
      if k > 3: break a
      if k > 1: break b
      symexTarget("one")
    symexTarget("two")
  symexTarget("three")
proc s1bTwo(k: int) =
  block a:
    block b:
      if k > 3: break a
      if k > 1: break b
      discard
    symexTarget("hit")
proc s1bb(k: int) =
  var r = 0
  block a:
    for i in 0 .. 2:
      block a2:
        if i == k: break a
        if k > 5: break a2
      r += 1
  if r == 2: symexTarget("hit")
proc inExpr(k: int) =
  if k > 1000 or k < -1000: return
  let y = (if k > 0:
      var t = k
      t += 1
      t
    else:
      var u = 0
      u - k)
  let z = (case k
    of 1:
      var t = 5
      t
    else: 7)
  if y == 6 and z == 7: symexTarget("hit")
proc inExprTry(k: int) =
  var g = 0
  proc bump(): int =
    g += 1
    g
  var y = 0
  try:
    if k > 0: raise newException(ValueError, "x")
    y = bump()
  except ValueError: y = -1
  if y == -1 and g == 0: symexTarget("hit")
# `drainF` is a routine of the module's level, not a one-line nested proc: on
# the scan a nested `proc f(a, b: int): int = a * 10 + b` has its body on its
# definition's line, and `+` there is a name the open scope (the module's
# `pushOffS()` macro statement below) cannot resolve, so `f` declined with
# `feCheckOption` and the cell `construct:drain/argOrder` lost its record.
proc drainF(a, b: int): int = a * 10 + b
proc drainOrder(k: int) =
  var g = 0
  let y = drainF((g += 1; g), g)
  if y == 11 and k == 3: symexTarget("hit")

# --- CRH-09 -------------------------------------------------------------------

proc helper(x: int): int = x
proc cast32(x: int) =
  if cast[int32](helper(x)) + 1 == 5: symexTarget("hit")
proc notInt(k: int) =
  if (not k) + 1 == 5: symexTarget("hit")
proc ptrLt(k: int) =
  var a, b: int
  let p = addr a
  let q = addr b
  if p < q or q < p: symexTarget("hit")
proc inSet(c: char) =
  if c in {'0'..'9'}: symexTarget("hit")
proc inSetCall(c: char) =
  if {'0'..'9'}.contains(c): symexTarget("hit")
type Col = enum cR, cG, cB
proc arrEnum(k: int) =
  var a: array[Col, int]
  a[cG] = k
  if a[cG] == 5 and a[cR] == 0: symexTarget("hit")

proc chk(x: int): bool =
  var i = 0
  while i < 3:
    inc i
    if i == 1: continue
  x > i
proc n35a(x: int) =
  var i = x
  while chk(i) and i < 10:
    inc i
  symexTarget("hit")
proc n35b(x: int) =
  var i = x
  while i < 10 and chk(i):
    inc i
  if i >= 10: symexTarget("hit")

proc filterSut(s: seq[int]) =
  let r = s.filterIt(it > 0)
  if r.len > 0: symexTarget("hit")

proc filterNever(s: seq[int]) =
  ## Every element `filterIt(it > 0)` keeps is positive.
  let r = s.filterIt(it > 0)
  if r.len > 0 and r[0] <= 0: symexTarget("hit")

proc small(k: int) =
  if k * 3 == 21: symexTarget("hit")

# --- SND-13: a push AND its pop both built by macros ---------------------------
# Last among the routines: without the compiler's check options a routine
# after a module-level expansion the scan does not read declines (RFC-0016
# W4), so the probes above must precede these two macro calls.

type K = enum kA, kB
type P = object
  case k: K
  of kA: x: int
  of kB: y: int
macro pushOffS(): untyped = parseStmt("{.push " & "fieldChecks: off.}")
macro popS(): untyped = parseStmt("{.pop.}")
pushOffS()
proc macPair(v: int) =
  var q = P(k: kA, x: v)
  q.y = v
  symexTarget("hit")
popS()

proc res(fn: auto; tgt = tLabel("hit")): auto = symexFind(fn, tgt, pinSettingsConst)

suite "RFC-0016 K2-0: crashes and faults (CRH-06, INT-11, W-19b)":
  test "CRH-06: zeroMem and copyMem on addr x decline by name":
    # RFC-0016 INT-83 (e8b48a20) holds a `pointer` as `ptr` of its own
    # placeholder pointee, so `addr x` passed as one no longer faults in
    # `ptrPointeeTy` (the FieldDefect K2-0 reproduced): the address cell of a
    # variable viewed through an untyped `pointer` is declined by name
    # (feUnsupportedOp, S8ax), and no walker fault is recorded.
    check "hit" in nativeRun(zm(5)).hits
    check "hit" in nativeRun(cm(5)).hits
    let b = symexFind(cm, tLabel("hit"), pinSettingsConst)
    checkpoint show(b.errors)
    check b.status == sxUnknown
    check not b.faulted("")
    check b.errors.anyIt(it.kind == feUnsupportedOp and "`addr x`" in it.msg)
    check b.errors.anyIt(it.kind == feUnsupportedOp and "`addr y`" in it.msg)
    pinDecline(zm, cellKey(axMagic, "zeroMem/copyMem(addr x)"), feUnsupportedOp,
               needle = "`addr x`")

  test "INT-11: the =trace hook only the cycle collector runs declines":
    check "hit" in nativeRun(trace1(3)).hits
    let r = symexFind(trace1, tLabel("hit"), pinSettingsConst)
    checkpoint show(r.errors)
    check not r.faulted("coerceIntLit")
    pinDecline(trace1, cellKey(axConstruct, "hook/=trace/cycleCollector"), feUnsupportedExprKind)

  test "W-19b: a dynamic-subtype =destroy hook is the same fault as INT-11":
    check "hit" in nativeRun(dynSut(1)).hits
    let r = symexFind(dynSut, tLabel("hit"), pinSettingsConst)
    checkpoint show(r.errors)
    check not r.faulted("coerceIntLit")
    pinDecline(dynSut, cellKey(axConstruct, "hook/=destroy/dynamicSubtype"), feUnsupportedExprKind)

  test "W-19b: createThread declines by name at the call, never a verdict":
    check "hit" in nativeRun(thrSut(1)).hits
    let r = symexFind(thrSut, tLabel("hit"), pinSettingsConst)
    checkpoint show(r.errors)
    # RFC-0016 K4c made `typedthreads.createThread` decline at the CALL by its
    # `never` row (`callDeclines`), before the stdlib body (pthread or Win32)
    # is registered. The probe's invariant is unchanged (no verdict, no
    # fault); its old expectation of the K2-0 `ptrPointeeTy` fault is stale.
    check r.status == sxUnknown
    check not r.trusted
    check r.errors.named(feUnsupportedOp)
    check not r.errors.named(weInternalWalkerFault)
    var named = false
    for e in r.errors:
      if e.kind == feUnsupportedOp and "routine `createThread` is not modelled" in e.msg:
        named = true
    check named
    pinDecline(thrSut, cellKey(axConstruct, "threads/createThread"),
               feUnsupportedOp, needle = "routine `createThread` is not modelled")

  test "W-19b: a signal handler writing a global declines (not a fault)":
    check "hit" in nativeRun(sigSut(1)).hits
    pinDecline(sigSut, cellKey(axConstruct, "signals/handler"), feOpaqueCallUnmodelled)

  test "W-19b: an opaque proc with a var T parameter havocs it (no stale environment)":
    check "hit" in nativeRun(opqZero(3)).hits
    check "hit" notin nativeRun(opqNonzero(3)).hits
    # The walker must not claim the stale value (x == v, nonzero) as a trusted
    # hit of opqNonzero, nor refute opqZero.
    let nz = symexFind(opqNonzero, tLabel("hit"), pinSettingsConst)
    checkpoint $nz.status & show(nz.errors)
    check not (nz.status == sxSat and nz.errors.len == 0)
    check nz.errors.named(feGlobalHavoc)
    let z = symexFind(opqZero, tLabel("hit"), pinSettingsConst)
    checkpoint $z.status & show(z.errors)
    check z.status != sxUnsat

suite "RFC-0016 K2-0: soundness (SND-13)":
  test "a macro-built push whose pop is macro-built too":
    # Natively the fieldChecks are off, so the discriminant write is silent.
    check native(macPair(4)) == "hit"
    let r = symexFind(macPair, tLabel("hit"), pinSettingsConst)
    checkpoint $r.status & " " &
      (if r.status == sxRaised: r.raisedTypeId else: "") & " " & show(r.errors)
    when compilerCheckOptions:
      # RFC-0016 W4: the compiler recorded `fieldChecks: off` on the symbol
      # (`macros.getCheckOptions`, toolchain patch 0010); the routine is
      # walked with the check off, as native runs it.
      check r.status == sxSat
      check r.trusted
      discard pinExact(macPair, cellKey(axPragma, "push/macroBuiltPair"))
    else:
      # RFC-0016 W4 (SND-13 fixed on the fallback): neither the push nor the
      # pop is in the source the scan reads, so the routine, which follows a
      # module-level macro call with no written `{.pop.}` between, declines
      # rather than being read as checked (the false `FieldDefect` it once
      # reported).
      check r.status == sxUnknown
      pinDecline(macPair, cellKey(axPragma, "push/macroBuiltPair"),
                 feCheckOption, needle = "follows")

  test "a push that is never popped declines (the scan reads it to the end)":
    # RFC-0016 int6: read to the end, the position is `fieldChecks: off` on
    # every reading, so it is modelled; int6-f: the wrong-branch write is
    # the off build's (the union's bytes, the member made active), exact.
    check native(npField(4)) == "hit"
    let r = pinExact(npField, cellKey(axPragma, "push/neverPopped"))
    checkpoint show(r.errors)
    check r.status == sxSat
    check r.trusted

suite "RFC-0016 K2-0: closure probes (W-19c)":
  test "S1b: nested block/break binding agrees with native":
    for k in [0, 1, 2, 3, 4, 9]:
      checkpoint "k=" & $k
      check ("two" in nativeRun(s1b(k)).hits) == (k <= 3)
    discard pinExact(s1bTwo, cellKey(axConstruct, "block/break/nested"),
                     domain = sampled([0, 1, 2, 3, 4, 9]))
    discard pinExact(s1bb, cellKey(axConstruct, "block/break/forLoopLabel"),
                     domain = sampled([0, 1, 2, 3, 9]))

  test "S7: expression-position statement lists and drains agree with native":
    discard pinExact(inExpr, cellKey(axConstruct, "stmtListExpr/ifCase"),
                     domain = sampled([-5, 0, 1, 5, 7]))
    discard pinExact(inExprTry, cellKey(axConstruct, "drain/tryNestedProc"),
                     domain = sampled([-1, 0, 1, 5]))
    # Exact on both toolchains (the comment at `drainF`): the universe join
    # needs a public exact record for this modelled cell on every leg.
    discard pinExact(drainOrder, cellKey(axConstruct, "drain/argOrder"),
                     domain = sampled([0, 3, 5]))

suite "RFC-0016 K2-0: CRH-09 items":
  test "W-24: filterIt is walked, its verdicts agree with native":
    # K2-0 pinned a named feUnsupportedExprKind decline: Nim 2.2.10's
    # filterIt ends in `move result`, a command the walker's parseExpr did not
    # read. int6 D1 (73e91183) reads a command as a call, so filterIt is
    # walked: the sat witness replays natively (pinFind judges it). The
    # never-reached label has no witness; past the k-unroll bound it is an
    # untrusted sxUnknown, never a sat.
    check "hit" in nativeRun(filterSut(@[1])).hits
    let r = pinFind(filterSut, tLabel("hit"), pinSettingsConst)
    checkpoint show(r.errors)
    check r.status == sxSat and r.trusted
    check not r.errors.named(weInternalWalkerFault)
    check not r.errors.named(feUnsupportedExprKind)
    let u = pinFind(filterNever, tLabel("hit"), pinSettingsConst)
    checkpoint show(u.errors)
    check u.status != sxSat
    check u.status == sxUnsat or not u.trusted

  test "HRV-45: cast[int32] over a helper's result is a named decline":
    pinDecline(cast32, cellKey(axTypeOp, "cast/int32"), feUnsupportedExprKind)

  test "W-25: bitwise not on an int agrees with native":
    discard pinExact(notInt, cellKey(axTypeOp, "not/int"),
                     domain = sampled([-5, 0, 4, high(int)]))

  test "W-28: < on ptr is a named decline, not a cmpBV fault":
    pinDecline(ptrLt, cellKey(axDefinedness, "order/pointer"), feUnsupportedOp,
               needle = "bLt")

  test "HRV-47 / HRV-49: char-set contains and array[Enum, T] agree with native":
    discard pinExact(inSet, cellKey(axTypeOp, "set/char/in"),
                     domain = sampled(['0', '5', 'a']))
    discard pinExact(inSetCall, cellKey(axTypeOp, "set/char/contains"),
                     domain = sampled(['0', '5', 'a']))
    discard pinExact(arrEnum, cellKey(axTypeClass, "array/enumIndex"),
                     domain = sampled([0, 5, 6]))

  test "HRV-43 (N35): a guard-shaped callee in a while guard no longer crashes":
    check "hit" in nativeRun(n35a(3)).hits
    for fn in [0, 1]:
      let r = if fn == 0: symexFind(n35a, tLabel("hit"), pinSettingsConst)
              else: symexFind(n35b, tLabel("hit"), pinSettingsConst)
      checkpoint $r.status & show(r.errors)
      check r.status in {sxSat, sxUnknown}
      check not r.errors.named(weInternalWalkerFault)
      check r.errors.named(beBudgetExhausted)

  test "HRV-51: thirty sequential symexFind calls in one binary do not run out of Z3 memory":
    for i in 1 .. 30:
      let r = symexFind(small, tLabel("hit"), pinSettingsConst)
      checkpoint "call " & $i & ": " & $r.status & show(r.errors)
      check r.status == sxSat
      check r.errors.len == 0

  test "HRV-46: the PCRE interpreter crashes natively on a long subject":
    # Not a walker verdict: the native engine dies, with no cell to decline it.
    # 100000 bytes crash here (Linux PCRE); 10000 do not, so the 8000-byte
    # figure of the row is a Windows PCRE 8.45 / stack figure.
    let src = "import std/re, strutils\nlet s = repeat(\"ab\", 50000)\n" &
              "echo match(s, re\"(a|b)*c\")\n"
    pinCrash(cellKey(axBuild, "pcre/interpreter/longSubject"), src, [], ceSegv)

suite "RFC-0016 K2-0: probes this build cannot run":
  test "W-19b: a dynamic-subtype =destroy hook is the same fault as INT-11":
    check "hit" in nativeRun(dynSut(1)).hits
    let r = symexFind(dynSut, tLabel("hit"), pinSettingsConst)
    checkpoint show(r.errors)
    check not r.faulted("coerceIntLit")
    pinDecline(dynSut, cellKey(axConstruct, "hook/=destroy/dynamicSubtype"), feUnsupportedExprKind)

  test "W-19b: createThread declines by name at the call, never a verdict":
    check "hit" in nativeRun(thrSut(1)).hits
    let r = symexFind(thrSut, tLabel("hit"), pinSettingsConst)
    checkpoint show(r.errors)
    # RFC-0016 K4c made `typedthreads.createThread` decline at the CALL by its
    # `never` row (`callDeclines`), before the stdlib body (pthread or Win32)
    # is registered. The probe's invariant is unchanged (no verdict, no
    # fault); its old expectation of the K2-0 `ptrPointeeTy` fault is stale.
    check r.status == sxUnknown
    check not r.trusted
    check r.errors.named(feUnsupportedOp)
    check not r.errors.named(weInternalWalkerFault)
    var named = false
    for e in r.errors:
      if e.kind == feUnsupportedOp and "routine `createThread` is not modelled" in e.msg:
        named = true
    check named
    pinDecline(thrSut, cellKey(axConstruct, "threads/createThread"),
               feUnsupportedOp, needle = "routine `createThread` is not modelled")

  test "W-19b: a signal handler writing a global declines (not a fault)":
    check "hit" in nativeRun(sigSut(1)).hits
    pinDecline(sigSut, cellKey(axConstruct, "signals/handler"), feOpaqueCallUnmodelled)

  test "W-19b: an opaque proc with a var T parameter havocs it (no stale environment)":
    check "hit" in nativeRun(opqZero(3)).hits
    check "hit" notin nativeRun(opqNonzero(3)).hits
    # The walker must not claim the stale value (x == v, nonzero) as a trusted
    # hit of opqNonzero, nor refute opqZero.
    let nz = symexFind(opqNonzero, tLabel("hit"), pinSettingsConst)
    checkpoint $nz.status & show(nz.errors)
    check not (nz.status == sxSat and nz.errors.len == 0)
    check nz.errors.named(feGlobalHavoc)
    let z = symexFind(opqZero, tLabel("hit"), pinSettingsConst)
    checkpoint $z.status & show(z.errors)
    check z.status != sxUnsat

suite "RFC-0016 K2-0: soundness (SND-13)":
  test "a macro-built push whose pop is macro-built too":
    # Natively the fieldChecks are off, so the discriminant write is silent.
    check native(macPair(4)) == "hit"
    let r = symexFind(macPair, tLabel("hit"), pinSettingsConst)
    checkpoint $r.status & " " &
      (if r.status == sxRaised: r.raisedTypeId else: "") & " " & show(r.errors)
    when compilerCheckOptions:
      # RFC-0016 W4: the compiler recorded `fieldChecks: off` on the symbol
      # (`macros.getCheckOptions`, toolchain patch 0010); the routine is
      # walked with the check off, as native runs it.
      check r.status == sxSat
      check r.trusted
      discard pinExact(macPair, cellKey(axPragma, "push/macroBuiltPair"))
    else:
      # RFC-0016 W4 (SND-13 fixed on the fallback): neither the push nor the
      # pop is in the source the scan reads, so the routine, which follows a
      # module-level macro call with no written `{.pop.}` between, declines
      # rather than being read as checked (the false `FieldDefect` it once
      # reported).
      check r.status == sxUnknown
      pinDecline(macPair, cellKey(axPragma, "push/macroBuiltPair"),
                 feCheckOption, needle = "follows")

  test "a push that is never popped declines (the scan reads it to the end)":
    # RFC-0016 int6: read to the end, the position is `fieldChecks: off` on
    # every reading, so it is modelled; int6-f: the wrong-branch write is
    # the off build's (the union's bytes, the member made active), exact.
    check native(npField(4)) == "hit"
    let r = pinExact(npField, cellKey(axPragma, "push/neverPopped"))
    checkpoint show(r.errors)
    check r.status == sxSat
    check r.trusted

suite "RFC-0016 K2-0: closure probes (W-19c)":
  test "S1b: nested block/break binding agrees with native":
    for k in [0, 1, 2, 3, 4, 9]:
      checkpoint "k=" & $k
      check ("two" in nativeRun(s1b(k)).hits) == (k <= 3)
    discard pinExact(s1bTwo, cellKey(axConstruct, "block/break/nested"),
                     domain = sampled([0, 1, 2, 3, 4, 9]))
    discard pinExact(s1bb, cellKey(axConstruct, "block/break/forLoopLabel"),
                     domain = sampled([0, 1, 2, 3, 9]))

  test "S7: expression-position statement lists and drains agree with native":
    discard pinExact(inExpr, cellKey(axConstruct, "stmtListExpr/ifCase"),
                     domain = sampled([-5, 0, 1, 5, 7]))
    discard pinExact(inExprTry, cellKey(axConstruct, "drain/tryNestedProc"),
                     domain = sampled([-1, 0, 1, 5]))
    # Exact on both toolchains (the comment at `drainF`): the universe join
    # needs a public exact record for this modelled cell on every leg.
    discard pinExact(drainOrder, cellKey(axConstruct, "drain/argOrder"),
                     domain = sampled([0, 3, 5]))

suite "RFC-0016 K2-0: CRH-09 items":
  test "W-24: filterIt is walked, its verdicts agree with native":
    # K2-0 pinned a named feUnsupportedExprKind decline: Nim 2.2.10's
    # filterIt ends in `move result`, a command the walker's parseExpr did not
    # read. int6 D1 (73e91183) reads a command as a call, so filterIt is
    # walked: the sat witness replays natively (pinFind judges it). The
    # never-reached label has no witness; past the k-unroll bound it is an
    # untrusted sxUnknown, never a sat.
    check "hit" in nativeRun(filterSut(@[1])).hits
    let r = pinFind(filterSut, tLabel("hit"), pinSettingsConst)
    checkpoint show(r.errors)
    check r.status == sxSat and r.trusted
    check not r.errors.named(weInternalWalkerFault)
    check not r.errors.named(feUnsupportedExprKind)
    let u = pinFind(filterNever, tLabel("hit"), pinSettingsConst)
    checkpoint show(u.errors)
    check u.status != sxSat
    check u.status == sxUnsat or not u.trusted

  test "HRV-45: cast[int32] over a helper's result is a named decline":
    pinDecline(cast32, cellKey(axTypeOp, "cast/int32"), feUnsupportedExprKind)

  test "W-25: bitwise not on an int agrees with native":
    discard pinExact(notInt, cellKey(axTypeOp, "not/int"),
                     domain = sampled([-5, 0, 4, high(int)]))

  test "W-28: < on ptr is a named decline, not a cmpBV fault":
    pinDecline(ptrLt, cellKey(axDefinedness, "order/pointer"), feUnsupportedOp,
               needle = "bLt")

  test "HRV-47 / HRV-49: char-set contains and array[Enum, T] agree with native":
    discard pinExact(inSet, cellKey(axTypeOp, "set/char/in"),
                     domain = sampled(['0', '5', 'a']))
    discard pinExact(inSetCall, cellKey(axTypeOp, "set/char/contains"),
                     domain = sampled(['0', '5', 'a']))
    discard pinExact(arrEnum, cellKey(axTypeClass, "array/enumIndex"),
                     domain = sampled([0, 5, 6]))

  test "HRV-43 (N35): a guard-shaped callee in a while guard no longer crashes":
    check "hit" in nativeRun(n35a(3)).hits
    for fn in [0, 1]:
      let r = if fn == 0: symexFind(n35a, tLabel("hit"), pinSettingsConst)
              else: symexFind(n35b, tLabel("hit"), pinSettingsConst)
      checkpoint $r.status & show(r.errors)
      check r.status in {sxSat, sxUnknown}
      check not r.errors.named(weInternalWalkerFault)
      check r.errors.named(beBudgetExhausted)

  test "HRV-51: thirty sequential symexFind calls in one binary do not run out of Z3 memory":
    for i in 1 .. 30:
      let r = symexFind(small, tLabel("hit"), pinSettingsConst)
      checkpoint "call " & $i & ": " & $r.status & show(r.errors)
      check r.status == sxSat
      check r.errors.len == 0

  test "HRV-46: the PCRE interpreter crashes natively on a long subject":
    # Not a walker verdict: the native engine dies, with no cell to decline it.
    # 100000 bytes crash here (Linux PCRE); 10000 do not, so the 8000-byte
    # figure of the row is a Windows PCRE 8.45 / stack figure.
    let src = "import std/re, strutils\nlet s = repeat(\"ab\", 50000)\n" &
              "echo match(s, re\"(a|b)*c\")\n"
    pinCrash(cellKey(axBuild, "pcre/interpreter/longSubject"), src, [], ceSegv)

suite "RFC-0016 K2-0: probes this build cannot run":
  test "INT-15: setControlCHook is not in hostRuntimeHook (Windows re-exec only)":
    skipCell(cellKey(axBuild, "replay/hostHook/setControlCHook"),
             "K2-0 INT-15: a fork replay (Linux, macOS) copies the hook, so there is no divergence to probe; " &
             "the re-exec replay is Windows-only. Static finding: hostRuntimeHook (replayproc.nim) checks six hooks, not setControlCHook")
  test "W-19b: Windows re-exec unseen macro hooks (no Windows host)":
    skipCell(cellKey(axBuild, "replay/hostHook/macroHooks"),
             "K2-0 W-19b: Windows re-exec replay only; no Windows host")
