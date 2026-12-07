## RFC-0016 PRC-05f: a `var`, parameter or computed proc value handed an
## `mpairs` view and its Table (`closureTakesView`).
##
## In Nim the view and the Table are one location, which a direct call models
## (`cViewAliases`); a call through a proc value had no such entry and
## declined. A LOCAL proc value with a `var` formal whose routine set
## `procValueTargets` bounds is split by the routine it holds
## (`splitProcViewStmt`, `if f == r:` the direct call), so each arm is the
## direct call the walk already decides. A value read from an array of
## routines was already exact (its dispatch is by element). A parameter proc
## value and one returned by a call are not bounded by `procValueTargets`:
## they keep the decline, by name.
##
## Measured natively (c) at walker 737 for x in {-3, 0, 7}: the call returns
## t[k] after its own write, x + 1 through `rab` and x + 2 through `rcd`, for
## every path here (`viaVar` x + 1; `viaBranch` x + 2 exactly when `c`;
## `viaParam` x + 1; `viaSeq` i = 0 x + 1, i = 1 x + 2; `viaRet` x + 2 exactly
## when `c`).
import std/[unittest, strutils, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05f_procview")

template guardT(): untyped {.dirty.} =
  if t0.len != 1 or "a" notin t0: return
  let x = t0["a"]
  if x > 100 or x < -100: return

type RF = proc (v: var int; t: Table[string, int]; k: string): int {.nimcall.}

proc rab(v: var int; t: Table[string, int]; k: string): int =
  v += 1
  t[k]
proc rcd(v: var int; t: Table[string, int]; k: string): int =
  v += 2
  t[k]

# ---- 1. a `var` proc value naming one routine ---------------------------------
proc viaVar(t0: Table[string, int]) =
  guardT()
  var t = t0
  var f = rab
  for k, v in t.mpairs:
    let r = f(v, t, k)
    if r == x + 1: symexTarget("hit")
proc viaVarD(t0: Table[string, int]) =
  guardT()
  var t = t0
  var f = rab
  for k, v in t.mpairs:
    let r = f(v, t, k)
    if r == x: symexTarget("hit")

# ---- 2. reassigned on a branch: two targets -----------------------------------
proc viaBranch(t0: Table[string, int]; c: bool) =
  guardT()
  var t = t0
  var f = rab
  if c: f = rcd
  for k, v in t.mpairs:
    let r = f(v, t, k)
    if r == x + 2: symexTarget("hit")
proc viaBranchD(t0: Table[string, int]; c: bool) =
  guardT()
  var t = t0
  var f = rab
  if c: f = rcd
  for k, v in t.mpairs:
    let r = f(v, t, k)
    if (r == x + 2 and not c) or (r == x + 1 and c): symexTarget("hit")

# ---- 3. a parameter proc value ------------------------------------------------
proc g3(t0: Table[string, int]; f: RF; x: int) =
  var t = t0
  for k, v in t.mpairs:
    if f(v, t, k) == x + 1: symexTarget("hit")
proc viaParam(t0: Table[string, int]) =
  guardT()
  g3(t0, rab, x)

# ---- 4. computed proc values --------------------------------------------------
proc viaSeq(t0: Table[string, int]; i: int) =
  guardT()
  if i < 0 or i > 1: return
  var t = t0
  let fs = [rab, rcd]
  for k, v in t.mpairs:
    if fs[i](v, t, k) == x + 2: symexTarget("hit")
proc viaSeqD(t0: Table[string, int]; i: int) =
  guardT()
  if i < 0 or i > 1: return
  var t = t0
  let fs = [rab, rcd]
  for k, v in t.mpairs:
    if fs[i](v, t, k) == x: symexTarget("hit")
proc pick(c: bool): RF = (if c: rcd else: rab)
proc viaRet(t0: Table[string, int]; c: bool) =
  guardT()
  var t = t0
  let f = pick(c)
  for k, v in t.mpairs:
    if f(v, t, k) == x + 2: symexTarget("hit")

suite "PRC-05f: a proc value handed an mpairs view and its Table":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 770

  test "a var proc value naming one routine: exact":
    check pinFind(viaVar, tLabel("hit")).status == sxSat
    check pinFind(viaVarD, tLabel("hit")).status == sxUnsat

  test "a var proc value reassigned on a branch: exact":
    check pinFind(viaBranch, tLabel("hit")).status == sxSat
    check pinFind(viaBranchD, tLabel("hit")).status == sxUnsat

  test "a parameter proc value declines by name":
    pinDecline(viaParam, declKey, feUnsupportedOp, needle = "proc value")

  test "a proc value read from an array of routines: exact":
    check pinFind(viaSeq, tLabel("hit")).status == sxSat
    check pinFind(viaSeqD, tLabel("hit")).status == sxUnsat

  test "a proc value returned by a call declines by name":
    pinDecline(viaRet, declKey, feUnsupportedOp, needle = "proc value")
