## RFC-0016 PRC-60. Z3 names the if-then-else declaration `if` (decl kind
## `Z3_OP_ITE`), not `ite`, on both pinned builds (4.13.4 and 5.1). The two
## walks `lenUntouched` and `tabNoDeletion` (the `ptr` of unknown origin
## into a seq held in a heap cell, or into a table value) matched the merge
## by the name "ite", so the merge fell to the fallback arm, which answers
## "untouched": a length or a deletion on ONE branch of a merge was not seen,
## and the decline of a `ptr` that may dangle was skipped.
##
## REACHABILITY. A plain `if c:` forks the walk into two paths that are never
## merged, so the `ite` the two walks read is NOT built by it (the pins on
## `sutLenMerge*` / `sutTabMerge` below are plain behaviour pins: they stay
## green under the decl-kind mutation, `z3OpIteKind = 0x7fff`). The merge is
## built where a short-circuit chain joins its operand's survivors with the
## skip path (`mergeJoinPaths`, walk_expr.nim: `checkedIte(cond, armHeap,
## skipHeap)` per heap key): `if c and resize(h)` leaves `ite(c, store(len,
## o, computed), len)` as the length heap, which `lenUntouched` reads
## (runtime_heap.nim, the `ptr` of unknown origin into a seq held in a heap
## cell). Those `sutJoin*` pins are the ones the mutation turns red.
##
## WHAT CHANGES (len): the operand resizes the seq (`add` then `del`: the
## length term is unchanged, the elements move). The pointer taken before
## dangles, natively. With the name match the walk read the merge as untouched
## and modelled the write as landing in `xs[0]`; the verdict was an UNTRUSTED
## `sxSat` (the decline is still recorded on the resizing path), `sutJoinSat`'s
## target unreachable natively, `sutJoinUnsat`'s reachable. Now both are
## `sxUnknown`. No trusted wrong verdict was observed on either build: this is
## a verdict-status / precision change, not a measured soundness leak. The
## table walk (`tabNoDeletion`) is reached the same way (`sutTabJoin`), but no
## native move of an entry was found for the keys tried: a conservative-decline
## pin, not a demonstrated wrong verdict.
##
## Every expectation below is Nim's (the "nim" test runs the same code).

import std/[unittest, strutils, options, tables]
import nelli/symex
import nelli/smt/types
import nelli/smt/canonicalize
import nelli/smt/runtime
import s8ct_platform
from ./s8cu_helpers import pinDecline, pinFind, cellKey, faGeneric

const declKey = cellKey(faGeneric, "win_j_itekind")

proc show(errs: seq[SymexErrorInfo]): string =
  var parts: seq[string]
  for e in errs: parts.add $e.kind & "/" & $e.severity & ": " & e.msg
  "[" & parts.join(", ") & "]"

template clean(fn: typed, lbl: string, want: SymexStatusKind): untyped =
  block:
    let r = pinFind(fn, tLabel(lbl), SymexSettings())
    checkpoint lbl & " " & $r.status & " " & show(r.errors)
    check r.status == want
    for e in r.errors: check e.severity == sevHint
    r

type HJ = ref object
  xs: seq[int]

proc sutLenMerge(h: HJ; p: ptr int; c: bool) =
  ## One branch adds then pops: the length is the input length, the
  ## elements may have moved. The target is reachable on the other branch,
  ## where the pointer is intact.
  if h == nil or p == nil or h.xs.len < 1: return
  if c:
    h.xs.add 1
    h.xs.del(h.xs.high)
  p[] = 6
  if h.xs[0] == 6: symexTarget("lm")

proc sutLenMergeElse(h: HJ; p: ptr int; c: bool) =
  ## The same on the else arm.
  if h == nil or p == nil or h.xs.len < 1: return
  if c: discard
  else:
    h.xs.add 1
    h.xs.del(h.xs.high)
  p[] = 6
  if not c and h.xs[0] == 6: symexTarget("lme")

proc sutLenMergeSat(h: HJ; p: ptr int; c: bool) =
  ## The target needs the resizing branch: natively the write through `p`
  ## is lost (the elements moved), so `xs[0]` stays 0.
  if h == nil or p == nil or h.xs.len < 1: return
  if c:
    h.xs.add 1
    h.xs.del(h.xs.high)
  p[] = 6
  if c and h.xs[0] == 6: symexTarget("lms")

proc sutLenMergeUnsat(h: HJ; p: ptr int; c: bool) =
  ## The engine's alias model refuted this target; natively it is reached
  ## (`c`, `xs[0] == 0`): a false `sxUnsat`.
  if h == nil or p == nil or h.xs.len < 1: return
  if c:
    h.xs.add 1
    h.xs.del(h.xs.high)
  p[] = 6
  if c and h.xs[0] != 6: symexTarget("lmu")

proc sutLenKeep(h: HJ; p: ptr int; c: bool) =
  ## A branch that stores an element only: no resize, the pointer is exact.
  if h == nil or p == nil or h.xs.len < 1: return
  if c: h.xs[0] = 1
  p[] = 6
  if h.xs[0] == 6: symexTarget("lk")

proc sutLenKeepDead(h: HJ; p: ptr int; c: bool) =
  ## One pointer cannot write both elements.
  if h == nil or p == nil or h.xs.len < 2: return
  if c: h.xs[0] = 1
  h.xs[0] = 0
  h.xs[1] = 0
  p[] = 9
  if h.xs[0] == 9 and h.xs[1] == 9: symexTarget("lkd")

proc sutTabMerge(t: var Table[string, int]; p: ptr int; c: bool) =
  ## One branch deletes a key and puts it back: the entries may shift.
  if p == nil or not t.hasKey("a") or not t.hasKey("b"): return
  if c:
    t.del("b")
    t["b"] = 1
  p[] = 5
  if c and t["a"] == 5: symexTarget("tm")

proc sutTabKeep(t: var Table[string, int]; p: ptr int; c: bool) =
  if p == nil or not t.hasKey("a") or not t.hasKey("b"): return
  if c: t["b"] = 1
  p[] = 5
  if t["a"] == 5: symexTarget("tk")

proc sutTabKeepDead(t: var Table[string, int]; p: ptr int; c: bool) =
  ## One pointer cannot write both values.
  if p == nil or not t.hasKey("a") or not t.hasKey("b"): return
  if c: t["b"] = 1
  t["a"] = 0
  t["b"] = 0
  p[] = 5
  if t["a"] == 5 and t["b"] == 5: symexTarget("tkd")

proc resizeOp(h: HJ): bool =
  h.xs.add 1
  h.xs.del(h.xs.high)
  true

proc bumpOp(h: HJ): bool =
  h.xs[0] = 1
  true

proc sutJoinSat(h: HJ; p: ptr int; c: bool) =
  ## The operand of the short-circuit resizes: natively the write through
  ## `p` is lost, so `xs[0]` (0 on entry) stays 0 and the target is
  ## unreachable. Was an untrusted `sxSat`.
  if h == nil or p == nil or h.xs.len < 1 or h.xs[0] != 0: return
  if c and resizeOp(h): discard
  p[] = 6
  if c and h.xs[0] == 6: symexTarget("js")

proc sutJoinUnsat(h: HJ; p: ptr int; c: bool) =
  ## Natively reached (`c`, `xs[0] == 0` on entry, the write lost). Was an
  ## untrusted `sxSat`.
  if h == nil or p == nil or h.xs.len != 1 or h.xs[0] != 0: return
  if c and resizeOp(h): discard
  p[] = 6
  if c and h.xs[0] == 0: symexTarget("ju")

proc sutJoinKeep(h: HJ; p: ptr int; c: bool) =
  ## The operand stores an element only: the join is a merge of stores of
  ## read-back lengths, the pointer is exact.
  if h == nil or p == nil or h.xs.len < 1 or h.xs[0] != 0: return
  if c and bumpOp(h): discard
  p[] = 6
  if h.xs[0] == 6: symexTarget("jk")

proc sutJoinKeepDead(h: HJ; p: ptr int; c: bool) =
  if h == nil or p == nil or h.xs.len < 2: return
  if c and bumpOp(h): discard
  h.xs[0] = 0
  h.xs[1] = 0
  p[] = 9
  if h.xs[0] == 9 and h.xs[1] == 9: symexTarget("jkd")

proc delPutOp(t: var Table[string, int]): bool =
  t.del("b")
  t["b"] = 1
  true

proc sutTabJoin(t: var Table[string, int]; p: ptr int; c: bool) =
  if p == nil or not t.hasKey("a") or not t.hasKey("b"): return
  if c and delPutOp(t): discard
  p[] = 5
  if c and t["a"] == 5: symexTarget("tj")

suite "PRC-60: a merge read by decl kind, not by the name \"ite\"":
  test "nim":
    let h = HJ(xs: @[0])
    sutLenKeep(h, addr h.xs[0], true)
    check h.xs[0] == 6
    var tb = {"a": 1, "b": 2}.toTable
    sutTabKeep(tb, addr tb["a"], true)
    check tb["a"] == 5
    # The resizing branch moved the elements: the write through `p` is lost
    # (the engine's alias model said `xs[0] == 6`).
    let h2 = HJ(xs: @[0])
    let p2 = addr h2.xs[0]
    h2.xs.add 1
    h2.xs.del(h2.xs.high)
    p2[] = 6
    check p2 != addr h2.xs[0]
    check h2.xs[0] == 0

  test "nim: the resizing operand loses the write through the pointer":
    let h = HJ(xs: @[0])
    sutJoinSat(h, addr h.xs[0], true)
    check h.xs[0] == 0
    let g = HJ(xs: @[0])
    sutJoinUnsat(g, addr g.xs[0], true)
    check g.xs[0] == 0
    let k = HJ(xs: @[0])
    sutJoinKeep(k, addr k.xs[0], true)
    check k.xs[0] == 6

  test "a target reachable on the untouched branch stays a trusted sxSat":
    ## The witness has `c` false (the pointer intact). The resizing branch
    ## records its decline (`feUnsupportedOp`, "may dangle") on its own path;
    ## it does not taint the verdict.
    let r = pinFind(sutLenMerge, tLabel("lm"), SymexSettings())
    check r.status == sxSat
    check r.trusted
    if r.status == sxSat:
      check replayedOrNotMarshallable(
        replayWitness(sutLenMerge, r.witness, tLabel("lm"), {}), roConfirmed)

  test "a target that needs the else arm, which resized, declines":
    pinDecline(sutLenMergeElse, declKey, feUnsupportedOp, tLabel("lme"), "may dangle")

  test "a target that needs the resizing branch declines (was a false sxSat)":
    pinDecline(sutLenMergeSat, declKey, feUnsupportedOp, tLabel("lms"), "may dangle")

  test "a target native reaches declines (was a false sxUnsat)":
    pinDecline(sutLenMergeUnsat, declKey, feUnsupportedOp, tLabel("lmu"), "may dangle")

  test "a seq stored into on one branch of a merge stays exact":
    discard clean(sutLenKeep, "lk", sxSat)
    discard clean(sutLenKeepDead, "lkd", sxUnsat)

  test "a target that needs the branch that deleted and put back a key declines":
    pinDecline(sutTabMerge, declKey, feUnsupportedOp, tLabel("tm"), "may dangle")

  test "a table entry stored on one branch of a merge stays exact":
    discard clean(sutTabKeep, "tk", sxSat)
    discard clean(sutTabKeepDead, "tkd", sxUnsat)

  test "a resizing short-circuit operand declines, not an untrusted sxSat of an unreachable target":
    pinDecline(sutJoinSat, declKey, feUnsupportedOp, tLabel("js"), "may dangle")
    ## With the name match (`z3OpIteKind` unreadable) the verdict is an
    ## untrusted `sxSat`, the merge read as untouched; the fix is `sxUnknown`.
    let rjs = pinFind(sutJoinSat, tLabel("js"), SymexSettings())
    check rjs.status == sxUnknown

  test "a resizing short-circuit operand declines, not an untrusted sxSat":
    pinDecline(sutJoinUnsat, declKey, feUnsupportedOp, tLabel("ju"), "may dangle")
    ## With the name match (`z3OpIteKind` unreadable) the verdict is an
    ## untrusted `sxSat`, the merge read as untouched; the fix is `sxUnknown`.
    let rju = pinFind(sutJoinUnsat, tLabel("ju"), SymexSettings())
    check rju.status == sxUnknown

  test "a short-circuit operand that stores an element stays exact":
    discard clean(sutJoinKeep, "jk", sxSat)
    discard clean(sutJoinKeepDead, "jkd", sxUnsat)

  test "a short-circuit operand that deleted and put back a key declines":
    pinDecline(sutTabJoin, declKey, feUnsupportedOp, tLabel("tj"), "may dangle")

  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 1024
