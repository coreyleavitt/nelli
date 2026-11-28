## RFC-0016 CRH-03 (INT-02): a ref-local walk whose live path set doubles at
## every `if` ends as a named decline within the work budget, never an
## out-of-memory kill.
##
## `iteDeep`'s exact SUT (RFC-0005 S8ct "For RFC-0016" 2) is not in the tree, so
## this is the shape that reproduces the failure: a `ref` local rebuilt on a
## guard 24 times in a row (`q = Node(v: i, next: q)`). Each guard forks the
## walk and nothing joins the forks (path merging is RFC-0017 MOV-01), so the
## live set is 2^i paths after the i-th guard, each holding its own heap chain.
## Measured (podman, c, `NELLI_MEM_MB=3000`): the walk takes 0.5 s at 9 guards,
## 9 s and 8,192 live paths (408 MB) at 13, doubling per guard, and was killed
## by the memory cap near 2^16 paths. Before this change no budget bit: the
## solver checks along the way are cheap, so `walkRLimit` (charged for solver
## and query-building work only) was nowhere near spent. The walk now charges
## each live path past `walkerLivePathFree` per statement
## (`walkerLivePathUnits`, `walkBlock`), so the same walk is cut as
## `ckWalkWork` (`beBudgetExhaustedPrune`).
##
## Run this file under `NELLI_MEM_MB=3000`; a regression is then a fast kill.
import std/[unittest, strutils]
import nelli/smt/canonicalize   ## symexWalkerVersion
import nelli/symex
import nelli/smt/errorkind
import ./s8cu_helpers

type Node = ref object
  v: int
  next: Node

proc iteDeep(k: int): int =
  var q = Node(v: 0)
  if k == 1:
    q = Node(v: 1, next: q)
  if k == 2:
    q = Node(v: 2, next: q)
  if k == 3:
    q = Node(v: 3, next: q)
  if k == 4:
    q = Node(v: 4, next: q)
  if k == 5:
    q = Node(v: 5, next: q)
  if k == 6:
    q = Node(v: 6, next: q)
  if k == 7:
    q = Node(v: 7, next: q)
  if k == 8:
    q = Node(v: 8, next: q)
  if k == 9:
    q = Node(v: 9, next: q)
  if k == 10:
    q = Node(v: 10, next: q)
  if k == 11:
    q = Node(v: 11, next: q)
  if k == 12:
    q = Node(v: 12, next: q)
  if k == 13:
    q = Node(v: 13, next: q)
  if k == 14:
    q = Node(v: 14, next: q)
  if k == 15:
    q = Node(v: 15, next: q)
  if k == 16:
    q = Node(v: 16, next: q)
  if k == 17:
    q = Node(v: 17, next: q)
  if k == 18:
    q = Node(v: 18, next: q)
  if k == 19:
    q = Node(v: 19, next: q)
  if k == 20:
    q = Node(v: 20, next: q)
  if k == 21:
    q = Node(v: 21, next: q)
  if k == 22:
    q = Node(v: 22, next: q)
  if k == 23:
    q = Node(v: 23, next: q)
  if k == 24:
    q = Node(v: 24, next: q)
  if q.v == 3:
    symexTarget("hit")
  q.v

const refMergeKey = cellKey(faGeneric, "crh03_ref_merge_walk")

suite "CRH-03: a ref-local merge walk is bounded":
  test "24 chained ref rebuilds end as a walk-work decline":
    pinDecline(iteDeep, refMergeKey, beBudgetExhaustedPrune,
               needle = "walk work cap")

  test "the walker version carries the live-path charge (floor pin)":
    check parseInt(symexWalkerVersion) >= 511
