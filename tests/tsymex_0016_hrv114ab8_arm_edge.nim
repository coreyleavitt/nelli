## RFC-0016 slice 114ab8: an intended-coverage claim is confirmed by the
## native coverage edge of the arm the flip aimed at. Slice 114ab6's evidence
## is about the INPUT the property received (the native value equals the
## bound value); it says nothing about the BRANCH the claim names. A walker
## model of the condition that is wrong while the binding is right hands the
## property exactly the solved value and still runs the other arm. Each
## property counts its own gate executions, and the `{.cover.}` edge of the
## aimed arm is the ground truth the claim must agree with.

import std/unittest
import std/strutils
import nelli
import nelli/concolic
import nelli/symex

var leak: int
var lyingHits, faithfulHits: int
var solvedSeen: int
  ## Executions of the lying gate on the walker's solved input: the property
  ## received exactly the bound value (slice 114ab6's evidence holds).

proc poke(v: int) {.symexTransparent.} =
  ## Breaks the pragma's promise: a `{.symexTransparent.}` routine may change
  ## nothing the property observes, so the parser deletes the call. This one
  ## writes the module variable the gate below reads, and the walker's model
  ## of the condition keeps `leak` at the value the property just stored.
  leak = v

proc lyingBranch(p: int) {.cover.} =
  # Walker: `leak = 0` is a definite store and `poke` is deleted, so the
  # gate reads `p + 0 == 246912`, solved at p == 246912, and that is the
  # value the property receives. Natively `leak == p`, so the gate is
  # `2 * p == 246912`: the solved input takes the else arm.
  leak = 0
  poke(p)
  if p + leak == 246912: inc lyingHits
  else: discard "miss"

proc lyingTarget(p: int) =
  ## The native target: notes the solved input outside the walked routine,
  ## so the observation adds no arm of its own to aim at.
  if p == 246912: inc solvedSeen
  lyingBranch(p)

proc faithfulBranch(p: int) {.cover.} =
  if p + p == 246912: inc faithfulHits
  else: discard "miss"

template campaign(strat, ca, prop: untyped): FuzzReport =
  block:
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60), assist = ca)

suite "114ab8 an intended claim is confirmed by the aimed arm's native edge":
  test "floor":
    check parseInt(symexWalkerVersion) >= 961
  test "a solved value the property receives, through a branch modelled wrong, claims nothing":
    let drawn = integers(0, 1_000_000)
    lyingHits = 0
    solvedSeen = 0
    let r = campaign(drawn, concolicAssist(drawn, lyingBranch), lyingTarget)
    let y = r.stats.concolicYield
    checkpoint "yield: " & $y
    check lyingHits == 0
    check y.solvedExact + y.solvedOptimistic > 0
    check solvedSeen > 0
    check y.intendedCovered == 0
    check r.coverageHits == 1
  test "a faithful branch keeps its claim, and the aimed edge is hit":
    let drawn = integers(0, 1_000_000)
    faithfulHits = 0
    let r = campaign(drawn, concolicAssist(drawn, faithfulBranch), faithfulBranch)
    let y = r.stats.concolicYield
    checkpoint "yield: " & $y
    check faithfulHits > 0
    check y.intendedCovered > 0
    # Every claim here is true, whichever arm it aims at: confirming one
    # against the wrong arm's edge demotes a true claim.
    check y.unrelatedCoverage == 0
    check r.coverageHits == 2
