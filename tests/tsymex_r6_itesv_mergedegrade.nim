## iteSV composite-merge degrade (round-6 re-review items 1-2, walker
## v114/v115). `iteSV`'s composite-merge arms (`svString`/`svTable`/
## `svSet`/`svVariant`/`svMultiVariant`/`svUninterpRef`, plus `svSeq`'s
## genuine-non-placeholder branch) used to be `allocDegrade(...); t` --
## returning ONE OPERAND'S CONCRETE VALUE unconditionally, ignoring both
## `cond` and the accumulator `e`. Every caller's index-ite-fold
## (`res = arrElems[0]; for k: res = iteSV(cond_k, arrElems[k], res)`) is a
## LEFT FOLD that always returns `t` at every step, so the fold's final
## value was structurally the LAST array element, independent of the
## symbolic index -- a silent wrong-value substitution.
##
## Renamed from `tsymex_r6_item1_itesv_mergedegrade.nim` (item 5, walker
## v115): a within-round ordinal ("item1") is ambiguous once a later round
## reuses the same numbering; topic names are this suite's convention.
##
## ---- Verification summary (adversarial, container-run) ----------------------
## The expression-level `iekIndex` call site (`lower()`, runtime.nim) is DEAD
## CODE: `mkIndex` (the only constructor for an `iekIndex` IRExpr) has zero
## callers anywhere in the parser -- `nnkBracketExpr` on an `itArray` receiver
## ALWAYS A-normalises to the `isIndex` STATEMENT via `mkIndexStmt`
## (dsl_parser.nim, `of itArray:`), so no real SUT can ever reach it. The one
## LIVE route is the walk-level `isIndex` fold, which calls `iteSV` directly
## with no intervening `lower()`/`lowerBoolInExpr` wrapper -- so the
## `loweringDidDegrade` taint `allocDegrade` deposits is not drained onto the
## surviving path's `uncertain` flag inside `isIndex` itself; it is drained by
## whatever `lower()`/`lowerBoolInExpr` call runs NEXT on that SAME path.
## Every adversarial shape constructed this round -- a single symbolic-index
## read over a local `array[3, string]` literal, and two sibling paths
## (produced by an EARLIER, already-resolved branch) sharing one subsequent
## `isIndex` + comparison pair -- reached `isTargetLabel` with `uncertain ==
## true` and reported a correctly-classified `sxUnknown`, never a fabricated
## `sxSat`. The reason: `isIf`'s own body-walk descends ONE OUTER PATH AT A
## TIME (`walk(br.body, @[armPath], w)`, runtime.nim), so the walker never
## actually batches multiple live siblings through a shared `isIndex`+
## consumer pair in practice, even though nothing in the STATEMENT-level
## `isIndex`/`isLet` handlers themselves would prevent that batching from one
## day mattering (e.g. a HOF/closure fold merging several call-return paths).
##
## Verdict: ROUTE (a) -- sound today, but via a caller-shape coincidence (the
## taint racing whatever lowering call happens to run next), not by
## construction. Fixed regardless, per the review brief: the composite arms
## now return a genuinely FRESH, unconstrained placeholder of the operand's
## own kind instead of the collapsed concrete value, so soundness no longer
## depends on that race. This file pins the classified-`sxUnknown` shape (the
## correct, sound-by-construction outcome) as a permanent regression guard --
## a future edit that reintroduces "return `t`" or breaks the taint mechanism
## must fail one of these tests.
##
## Closing slice (walker v115) additions:
##   - `svSeq`'s GENUINE (non-placeholder) merge arm was re-opened: it still
##     fell through to a collapsed `t` after v114 (its own docstring falsely
##     claimed closure). `array[3, seq[int]]` PARAMETER probes below pin the
##     fix (parameter allocation, not a seq/array literal, so every element
##     is a real, backed, non-placeholder `svSeq` -- exactly the branch that
##     was still broken).
##   - `tyOf`'s `svVariant`/`svMultiVariant` arms dropped the SymVal's own
##     (fully-preserved) plain-field names/types when reconstructing a
##     degrade-placeholder's type, so a later plain-field read crashed with a
##     parser-blame `ValueError` instead of an honest classified decline. An
##     `array[2, Variant]` PARAMETER probe below, followed by a plain-field
##     read, pins the fix.
import std/[unittest, strutils]
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "symex iteSV mergedegrade -- composite-merge degrade, single path":
  test "symbolic index over array[3, string] local literal -- exact (RFC-0005 S8bb), never a fabricated sxSat":
    proc pickString(i: int) =
      let arr = ["zero", "one", "two"]
      if i >= 0 and i < 3:
        if arr[i] == "two":
          symexTarget("item1_pick_string_hit")
    let r = pinFind(pickString, tLabel("item1_pick_string_hit"))
    # RFC-0005 S8bb re-pin: a string merge is Z3's `ite` (it was the
    # fresh-symbol havoc, sxUnknown), so the target is found and the
    # witness is the one index that selects "two".
    check r.status == sxSat
    if r.status == sxSat: check r.witness[0] == 2
    for e in r.errors:
      check not (e.kind == feUnsupportedOpHavoc and "iteSV" in e.msg)

suite "symex iteSV mergedegrade -- two sibling paths merged before a shared isIndex":
  ## Reproduces the specific shape the verification round constructed to
  ## probe for a cross-path `loweringDidDegrade` leak: two live paths
  ## (produced by an earlier, unrelated branch) share ONE subsequent
  ## `isIndex` statement over a composite-typed array, with the vulnerable
  ## array placed in EACH branch in turn (both orderings) to rule out an
  ## order-dependent escape.
  ##
  ## RFC-0005 S8aj (walker 177): `var arr: array[3, string]` now takes
  ## Nim's zero instead of being declined, so the unguarded `arr[i]` is
  ## modelled and its out-of-range read is a genuine `IndexDefect`.
  ## RFC-0005 S8bb: the string merge this suite guarded (it must never
  ## yield a fabricated `sxSat`) is now Z3's exact `ite`, so every probe
  ## below is decided: `sxSat` with the one witness that selects "two"
  ## (they were the havoc's `sxUnknown`, or the raise's `sxRaised`).

  test "vulnerable array in the else branch, index in range":
    proc probeElseIn(flag: bool, i: int) =
      symexAssume(i >= 0 and i < 3)
      var arr: array[3, string]
      if flag:
        arr = ["aaa", "bbb", "ccc"]
      else:
        arr = ["zero", "one", "two"]
      let v = arr[i]
      if v == "two":
        symexTarget("item1_probe_else_in_hit")
    let r = pinFind(probeElseIn, tLabel("item1_probe_else_in_hit"))
    # RFC-0005 S8bb re-pin: the string merge is exact (was the havoc's
    # sxUnknown): the target needs the else branch and index 2.
    check r.status == sxSat
    if r.status == sxSat:
      check r.witness[0] == false and r.witness[1] == 2

  test "vulnerable array in the then branch, index in range":
    proc probeThenIn(flag: bool, i: int) =
      symexAssume(i >= 0 and i < 3)
      var arr: array[3, string]
      if flag:
        arr = ["zero", "one", "two"]
      else:
        arr = ["aaa", "bbb", "ccc"]
      let v = arr[i]
      if v == "two":
        symexTarget("item1_probe_then_in_hit")
    let r = pinFind(probeThenIn, tLabel("item1_probe_then_in_hit"))
    # RFC-0005 S8bb re-pin: as above, the then branch and index 2.
    check r.status == sxSat
    if r.status == sxSat:
      check r.witness[0] == true and r.witness[1] == 2

  test "vulnerable array in the else branch":
    proc probeElse(flag: bool, i: int) =
      var arr: array[3, string]
      if flag:
        arr = ["aaa", "bbb", "ccc"]
      else:
        arr = ["zero", "one", "two"]
      let v = arr[i]
      if i >= 0 and i < 3:
        if v == "two":
          symexTarget("item1_probe_else_hit")
    let r = pinFind(probeElse, tLabel("item1_probe_else_hit"))
    # RFC-0005 S8z re-pin (confirmed by S8aj with the same mechanism):
    # `var arr: array[3, string]` is now Nim's zero value (was a decline
    # that tainted every path), so `arr[i]` read BEFORE the bounds guard
    # surfaces its reachable `IndexDefect` (E6).
    # RFC-0005 S8bb re-pin: the string merge is now exact (it was the
    # fresh-symbol havoc), so the target itself is decided reachable: the
    # one in-range witness selecting "two" (the raise stays reachable for
    # an out-of-range `i`, the in-range twins above have none).
    check r.status == sxSat
    if r.status == sxSat:
      check r.witness[0] == false and r.witness[1] == 2

  test "vulnerable array in the then branch":
    proc probeThen(flag: bool, i: int) =
      var arr: array[3, string]
      if flag:
        arr = ["zero", "one", "two"]
      else:
        arr = ["aaa", "bbb", "ccc"]
      let v = arr[i]
      if i >= 0 and i < 3:
        if v == "two":
          symexTarget("item1_probe_then_hit")
    let r = pinFind(probeThen, tLabel("item1_probe_then_hit"))
    # RFC-0005 S8z re-pin (confirmed by S8aj with the same mechanism):
    # `var arr: array[3, string]` is now Nim's zero value (was a decline
    # that tainted every path), so `arr[i]` read BEFORE the bounds guard
    # surfaces its reachable `IndexDefect` (E6).
    # RFC-0005 S8bb re-pin: the string merge is now exact (it was the
    # fresh-symbol havoc), so the target itself is decided reachable: the
    # one in-range witness selecting "two" (the raise stays reachable for
    # an out-of-range `i`, the in-range twins above have none).
    check r.status == sxSat
    if r.status == sxSat:
      check r.witness[0] == true and r.witness[1] == 2

suite "symex iteSV mergedegrade -- ordinary (non-composite) symbolic array indexing is unaffected":
  test "array[5, int] symbolic index -- still finds a real, correct witness (positive control)":
    proc symbolicIdx(arr: array[5, int], i: int) =
      if i >= 0 and i < 5:
        if arr[i] == 42:
          symexTarget("item1_control_found")
    let r = pinFind(symbolicIdx, tLabel("item1_control_found"))
    check r.status == sxSat
    let i = r.witness[1]
    check i >= 0 and i < 5
    check r.witness[0][i] == 42

suite "symex iteSV mergedegrade -- svSeq genuine (non-placeholder) merge, walker v115":
  ## `array[3, seq[int]]` as a PARAMETER (not a literal): `allocateSym`'s
  ## `itArray` arm recurses into `itSeq` for each element, and `seq[int]`'s
  ## `itInt` elem type IS backed, so all three elements are GENUINE (never
  ## `isUnsupportedFieldPlaceholder`) `svSeq` values -- exactly the branch
  ## re-opened this round.
  ##
  ## RFC-0005 S8at: two seqs of one backed element type now merge EXACTLY
  ## (an `ite` of the element arrays and of the lengths), so each of these
  ## is an exact `sxSat` whose witness replays in Nim -- the v115 hazard
  ## (one operand's value forwarded unconditionally) is what the replay
  ## rules out. They were the classified `feUnsupportedOpHavoc` decline.
  test "symbolic index over array[3, seq[int]] param -- exact sxSat, the witness replays":
    proc pickSeqElem(arr: array[3, seq[int]], i: int) =
      if i >= 0 and i < 3:
        let v = arr[i]
        if v.len == 7:
          symexTarget("seqmerge_pick_hit")
    let r = pinFind(pickSeqElem, tLabel("seqmerge_pick_hit"))
    check r.status == sxSat
    check r.errors.len == 0
    if r.status == sxSat:
      symexCaptureBegin()
      pickSeqElem(r.witness[0], r.witness[1])
      check "seqmerge_pick_hit" in symexCaptureEnd()

  test "two sibling array[3, seq[int]] params merged before a shared isIndex -- vulnerable array first, exact":
    proc probeSeqFirst(flag: bool, a: array[3, seq[int]], b: array[3, seq[int]], i: int) =
      var arr: array[3, seq[int]]
      if flag:
        arr = a
      else:
        arr = b
      if i >= 0 and i < 3:
        let v = arr[i]
        if v.len == 7:
          symexTarget("seqmerge_sibling_first_hit")
    let r = pinFind(probeSeqFirst, tLabel("seqmerge_sibling_first_hit"))
    check r.status == sxSat
    check r.errors.len == 0
    if r.status == sxSat:
      symexCaptureBegin()
      probeSeqFirst(r.witness[0], r.witness[1], r.witness[2], r.witness[3])
      check "seqmerge_sibling_first_hit" in symexCaptureEnd()

  test "two sibling array[3, seq[int]] params merged before a shared isIndex -- vulnerable array second, exact":
    proc probeSeqSecond(flag: bool, a: array[3, seq[int]], b: array[3, seq[int]], i: int) =
      var arr: array[3, seq[int]]
      if flag:
        arr = b
      else:
        arr = a
      if i >= 0 and i < 3:
        let v = arr[i]
        if v.len == 7:
          symexTarget("seqmerge_sibling_second_hit")
    let r = pinFind(probeSeqSecond, tLabel("seqmerge_sibling_second_hit"))
    check r.status == sxSat
    check r.errors.len == 0
    if r.status == sxSat:
      symexCaptureBegin()
      probeSeqSecond(r.witness[0], r.witness[1], r.witness[2], r.witness[3])
      check "seqmerge_sibling_second_hit" in symexCaptureEnd()

suite "symex iteSV mergedegrade -- tyOf plain-field threading for merge-degraded variants, walker v115":
  test "array[2, Variant] param symbolic-index merge, then a plain-field read -- exact (INT-06d), never the parser-blame raise":
    ## RFC-0016 INT-06d (walker 752, afdbf2cb): `iteSV` merges two variants of
    ## one shape as the `ite` of the discriminator, every plain field and
    ## every arm's fields, so the merged element's plain `label` is the
    ## selected element's own. This was a classified `feUnsupportedOp`
    ## decline ("iteSV ... variant"); the decline is closed, and the hit is
    ## exact: the witness indexes a real element whose `label` is 99, the
    ## verdict is trusted, and the native run reaches the label.
    type
      Mv2Kind = enum mv2A, mv2B
      Mv2Shape = object
        label: int          ## plain (shared, always-present) field
        case kind: Mv2Kind
        of mv2A: aval: int
        of mv2B: bval: int
    proc probeVariantMergeThenPlainRead(arr: array[2, Mv2Shape], i: int) =
      if i >= 0 and i < 2:
        let v = arr[i]
        if v.label == 99:
          symexTarget("item2_variant_plain_read_hit")
    let r = pinFind(probeVariantMergeThenPlainRead, tLabel("item2_variant_plain_read_hit"))
    check r.status == sxSat
    check r.trusted
    for e in r.errors:
      check "A-normalised" notin e.msg
      check e.kind != weInternalWalkerFault
      check not (e.kind == feUnsupportedOp and "iteSV" in e.msg)
    if r.status == sxSat:
      check r.witness[1] in 0 .. 1
      if r.witness[1] in 0 .. 1:
        check r.witness[0][r.witness[1]].label == 99
      symexCaptureBegin()
      probeVariantMergeThenPlainRead(r.witness[0], r.witness[1])
      check "item2_variant_plain_read_hit" in symexCaptureEnd()

  test "array[2, Variant] param symbolic-index merge -- the selected element is read, never its sibling (K9d-int3)":
    ## The test above admits a witness whose two elements both carry label
    ## 99, which cannot tell the selected element from the wrong one. Here the
    ## target needs the element at `i` to be 99 AND the element at `1 - i` not
    ## to be, so a walker that read the wrong element (or the last, or the
    ## first) could not produce a replaying witness.
    type
      Mv3Kind = enum mv3A, mv3B
      Mv3Shape = object
        label: int
        case kind: Mv3Kind
        of mv3A: aval: int
        of mv3B: bval: int
    proc probeVariantSelectsOwn(arr: array[2, Mv3Shape], i: int) =
      if i >= 0 and i < 2:
        let v = arr[i]
        if v.label == 99 and arr[1 - i].label != 99:
          symexTarget("item2_variant_selects_own_hit")
    let r = pinFind(probeVariantSelectsOwn, tLabel("item2_variant_selects_own_hit"))
    check r.status == sxSat
    check r.trusted
    if r.status == sxSat:
      check r.witness[1] in 0 .. 1
      if r.witness[1] in 0 .. 1:
        let i = r.witness[1]
        check r.witness[0][i].label == 99
        check r.witness[0][1 - i].label != 99
      symexCaptureBegin()
      probeVariantSelectsOwn(r.witness[0], r.witness[1])
      check "item2_variant_selects_own_hit" in symexCaptureEnd()

  test "array[2, Variant] literal, symbolic index -- each element is read only at its own index (K9d-int3)":
    ## Two elements that differ in label, kind and arm. Index 1 alone reaches
    ## the second element's label, index 0 alone the first's, and no index
    ## reaches a label neither element has.
    type
      Mv4Kind = enum mv4A, mv4B
      Mv4Shape = object
        label: int
        case kind: Mv4Kind
        of mv4A: aval: int
        of mv4B: bval: int
    proc probeSecond(i: int) =
      let arr = [Mv4Shape(label: 1, kind: mv4A, aval: 5),
                 Mv4Shape(label: 99, kind: mv4B, bval: 7)]
      if i >= 0 and i < 2:
        if arr[i].label == 99:
          symexTarget("item2_variant_literal_second_hit")
    proc probeFirst(i: int) =
      let arr = [Mv4Shape(label: 1, kind: mv4A, aval: 5),
                 Mv4Shape(label: 99, kind: mv4B, bval: 7)]
      if i >= 0 and i < 2:
        if arr[i].label == 1:
          symexTarget("item2_variant_literal_first_hit")
    proc probeNeither(i: int) =
      let arr = [Mv4Shape(label: 1, kind: mv4A, aval: 5),
                 Mv4Shape(label: 99, kind: mv4B, bval: 7)]
      if i >= 0 and i < 2:
        if arr[i].label == 50:
          symexTarget("item2_variant_literal_neither_hit")
    let rs = pinFind(probeSecond, tLabel("item2_variant_literal_second_hit"))
    check rs.status == sxSat
    check rs.trusted
    if rs.status == sxSat: check rs.witness[0] == 1
    let rf = pinFind(probeFirst, tLabel("item2_variant_literal_first_hit"))
    check rf.status == sxSat
    check rf.trusted
    if rf.status == sxSat: check rf.witness[0] == 0
    let rn = pinFind(probeNeither, tLabel("item2_variant_literal_neither_hit"))
    check rn.status == sxUnsat

suite "symex iteSV mergedegrade -- walker version pin":
  test "walker version floor >= 115 (item 1 re-opened + item 2: iteSV/tyOf merge-degrade fixes)":
    check parseInt(symexWalkerVersion) >= 115
