## RFC-0016 K9c-g. Every path that reaches a seq element of a type the model
## does not back (`seq[seq[int]]`, `seq[OrderedTable[int, int]]`) must be exact or
## decline `seNestedSeqUnsupported`. None may record `weInternalWalkerFault`,
## which is the label for a walker bug, not for a known modelling gap.
##
## RFC-0016 S8cp-r (walker 400): a `seq[seq[int]]` is backed now (held
## leaf-split, `isTreeSeqElemTy`), so its probes below are a totality check
## over that backed path (each must still be exact or classified, never
## `weInternalWalkerFault`), and the decline pin that needs an element the
## model does not back uses `seq[OrderedTable[int, int]]`, the shared unbacked
## carrier of the suites that pinned a seq of seqs as unbacked.
##
## The probes live in `k9cg_probes.nim`. The `seq[seq[int]]` probes run one
## source per file: this file an empty literal (E),
## `tsymex_0016_k9cg_unbacked_l.nim` a non-empty literal (L),
## `tsymex_0016_k9cg_unbacked_n.nim` `newSeq` (N) and
## `tsymex_0016_k9cg_unbacked_p_{a,b,c,d}.nim` a parameter (P);
## `tsymex_0016_k9cg_unbacked_table.nim` runs the `seq[OrderedTable[int, int]]`
## probes. The 184 walks in one file took about 240 s (152 s of it
## compiling), past `scripts/dt-bounded.sh`'s default 180 s cap; two sources
## per file still ran over the CI ceiling's 150 s on msvc (RFC-0016 INT-51),
## so each source has its own file.
import std/strutils
import nelli/smt/check_options   ## `compilerCheckOptions`: the resolver's own switch
import ./k9cg_probes
import nelli/smt/canonicalize
import ./s8cu_helpers

# The hand-written probe stands before the macro call: a routine after a
# module-level expansion the scan does not read declines without the
# compiler's check options (RFC-0016 W4, SND-13).
proc tabInsertE(k: int) =
  ## The `sInsertE` probe over the unbacked carrier (`seq[OrderedTable[int, int]]`).
  var o: seq[OrderedTable[int, int]] = @[]
  o.insert(initOrderedTable[int, int](), 0)
  symexTarget("t")

genProbes("s", "b", "seq[int]", "@[1]", "@[2]", seqNames, "E")

suite "K9c-g unbacked element paths (seq[seq[int]], empty literal)":
  test "seq[seq[int]] empty-literal paths never record weInternalWalkerFault":
    checkProbes("s", seqNames, "E")

  test "insert into an empty seq of an unbacked element declines as a gap":
    let r = pinFind(tabInsertE, tLabel("t"))
    check r.status == sxUnknown
    check r.errors.named(seNestedSeqUnsupported)
    check not r.errors.named(weInternalWalkerFault)

  test "a loop over an empty seq of an unbacked element runs zero times":
    let r = pinFind(sForInE, tLabel("t"))
    check r.status == sxSat and r.trusted
    let w = pinFind(sWhileE, tLabel("t"))
    when compilerCheckOptions:
      check w.status == sxSat and w.trusted
    else:
      # RFC-0016 W4: without `macros.getCheckOptions` (toolchain patch 0010)
      # the check options of a routine a macro or a template produced cannot
      # be placed by the text scan, so the routine declines, fail-closed.
      check not w.trusted
      check w.errors.named(feCheckOption)

  test "walker version floor >= 374 (RFC-0016 K9c-g)":
    check parseInt(symexWalkerVersion) >= 374
