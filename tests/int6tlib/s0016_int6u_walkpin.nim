## RFC-0016 W4: a decline pin of the scan fallback, branched on the
## resolver's own switch (`check_options.compilerCheckOptions`). Without
## `macros.getCheckOptions` the text scan cannot place the routine and
## declines it (`pinDecline`, `needle` naming why); with it the compiler
## records the routine's options wherever the pragma that set them stands,
## and the routine is walked and trusted to the verdict the native run shows
## (`want` at `tgt`). A pin that asserts a decline on both toolchains is a
## soundness pin and stays `pinDecline`.
import std/unittest
import nelli
import nelli/symex
import nelli/smt/check_options
import nelli/smt/errorkind
import ../s8cu_helpers
export compilerCheckOptions

template pinDeclineOrWalk*(fn: untyped; key: CellKey; kind: SymexErrorKind;
                           why: string; tgt: SymexTarget;
                           want: SymexStatusKind) =
  ## (`why` is the needle; a parameter named `needle` would be substituted
  ## into the named argument below.)
  when compilerCheckOptions:
    let r = pinFind(fn, tgt)
    checkpoint show(r.errors)
    check r.status == want
    check r.trusted
  else:
    pinDecline(fn, key, kind, needle = why)
