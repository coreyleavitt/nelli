## RFC-0016 INT-124: the refuting twin of `tsymex_0016_prc42h_orddollar`'s
## "parameter tables stay undecided". Two parameter OrderedTables have no
## known insertion order, so `a == b and a != b` (a refutation) is a decline,
## `sxUnknown` naming `feTableIterOrder`, never an `sxUnsat`. The query is
## about 240 s of walk on its own (no solver query in it; the same at
## 900cbf7f, where the pin was written), which is why it lives in a file of
## its own: with the suite's other tests it took the file past the 900 s
## bound in a loaded sweep. Its sat twin `e8s` stays in the parent suite.
import std/[unittest, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

proc e8(a, b: OrderedTable[int, int]) =
  if a == b and a != b and a.len == 2: symexTarget("hit")

suite "PRC-42h dollar: `==` of parameter tables is undecided":
  test "a refutation over parameter tables is a named decline":
    let q = symexFind(e8, tLabel("hit"))
    check q.status == sxUnknown
    check q.errors.named(feTableIterOrder)
    check not q.trusted
