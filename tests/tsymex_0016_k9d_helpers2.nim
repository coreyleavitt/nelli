## RFC-0016 K9d-helpers2: `pinFind` builds an input domain for a set whose
## element is an enum subrange (`set[range[a..b]]`).
import std/unittest
import nelli/symex
from ./s8cu_helpers import pinFind

type
  E4 = enum e0, e1, e2, e3
  SE = range[e1 .. e2]

proc takesSubSet(s: set[SE]) =
  if e2 in s and e1 notin s: symexTarget("h2_sub_set")

suite "K9d-helpers2: set over an enum subrange":
  test "pinFind replays a witness for a set[range[a..b]] parameter":
    let r = pinFind(takesSubSet, tLabel("h2_sub_set"))
    check r.status == sxSat
