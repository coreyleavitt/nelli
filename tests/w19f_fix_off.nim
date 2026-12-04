## RFC-0016 W-19f fixture: the first instantiation, under `assertions: off`,
## of the Deque iterators over `Deque[int16]`, CountTable `[]=`, `smallest`
## and `largest` of `CountTable[int16]`, and the `OrderedTable[int16, int16]`
## `keys` iterator. Every later use of the same arguments shares the
## instance, so the importer's calls have no length or count assert.
import std/[deques, tables]

{.push assertions: off.}
proc quietDeque*(d: var Deque[int16]): int =
  for x in d.items: inc result
  for i, x in d.pairs: inc result
  for x in d.mitems: inc result
proc quietCount*(t: var CountTable[int16]): int =
  t[1] = 1
  result = t.smallest.val + t.largest.val
proc quietOrdKeys*(t: OrderedTable[int16, int16]): int =
  for k in t.keys: inc result
{.pop.}
