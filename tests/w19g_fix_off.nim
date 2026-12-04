## RFC-0016 W-19g fixture: the first instantiation, under `assertions: off`,
## of the `OrderedTable[int16, int16]` iterators `keys` and `pairs`, and of
## the `Table[int16, int16]` iterator `keys`. Every
## later use of the same arguments shares the instance, so the importer's
## loops have no length assert.
import std/tables

{.push assertions: off.}
proc quietOrdIters*(t: OrderedTable[int16, int16]): int =
  for k in t.keys: inc result
  for k, v in t.pairs: inc result
proc quietTabKeys*(t: Table[int16, int16]): int =
  for k in t.keys: inc result
{.pop.}
