## RFC-0016 W-19e fixture: a helper module that is the first to instantiate
## `mitems[int16]`, `mpairs[int8]`, `items[uint16]` and a
## `Table[int16, int16]` iterator, under `assertions: off`. An instance takes
## the options open where it is first semchecked and is shared by every later
## use, so the importer's loops over these element types have no length
## assert. Every other element type the suite uses is instantiated first
## with assertions on.
import std/tables

{.push assertions: off.}
proc quietMitems*(s: var seq[int16]) =
  for x in s.mitems:
    discard x
proc quietMpairs*(s: var seq[int8]) =
  for i, x in s.mpairs:
    discard x
proc quietItems*(s: seq[uint16]): int =
  for x in s:
    inc result
proc quietKeys*(t: Table[int16, int16]): int =
  for k in t.keys:
    inc result
{.pop.}
