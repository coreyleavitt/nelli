## RFC-0016 W-19d fixture: a helper module that instantiates `mitems`, `mpairs`
## and a Table iterator under `assertions: off`, and is imported by the SUT
## module (which has no push). An iterator's instance takes the options of its
## first instantiation, and this module is compiled before its importer.
import std/tables

{.push assertions: off.}
proc quietMitems*(s: var seq[int16]) =
  for x in s.mitems:
    discard x
proc quietMpairs*(s: var seq[int8]) =
  for i, x in s.mpairs:
    discard x
proc quietKeys*(t: Table[int16, int16]): int =
  for k in t.keys:
    inc result
{.pop.}
