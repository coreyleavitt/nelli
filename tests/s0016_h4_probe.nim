## RFC-0016 WIN-H4 stack-frame probe. The shape of a pin suite: many `pinExact`
## and `pinFind` sites in ONE module top level, so every site's expansion
## shares the frame of `NimMainModule`. Built and run by
## `tsymex_0016_winh4_frame` under a reduced stack; not a test itself.
import nelli/symex
import s8cu_helpers

proc sut(k: int) =
  if k == 3: symexTarget("hit")

proc dead(k: int) =
  if k == 3 and k == 4: symexTarget("hit")

let probeCell = cellKey(faGeneric, "winh4/probe")

template site() =
  block:
    if pinFind(sut, tLabel("hit")).status != sxSat: quit("find not sat", 2)
    if pinFind(dead, tLabel("hit")).status != sxUnsat: quit("find not unsat", 3)
    if pinExact(sut, probeCell).status != sxSat: quit("exact not sat", 4)
    if pinExact(dead, probeCell).status != sxUnsat: quit("exact not unsat", 5)
site(); site(); site(); site()
site(); site(); site(); site()
echo "ok"
