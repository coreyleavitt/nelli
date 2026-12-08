## RFC-0016 PRC-05e under `--mm:arc` (`tsymex_0016_prc05e_arc.nim.cfg`): the
## cases are `s0016_prc05e_cases`'s, shared with the other memory manager.
include ./s0016_prc05e_cases

doAssert compileOption("mm", "arc")
prc05eSuite("arc")
