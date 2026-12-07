## RFC-0016 PRC-05b under `--mm:arc` (`tsymex_0016_prc05b_arc.nim.cfg`): the
## cases are `s0016_prc05b_cases`'s, shared with the other memory manager.
include ./s0016_prc05b_cases

doAssert compileOption("mm", "arc")
prc05bSuite("arc")
