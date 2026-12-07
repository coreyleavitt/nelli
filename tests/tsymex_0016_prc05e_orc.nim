## RFC-0016 PRC-05e under `--mm:orc` (`tsymex_0016_prc05e_orc.nim.cfg`): the
## cases are `s0016_prc05e_cases`'s, shared with the other memory manager.
include ./s0016_prc05e_cases

doAssert compileOption("mm", "orc")
prc05eSuite("orc")
