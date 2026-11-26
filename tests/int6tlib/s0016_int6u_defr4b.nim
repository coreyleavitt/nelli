## RFC-0016 CR4-H1 (round 4 review, R4A-2). The template-defining template a
## module-level call's block calls (`wrapBlk: defPushB()` in
## `s0016_int6u_blk`). The test never imports this module.
template defPushB*() =
  template pushyBC*(body: untyped) =
    {.push rangeChecks: off.}
    body
    {.pop.}
