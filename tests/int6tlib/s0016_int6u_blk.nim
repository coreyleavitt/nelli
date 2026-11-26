## RFC-0016 CR4-H1 (round 4 review, R4A-2). Definitions inside the block of a
## module-level template call: the block is placed at the module's level, so
## `pushyB` is this module's export, and the call in the second block defines
## `pushyBC` here too. Neither is in a module-level definition's position.
import ./s0016_int6u_defr4b
template wrapBlk*(body: untyped) = body
wrapBlk:
  template pushyB*(body: untyped) =
    {.push rangeChecks: off.}
    body
    {.pop.}
wrapBlk:
  defPushB()
