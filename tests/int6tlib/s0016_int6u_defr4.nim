## RFC-0016 CR4-H1 (round 4 review, R4A-1). W of the transitive shape: a
## template that defines the pushing template where it is instantiated. The
## test never imports this module: `s0016_int6u_transb` reaches it.
template defPushR4*() =
  template pushyR4*(body: untyped) =
    {.push rangeChecks: off.}
    body
    {.pop.}
