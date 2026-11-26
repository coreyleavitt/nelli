## RFC-0016 CR4-H1 (round 4 review, R4A-3 / R4B-2). The template-defining
## templates the macros of `s0016_int6u_mac` reach by three roads. The test
## never imports this module.
template defPushQ*() =
  template pushyQ*(body: untyped) =
    {.push rangeChecks: off.}
    body
    {.pop.}
template defPushN*() =
  template pushyN*(body: untyped) =
    {.push rangeChecks: off.}
    body
    {.pop.}
template defPushS*() =
  template pushyS*(body: untyped) =
    {.push rangeChecks: off.}
    body
    {.pop.}
