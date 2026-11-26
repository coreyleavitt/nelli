## RFC-0016 CR4-H1 (round 5). The template-defining template the macro
## pragma of `s0016_int6u_pragmac` reaches by a bound symbol. The test never
## imports this module.
template defPushPrag*() =
  template pushyPragTop*(body: untyped) =
    {.push rangeChecks: off.}
    body
    {.pop.}
