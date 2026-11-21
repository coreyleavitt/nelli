## RFC-0016 CR4-H1 (round 3 review). W of the three-module shape: a template
## that defines the pushing template where it is instantiated.
template defInjHelpers*() =
  template pushyInj*(body: untyped) =
    {.push rangeChecks: off.}
    body
    {.pop.}
