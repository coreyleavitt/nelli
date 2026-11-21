## RFC-0016 CR4-H1 (round 3 review). A template that defines a template: the
## pushing one is in no module-level definition's position.
template defHelpers*() =
  template pushyT*(body: untyped) =
    {.push rangeChecks: off.}
    body
    {.pop.}
