## RFC-0016 CR4-H1 (round 3 review). A pushing template used as a value.
template hookOnE*(): int =
  {.push rangeChecks: off.}
  0
template hookOffE*() =
  {.pop.}
