## RFC-0016 CR4-H1 (round 3 review). The helpers `s0016_int6u_latelib`'s
## template binds late; the push is here, the template that uses it is not.
template hookOnZ*() =
  {.push rangeChecks: off.}
template hookOffZ*() =
  {.pop.}
