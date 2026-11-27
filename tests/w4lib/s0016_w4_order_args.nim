## RFC-0016 W4 round 11 (F1, the order rule): templates that expand an
## argument, or a parameter's default, other than once
## (`tsymex_0016_w4_order_g`). The composed stack effect
## (`check_options.expEffect`, now `expEvents` read by `expFold`) applied a helper's effect once per place its
## name is written; a template may expand its `untyped` argument twice, or
## never, so `twice(pushOffP())` followed by one pop reads balanced while one
## frame stays pushed. In a module of their own, as `s0016_w4_order_pairs`.

import ./s0016_w4_order_pairs

template twice*(b: untyped) =
  ## Expands its argument twice.
  b
  b

template drop*(b: untyped) =
  ## Expands its argument never.
  discard

template relay*(b: untyped) =
  ## Hands its argument on to `twice`: two levels.
  twice(b)

template twiceDefault*(b: untyped = pushOffP()) =
  ## Expands its parameter, defaulted to a push, twice.
  b
  b

template noop*() = discard

template twiceOff*() =
  ## Two pushes, one pop: one frame stays pushed.
  twice(pushOffP())
  popP()

template dropPop*() =
  ## One push, no pop: the pop is never expanded.
  pushOffP()
  drop(popP())

template relayOff*() =
  ## Through two levels: two pushes, one pop.
  relay(pushOffP())
  popP()

template defaultOff*() =
  ## A default value expanded twice: two pushes, one pop.
  twiceDefault()
  popP()

template blockOff*() =
  ## A written push in a block argument expanded twice, one written pop.
  twice:
    {.push rangeChecks: off.}
  {.pop.}

template twiceNoop*() =
  ## Control: an argument whose expansion touches no option, twice.
  twice(noop())

template twicePair*() =
  ## Control: a balanced pair (a push and its pop) expanded twice.
  twice:
    pairOff:
      discard
