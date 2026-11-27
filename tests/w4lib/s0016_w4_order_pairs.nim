## RFC-0016 W4 (SND-13, the order rule): templates whose effect on the
## check-option stack is COMPOSED of their helpers' texts
## (`tsymex_0016_w4_order_d`, `_e`). They live in a module of their own: the
## check scan reads a push in a template's text as a possible state of its
## own module's positions, and the order rule (`expHiddenPushBefore`) is what
## must read a push whose text is in another module.

import std/macros

template pushOffP*() =
  ## A helper's push, no pop of its own text.
  {.push rangeChecks: off.}

template popP*() =
  ## A helper's pop, of whatever frame is in force.
  {.pop.}

template pairOff*(body: untyped) =
  ## Balanced by composition: the push is one helper's text, the pop another's.
  pushOffP()
  body
  popP()

template pushOnly*() =
  ## Unbalanced by composition: a helper's push, and nothing takes it back.
  pushOffP()

template popThenPush*() =
  ## Net zero and NOT balanced: it takes the caller's frame, then leaves one
  ## of its own in force.
  popP()
  pushOffP()
