## RFC-0016 W4 (SND-13, the order rule): a template whose effect on the
## check-option stack depends on which `when` branch Nim compiles
## (`tsymex_0016_w4_order_f`). It lives in a module of its own, as
## `s0016_w4_order_pairs` does: the order rule (`expHiddenPushBefore`) is
## what must read a push whose text is in another module.

template pushOffWhen*() =
  ## Exactly one branch is compiled. The taken one (the symbol is defined
  ## nowhere) pushes and nothing takes it back; the other pops. Read as a
  ## sequence of both branches the text would look balanced (a push, then a
  ## pop); each branch on its own is not, and no one effect is the template's.
  when not defined(nelliW4WhenTakesPop):
    {.push rangeChecks: off.}
  else:
    {.pop.}
