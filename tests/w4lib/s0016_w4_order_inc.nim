## RFC-0016 W4 (the order rule, `tsymex_0016_w4_order_h`): an included file
## whose statements stand before and after the including module's first
## opening entry (the `const` calling `mkConst`, a macro). Nim sems an
## include's statements inline and in order: each takes an ordinal of its
## own, so `incHelper(0)` (a name no text defines, closed before the opening
## entry) is no opener and `incR` is read. Expects `R` and `symexTarget`.

proc incHelper(x: int) = discard
incHelper(0)
proc incR(v: int) =
  if int(R(v)) == 3: symexTarget("hit")
const incK = mkConst()
