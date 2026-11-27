## RFC-0016 W4 round 11 (the order rule's liveness, `tsymex_0016_w4_order_h`):
## a macro whose expansion the scan does not read. Called in a `const`, it
## opens the calling module's scope from that statement on (a name no text
## defines may be its product) without being an order opener (a section's
## names are expression positions). And a user template named by a C/C++
## codegen keyword, `new`, which the compiler expands as a pragma: in a module
## of its own, as `s0016_w4_order_pairs` (the scan reads a push in a
## template's text as a possible state of its own module's positions).

import std/macros

macro mkConst*(): untyped =
  ## A literal: its expansion is unread to the scan all the same.
  newLit(1)

template new*(prc: untyped) =
  ## Used as a pragma (`proc g() {.new.}`): `whichPragma` maps the codegen
  ## keyword to `wInvalid`, so the compiler expands it. It pushes and leaves
  ## the push to the caller.
  {.push rangeChecks: off.}
  prc
