## RFC-0016 CR4-H1 (round 3 review). A chain of 10 templates that push nothing
## (capA0 .. capA9; the last declares the routine `name`) and an 8-template
## chain whose last calls capA0 (capB0 .. capB7): capA0 read from capB0 is 9
## levels in, past the read depth, so that read declines; capA0 read directly
## is 10 levels deep and is read, clean.
template capA0*(name, body: untyped) {.dirty.} =
  capA1(name, body)
template capA1*(name, body: untyped) {.dirty.} =
  capA2(name, body)
template capA2*(name, body: untyped) {.dirty.} =
  capA3(name, body)
template capA3*(name, body: untyped) {.dirty.} =
  capA4(name, body)
template capA4*(name, body: untyped) {.dirty.} =
  capA5(name, body)
template capA5*(name, body: untyped) {.dirty.} =
  capA6(name, body)
template capA6*(name, body: untyped) {.dirty.} =
  capA7(name, body)
template capA7*(name, body: untyped) {.dirty.} =
  capA8(name, body)
template capA8*(name, body: untyped) {.dirty.} =
  capA9(name, body)
template capA9*(name, body: untyped) {.dirty.} =
  proc name(a: int) =
    var acc = 0
    body
    if acc == a: symexTarget("hit")
template capB0*(name, body: untyped) {.dirty.} =
  capB1(name, body)
template capB1*(name, body: untyped) {.dirty.} =
  capB2(name, body)
template capB2*(name, body: untyped) {.dirty.} =
  capB3(name, body)
template capB3*(name, body: untyped) {.dirty.} =
  capB4(name, body)
template capB4*(name, body: untyped) {.dirty.} =
  capB5(name, body)
template capB5*(name, body: untyped) {.dirty.} =
  capB6(name, body)
template capB6*(name, body: untyped) {.dirty.} =
  capB7(name, body)
template capB7*(name, body: untyped) {.dirty.} =
  capA0(name, body)
