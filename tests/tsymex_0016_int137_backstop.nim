## RFC-0016 INT-137. The two last-resort backstops of `runSymexCaught`,
## `weInternalWalkerFault` (the catch-all for an unanticipated exception) and
## `ekZ3Error` (the `Z3Error` arm), are reached by no correct program, so the
## fault is injected: `-d:nelliFaultInject` (this file's `.nim.cfg`) compiles a
## seam into `runSymexCaught`'s own `try`, driven by `injectedBackstopFault`, and
## absent from every build without the define. `pinBackstop` runs a SUT
## through `symexFind` with the fault asked for and records the `errorkind`
## decline the universe join reads.
import std/unittest
import nelli/symex
import nelli/smt/admission
import ./s8cu_helpers

proc sut(a: int) =
  symexAssume(a > 0)
  if a == 3: symexTarget("hit")

suite "INT-137: the walker backstops":
  test "an injected stray exception is a classified walker fault":
    pinBackstop(sut, weInternalWalkerFault)
  test "an injected Z3 error is a classified ekZ3Error":
    pinBackstop(sut, ekZ3Error)
  test "the seam injects nothing without a request":
    injectedBackstopFault = bfNone
    let r = pinFind(sut, tLabel("hit"))
    check r.status == sxSat
    check not r.errors.named(weInternalWalkerFault)
    check not r.errors.named(ekZ3Error)
  test "RED: a kind that is no backstop is refused":
    expect PinFailure:
      pinBackstop(sut, feUnsupportedOp)
    expect PinFailure:
      pinBackstop(sut, beSolverUndef)
  test "RED: with the injection off the pin fails":
    expect PinFailure:
      pinBackstop(sut, weInternalWalkerFault, inject = false)
    expect PinFailure:
      pinBackstop(sut, ekZ3Error, inject = false)
  test "the request is restored after a pin":
    injectedBackstopFault = bfNone
    pinBackstop(sut, ekZ3Error)
    check injectedBackstopFault == bfNone
    pinBackstop(sut, weInternalWalkerFault)
    check injectedBackstopFault == bfNone
