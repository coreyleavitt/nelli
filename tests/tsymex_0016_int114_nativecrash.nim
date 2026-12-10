## RFC-0016 INT-114 -- the harness runs a pin's native side in a child process.
##
## The harness checks every walker verdict against the native program. Run in
## the suite's own process, a native program that crashes (a write into a
## string literal's read-only storage is a SIGSEGV), aborts (`quit`) or never
## returns takes the whole suite with it, which read as a broken test, not as a
## wrong verdict. Each is now an outcome the pin classifies and compares with
## the walker's verdict (`s0016_nativechild`): the pin fails, naming the
## signal, exit code or hang and the input, and the suite survives.
##
## Planted claims (as `tsymex_0016_k9a_pins` plants them) stand for a walker
## verdict over a program that crashes: at this checkout the walker declines
## `inc(s[0])` on a string (`feUnsupportedOp`), so no real verdict reaches the
## pin, which is what a regression of that decline would hand it.
import std/[unittest, os, options, strutils, sets]
import nelli
import nelli/symex
import ./s8cu_helpers

let pinTmp = getTempDir() / ("int114_nativecrash_" & $getCurrentProcessId())
if not nativeChildActive():
  createDir(pinTmp)
putEnv("NELLI_PIN_DIR", pinTmp)

template failsWith(body: untyped; parts: varargs[string]): untyped =
  ## The pin must fail, and for the reason named.
  var msg = ""
  try: body
  except PinFailure as e: msg = e.msg
  check msg.len > 0
  for part in parts: check part in msg

proc ignore[T](x: T) = discard

type W = tuple[k: int]
let settled = Soundness(replay: rsNotNeeded)
let claimUnsat = SymexResult[W](status: sxUnsat, soundness: settled)
let claimSat1 = SymexResult[W](status: sxSat, witness: (k: 1), soundness: settled)
let claimSat7 = SymexResult[W](status: sxSat, witness: (k: 7), soundness: settled)

proc literalWrite(k: int) =
  var s = "ab"
  inc(s[0])
  if k == 1: symexTarget("hit")

proc literalWriteUnreached(k: int) =
  var s = "ab"
  if k == 1:
    inc(s[0])
  if k > 5 and k < 3: symexTarget("hit")

proc quitsOnSeven(k: int) =
  if k == 7: quit(3)
  if k > 5 and k < 3: symexTarget("hit")

proc spinsOnSeven(k: int) =
  if k == 7:
    while true: sleep(50)
  if k > 5 and k < 3: symexTarget("hit")

proc quitsAfterTarget(k: int) =
  if k == 7:
    symexTarget("hit")
    quit(0)

proc clean(k: int) =
  if k == 7: symexTarget("hit")

proc cleanNever(k: int) =
  if k > 5 and k < 3: symexTarget("hit")

var survivors = 0

suite "INT-114 native crash isolation":
  test "RED: a witness that writes a string literal is a finding, not a dead suite":
    let key = cellKey(faGeneric, "int114/literal-sat")
    failsWith(ignore(pinExactOn(literalWrite, claimSat1, key)),
              "ends the process natively",
              "SIGSEGV", "signal 11", "before the target", "(k: 1)")
    inc survivors

  test "RED: a domain value that crashes an unsat pin is a finding":
    let key = cellKey(faGeneric, "int114/literal-unsat")
    failsWith(ignore(pinExactOn(literalWriteUnreached, claimUnsat, key,
                                domain = exhaustive([0, 1, 2]))),
              "sxUnsat", "natively ends the process", "SIGSEGV", "input (1)")
    inc survivors

  test "RED: quit reached by a domain value is classified by its exit code":
    let key = cellKey(faGeneric, "int114/quit")
    failsWith(ignore(pinExactOn(quitsOnSeven, claimUnsat, key,
                                domain = exhaustive([0, 3, 7, 9]))),
              "natively ends the process", "exit code 3", "input (7)")
    inc survivors

  test "RED: a hang is killed after the bound and classified":
    let key = cellKey(faGeneric, "int114/hang")
    let was = nativeBoundMs
    nativeBoundMs = 1500
    try:
      failsWith(ignore(pinExactOn(spinsOnSeven, claimUnsat, key,
                                  domain = exhaustive([0, 7]))),
                "natively ends the process", "no progress for 1500 ms", "input (7)")
    finally:
      nativeBoundMs = was
    inc survivors

  test "a witness that hits the target and then ends the process is unsafe, and is replayed":
    let key = cellKey(faGeneric, "int114/unsafe-hit")
    let unsafe = SymexResult[W](status: sxSat, witness: (k: 7),
      soundness: Soundness(replay: rsNotNeeded, witnessUnsafe: true))
    discard pinExactOn(quitsAfterTarget, unsafe, key)
    # the same witness without the walker's mark is a finding
    failsWith(ignore(pinExactOn(quitsAfterTarget, claimSat7, key)),
              "after hitting the target", "witnessUnsafe", "exit code 0")
    inc survivors

  test "control: a program that returns is judged as before":
    discard pinExactOn(clean, claimSat7, cellKey(faGeneric, "int114/clean-sat"))
    discard pinExactOn(cleanNever, claimUnsat,
                       cellKey(faGeneric, "int114/clean-unsat"),
                       domain = exhaustive([0, 3, 7, 9]))
    inc survivors

  test "the suite ran every test above":
    check survivors == 6
