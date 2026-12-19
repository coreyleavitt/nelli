## RFC-0016 K9d-int1. `SymexResult.entryApply` OWNS the carried entry values
## it applies. A `symexFind` expanded at module top level (every `unittest`
## body is one) binds the extended witness in a block-scoped `let`, which is a
## global there: a closure built over it names it directly (Nim lifts no
## environment for a global), and the block's exit runs its destructor, so an
## `apply` that ran after the block read a freed string payload. The `pinFind`
## judge is exactly that shape: the result is copied into a closure that runs
## the witness natively, well after the block, once other allocations have
## taken the freed block back. The closures are now built inside a proc that
## takes the witness by value, so they hold their own copy for as long as any
## copy of the result does.
##
## The global is a plain-field-free variant whose active arm is a string: the
## whole carried value is one heap payload, so a stale read is the arm's bytes
## overwritten, not a wrong discriminator.
import std/[unittest, strutils]
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/types
from ./s8cu_helpers import pinFind

type
  LK = enum lkA, lkB
  LS = object
    case kind: LK
    of lkA: a: int
    of lkB: b: string

var gL: LS

proc lifetimeSut(k: int) =
  if gL.kind == lkB and gL.b == "zz" and k == 3:
    symexTarget("k9l")

proc churn() =
  ## Takes every freed small block back from the allocator and overwrites it,
  ## so a payload the result does not own is no longer its bytes.
  var junk: seq[string]
  for i in 0 ..< 4096:
    var s = newString(1 + i mod 32)
    for j in 0 ..< s.len: s[j] = '#'
    junk.add s

proc applyLater[T](r: SymexResult[T]): proc (): LS =
  ## The judge's shape: a COPY of the result held by a closure, which applies
  ## the witness when it is called and puts the global back.
  let held = r
  result = proc (): LS =
    if held.entryApply.apply != nil: held.entryApply.apply()
    result = gL
    if held.entryApply.restore != nil: held.entryApply.restore()

suite "K9d-int1: entryApply owns the carried entry values":
  test "a plain-field-free variant global applies from a closure after the result is copied":
    gL = LS(kind: lkA, a: 0)   # the host holds the other arm
    # `pinFind` returns the walker's result as `symexFind` does, and runs
    # the same SUT natively under the witness's entry values (the census's
    # native pin); the copied-closure shape below is unchanged.
    let r = pinFind(lifetimeSut, tLabel("k9l"))
    checkpoint $r.status & " " & $r.soundness.replay
    check r.status == sxSat
    check r.entryApply.apply != nil
    let run = applyLater(r)
    churn()
    let seen = run()
    check seen.kind == lkB
    check seen.b == "zz"
    # restored to what the host held
    check gL.kind == lkA
    check gL.a == 0
    # and again: `restore` wrote the saved value back into storage the
    # closures own, so a second application reads the same witness
    churn()
    let again = run()
    check again.kind == lkB
    check again.b == "zz"

suite "K9d-int1":
  test "walker floor":
    check parseInt(symexWalkerVersion) >= 984
