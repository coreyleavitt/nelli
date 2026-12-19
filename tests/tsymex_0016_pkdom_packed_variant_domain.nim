## The generated native domain of a `{.packed.}` variant object (the domain
## `pinFind` builds for a formal of that type) is built without corrupting
## the heap, and holds one value per discriminator arm.
import std/[unittest, strutils]
import ./s8cu_helpers

type
  K = enum kA, kB, kC
  Pk {.packed.} = object
    case k: K
    of kA: i: uint32
    of kB:
      b: uint8
      c: uint32
    of kC: discard

# The child form of the runtime-defect pin below: the plain reproducer, no
# nelli code. Growing a `seq` of a `{.packed.}` variant corrupts the heap.
crashForms:
  case crashForm()
  of "packedSeqGrowth":
    var s: seq[Pk]
    for i in 0 ..< 1280: system.setLen(s, s.len + 1)
  else: discard

suite "PKDOM: the domain of a packed variant":
  test "boundaryOf(Pk) builds, with every arm":
    for round in 0 ..< 200:
      let d = boundaryOf(Pk)
      var seen: array[K, bool]
      for v in d.values: seen[v.k] = true
      check seen[kA] and seen[kB] and seen[kC]
      var junk: seq[string]          # churn the allocator after the build
      for i in 0 ..< 64: junk.add newString(40 + i)

  test "packed variant seq growth corrupts the heap (Nim runtime defect, toolchain)":
    # The reason `boundaryOf` builds every object domain at its final size.
    # This pins the defect itself: when it passes the toolchain is fixed, so
    # this assertion goes red, and the pin is flipped (and `domFlatten` may
    # go back to growing).
    let (rc, output, timedOut) = runCrashForm("packedSeqGrowth")
    check not timedOut
    check rc != 0 and "NELLI_CRASH_FORM_RETURNED" notin output
    if rc == 0:
      checkpoint "the Nim runtime defect (growing a seq of a packed variant " &
        "corrupts the heap) no longer reproduces: the toolchain is fixed; " &
        "flip this pin and revisit domFlatten"
