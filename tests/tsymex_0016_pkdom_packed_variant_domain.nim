## The generated native domain of a `{.packed.}` variant object (the domain
## `pinFind` builds for a formal of that type) is built without corrupting
## the heap, and holds one value per discriminator arm.
import std/unittest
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

suite "PKDOM: the domain of a packed variant":
  test "boundaryOf(Pk) builds, with every arm":
    for round in 0 ..< 200:
      let d = boundaryOf(Pk)
      var seen: array[K, bool]
      for v in d.values: seen[v.k] = true
      check seen[kA] and seen[kB] and seen[kC]
      var junk: seq[string]          # churn the allocator after the build
      for i in 0 ..< 64: junk.add newString(40 + i)
