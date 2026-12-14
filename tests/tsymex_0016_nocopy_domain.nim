## RFC-0016 -- the helpers' domain code does not copy a value whose type
## cannot be copied. A copy of one is a compile error on the C backend for a
## type with an `=copy {.error.}` hook, and on the C++ backend for any type
## holding a `std::atomic` (which the C backend copies silently; the N42 suite
## hit it through `thinDomain`). This pins the first on both backends, so the
## c leg sees the class. The engine's own result types copy a witness
## (`find_emit`'s `diagSeq`), so a non-copyable parameter is exercised here at
## the domain generator, not through `symexFind`.
import std/unittest
import ./s8cu_helpers

type
  NoCopy = object
    x: int
    y: bool

proc `=copy`(a: var NoCopy; b: NoCopy) {.error.}

suite "domain code over a type that cannot be copied":
  test "domPut moves its argument into the sequence":
    var s: seq[NoCopy]
    domPut(s, NoCopy(x: 5, y: true))
    check s.len == 1
    check s[0].x == 5

  test "thinDomain keeps the extremes and the middle of a wide domain":
    var d: Domain[NoCopy]
    for i in 0 ..< 20:
      domPut(d.values, NoCopy(x: i, y: false))
    thinDomain(d)
    check d.values.len == 9
    check d.values[0].x == 0
    check d.values[4].x == 10
    check d.values[8].x == 19
    check not d.exhaustive

  test "the generated boundary domain of the type is built":
    let d = boundaryOf(NoCopy)
    check d.values.len > 0
