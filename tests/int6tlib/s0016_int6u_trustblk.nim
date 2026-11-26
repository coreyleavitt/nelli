## RFC-0016 CR4-H1 round 9. A template whose body runs a `test` block that no
## text of this module defines: the name binds where the template is
## instantiated (`tsymex_0016_int6u_hostpush_shadow`, whose own `test`
## pushes). In a module of its own so that the scan's lookup in the
## template's module finds nothing and the lookup in the root decides.

type RT = range[0 .. 10]

template cTrusted*(name: untyped) =
  proc name(w: int): int = int(RT(w))
  test(astToStr(name), 0):
    discard
