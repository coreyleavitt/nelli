## RFC-0016 PRC-41b. `guardLiteral` simplifies a guard with every abstraction
## site of non-ground operands replaced by a fresh constant: a free `fmod`
## circuit is not rewritten (58 s on Z3 4.13.4 for `signbit(a mod b)`), and a
## circuit over numerals is still simplified in full, so a ground guard folds
## to the literal it always did.
import std/unittest
import z3
import nelli/smt/types
import nelli/smt/walk_types
import nelli/smt/walk_state
import nelli/smt/lower_expr
import nelli/smt/runtime_floats

suite "PRC-41b: guardLiteral over fmod circuits":
  test "a ground fmod circuit still folds to its literal":
    let ctx = newContext()
    let a = mkFp[11, 53](1e22)
    let b = mkFp[11, 53](7.0)
    let m = fmodBits(a, b)
    check guardLiteral(m == mkFp[11, 53](4.0)) == glTrue
    check guardLiteral(m == mkFp[11, 53](3.0)) == glFalse

  test "a free fmod circuit is left open":
    let ctx = newContext()
    let x = mkFpVar[11, 53]("nsg_x")
    let y = mkFpVar[11, 53]("nsg_y")
    let m = fmodBits(x, y)
    check guardLiteral(m == mkFp[11, 53](4.0)) == glOpen
    # one numeral operand and one free: not ground, so open
    check guardLiteral(fmodBits(mkFp[11, 53](1e22), y) == mkFp[11, 53](4.0)) ==
      glOpen
