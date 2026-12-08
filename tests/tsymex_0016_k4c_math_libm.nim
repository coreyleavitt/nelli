## RFC-0016 K4c (section 8.1), PRC-09: every routine of `std/math`'s pushed
## `checks: off` region (math.nim:157-1116) has a row of the stdlib-body axis.
##
##   * the integer routines are walked by body and carry their check-option
##     delta; each is pinned exact, and the delta both ways where it matters
##     (the user's `x - 1` raises in a checks-on build, the stdlib body is
##     unchecked and halts on the undefined overflow);
##   * `divmod` is lowered by name (RFC-0016 PRC-41, `tsymex_0016_prc_libm1`);
##   * `ceilDiv` is lowered by name: exact inside its precondition; outside it
##     the asserts run or not by the options of its first instantiation, which
##     the walker cannot see, so such a path declines `feCheckOption`;
##   * a float-first call is lowered by name, never walked: the modelled
##     routines are pinned exact. Since RFC-0016 PRC-41b part 2 no routine of
##     the region is a declined float row: the libm functions and their
##     reciprocal compositions are modelled rows.
##
## Split (RFC-0016 INT-51) into three files so each compiles inside the CI
## ceiling: `tsymex_0016_k4c_math_int` (the integer routines and `ceilDiv`),
## `tsymex_0016_k4c_math_float` (the modelled float routines, the allowlisted
## float rows and the names std/math lacks) and `tsymex_0016_k4c_math_libm`
## (the libm rows, declined until PRC-41b part 2 and modelled since). Every pin of the one file is in exactly one of
## them.
import std/[unittest, math]
import nelli/symex
import nelli/smt/errorkind
import nelli/smt/admission
import nelli/smt/stdlib_rows
import ./s8cu_helpers

template modelledRow(name: string; nargs: int) =
  test "math." & name:
    check stdlibAxis.hasRow("math." & name)
    check admitFloatCall(name, nargs).admitted

suite "K4c PRC-09: every libm routine is a modelled row":
  # PRC-41b part 2: every libm function is exact at its C Annex F points, the
  # rest a free value confirmed natively (`tsymex_0016_prc41_libm_exp`,
  # `tsymex_0016_prc41_libm_unary`, `tsymex_0016_prc41_libm_binary`).
  for (name, n) in [("exp", 1), ("ln", 1), ("log10", 1), ("log2", 1),
                    ("cbrt", 1), ("sin", 1), ("cos", 1), ("tan", 1),
                    ("sinh", 1), ("cosh", 1), ("tanh", 1), ("arcsin", 1),
                    ("arccos", 1), ("arctan", 1), ("arcsinh", 1),
                    ("arccosh", 1), ("arctanh", 1), ("erf", 1), ("erfc", 1),
                    ("gamma", 1), ("lgamma", 1), ("arctan2", 2),
                    ("hypot", 2), ("pow", 2)]:
    modelledRow(name, n)

suite "K4c PRC-09: every reciprocal or composition is a modelled row":
  # PRC-41b part 2: lowered as std/math's body around the modelled parts
  # (`libmComposed`; `tsymex_0016_prc41_libm_binary`).
  for (name, n) in [("log", 2), ("cot", 1), ("sec", 1), ("csc", 1),
                    ("coth", 1), ("sech", 1), ("csch", 1), ("arccot", 1),
                    ("arcsec", 1), ("arccsc", 1), ("arccoth", 1),
                    ("arcsech", 1), ("arccsch", 1)]:
    modelledRow(name, n)
