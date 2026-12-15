## RFC-0016 slice 114x: nim-z3's `mkInt` is exact for every `int`.
## `mkInt(n)` used to narrow with `cint(n)`: a `RangeDefect` for any value
## outside int32 (a silent truncation with checks off). Many nelli sites pass
## a non-literal `int` to it; the lowering of `x shr k` is one a user program
## reaches directly (`mkInt(1'i64 shl k)`, k up to 62). The library now builds
## the literal through `Z3_mk_int64`.

import std/unittest
import z3
import nelli/symex
import nelli/smt/runtime
from nelli/smt/heap_model import mkZ3IntLit
import ./s8cu_helpers

proc sutShr40(s: string) =
  if (s.find('a') shr 40) < 0 and s.len > 2:
    symexTarget("x114_shr40")

proc sutShr62(s: string) =
  if (s.find('a') shr 62) < 0 and s.len > 2:
    symexTarget("x114_shr62")

suite "114x: mkInt past int32":
  test "a literal shr by 40 on an unstamped Int is lowered, not a RangeDefect":
    let r = pinFind(sutShr40, tLabel("x114_shr40"))
    check r.status == sxSat
    if r.status == sxSat:
      check (r.witness[0].find('a') shr 40) < 0 and r.witness[0].len > 2

  test "a literal shr by 62 (divisor 2^62) is lowered exactly":
    let r = pinFind(sutShr62, tLabel("x114_shr62"))
    check r.status == sxSat
    if r.status == sxSat:
      check (r.witness[0].find('a') shr 62) < 0 and r.witness[0].len > 2

  test "mkInt agrees with mkBigInt at and past the int32 and int64 edges":
    let ctx = newContext()
    for v in [int64(high(int32)) + 1, int64(low(int32)) - 1,
              high(int64), low(int64)]:
      let s = newSolver()
      s.add mkInt(int(v)) != mkBigInt($v)
      check s.check() == zsUnsat

  test "mkZ3IntLit and mkInt build the same literal":
    let ctx = newContext()
    for v in [0'i64, -1, int64(high(int32)) + 1, high(int64), low(int64)]:
      let s = newSolver()
      s.add mkZ3IntLit(v) != mkInt(int(v))
      check s.check() == zsUnsat
