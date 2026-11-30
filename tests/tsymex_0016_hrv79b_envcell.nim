## RFC-0016 HRV-79b: a captured local written by a closure that runs away
## from the frame that built it, or whose value reaches heap cells.
##
## Nim captures by reference into one heap environment every closure of a
## frame shares, and the environment outlives the frame. The walk keeps each
## such local in an env cell (`capCellName`, threaded as a global), so a
## closure applied in any frame reads and writes the variable as it stands
## (RFC-0005 S8ax). What was still declined was the write-back of a captured
## local whose type reaches heap cells (a `ref`, a seq of them): its value is
## now bound as any call result is, the cells it reaches threading through
## the heap. Every definite verdict is `pinFind`: the compiled run replays
## each sat; each shape has a refuting twin that must be exact `sxUnsat`.
## The last suite's two shapes, declined here, are exact since HRV-79c
## (`tsymex_0016_hrv79c_capture`).
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

type R = ref object
  v: int

proc mkc(): proc (): int =
  var n = 0
  result = proc (): int = (inc n; n)
proc useIt(f: proc (): int): int = f() + f()

# -- counter closure returned from a proc, applied twice
proc c1(a: int) =
  if a > 100 or a < -100: return
  let c = mkc()
  discard c()
  if c() == 2 and a == 7: symexTarget("hit")
proc c1d(a: int) =
  if a > 100 or a < -100: return
  let c = mkc()
  discard c()
  if c() == 3 and a == 7: symexTarget("hit")
# -- two calls build two envs
proc c2(a: int) =
  if a > 100 or a < -100: return
  let x = mkc()
  let y = mkc()
  discard x(); discard x()
  if y() == 1 and x() == 3: symexTarget("hit")
proc c2d(a: int) =
  if a > 100 or a < -100: return
  let x = mkc()
  let y = mkc()
  discard x(); discard x()
  if y() == 3: symexTarget("hit")
# -- applied by a callee away from the builder
proc c3(a: int) =
  if a > 100 or a < -100: return
  let c = mkc()
  if useIt(c) == 3 and c() == 3: symexTarget("hit")
proc c3d(a: int) =
  if a > 100 or a < -100: return
  let c = mkc()
  if useIt(c) == 3 and c() == 2: symexTarget("hit")
# -- two closures sharing one env
proc mk2(a: int): (proc (): int, proc (): int) =
  var n = a
  (proc (): int = (inc n; n), proc (): int = n)
proc s1(a: int) =
  if a > 100 or a < -100: return
  let (inc1, get) = mk2(a)
  discard inc1()
  if get() == a + 1: symexTarget("hit")
proc s1d(a: int) =
  if a > 100 or a < -100: return
  let (inc1, get) = mk2(a)
  discard inc1()
  if get() == a: symexTarget("hit")
# -- a captured seq written through one closure, read through another
proc mk4(a: int): (proc (), proc (): int) =
  var s = @[a]
  (proc () = (s.add a), proc (): int = s.len)
proc s2(a: int) =
  if a > 100 or a < -100: return
  let (f, g) = mk4(a)
  f()
  if g() == 2: symexTarget("hit")
proc s2d(a: int) =
  if a > 100 or a < -100: return
  let (f, g) = mk4(a)
  f()
  if g() == 1: symexTarget("hit")
# -- a per-iteration env in a loop
proc l1(a: int) =
  if a > 100 or a < -100: return
  var f: proc (): int
  for i in 0 ..< 2:
    var n = i + a
    f = proc (): int = (inc n; n)
  if f() == a + 2: symexTarget("hit")
proc l1d(a: int) =
  if a > 100 or a < -100: return
  var f: proc (): int
  for i in 0 ..< 2:
    var n = i + a
    f = proc (): int = (inc n; n)
  if f() == a + 1: symexTarget("hit")

# -- a captured local whose value reaches heap cells (was declined)
proc h1(a: int) =
  if a > 100 or a < -100: return
  var r = R(v: a)
  let f = proc () = r = R(v: r.v + 1)
  f()
  if r.v == a + 1: symexTarget("hit")
proc h1d(a: int) =
  if a > 100 or a < -100: return
  var r = R(v: a)
  let f = proc () = r = R(v: r.v + 1)
  f()
  if r.v == a: symexTarget("hit")
proc mkr(a: int): (proc (), proc (): int) =
  var r = R(v: a)
  (proc () = (r = R(v: r.v + 1)), proc (): int = r.v)
proc h2(a: int) =
  if a > 100 or a < -100: return
  let (f, g) = mkr(a)
  f(); f()
  if g() == a + 2: symexTarget("hit")
proc h2d(a: int) =
  if a > 100 or a < -100: return
  let (f, g) = mkr(a)
  f(); f()
  if g() == a + 1: symexTarget("hit")
proc mkseq(a: int): (proc (), proc (): int) =
  var s: seq[R]
  ((proc () = (s.add R(v: a))), proc (): int = s.len)
proc h3(a: int) =
  if a > 100 or a < -100: return
  let (f, g) = mkseq(a)
  f(); f()
  if g() == 2: symexTarget("hit")
proc h3d(a: int) =
  if a > 100 or a < -100: return
  let (f, g) = mkseq(a)
  f(); f()
  if g() == 1: symexTarget("hit")
proc h4(a: int) =       # an alias taken before keeps the old cell
  if a > 100 or a < -100: return
  var r = R(v: a)
  let keep = r
  let f = proc () = r = R(v: 9)
  f()
  if keep.v == a and r.v == 9: symexTarget("hit")
proc h4d(a: int) =
  if a > 100 or a < -100: return
  var r = R(v: a)
  let keep = r
  let f = proc () = r = R(v: 9)
  f()
  if keep == r: symexTarget("hit")
proc h5(a: int) =       # the new cell is distinct from a later allocation
  if a > 100 or a < -100: return
  var r = R(v: a)
  let f = proc () = r = R(v: 9)
  f()
  let z = R(v: 9)
  if z != r: symexTarget("hit")
proc h5d(a: int) =
  if a > 100 or a < -100: return
  var r = R(v: a)
  let f = proc () = r = R(v: 9)
  f()
  let z = R(v: 9)
  if z == r: symexTarget("hit")
proc h6(a: int) =       # bound to an existing ref: one cell, two names
  if a > 100 or a < -100: return
  var r = R(v: a)
  let o = R(v: 5)
  let f = proc () = r = o
  f()
  o.v = 6
  if r.v == 6 and r == o: symexTarget("hit")
proc h6d(a: int) =
  if a > 100 or a < -100: return
  var r = R(v: a)
  let o = R(v: 5)
  let f = proc () = r = o
  f()
  o.v = 6
  if r.v == 5: symexTarget("hit")
proc h7(a: int) =       # nil then a cell
  if a > 100 or a < -100: return
  var r: R = nil
  let f = proc () = r = R(v: 1)
  f()
  if r != nil and r.v == 1: symexTarget("hit")
proc h7d(a: int) =
  if a > 100 or a < -100: return
  var r: R = nil
  let f = proc () = r = R(v: 1)
  f()
  if r == nil: symexTarget("hit")
proc h8(a: int) =       # the variable and a cell it reaches, one body
  if a > 100 or a < -100: return
  var r = R(v: a)
  let f = proc () =
    r = R(v: r.v + 1)
    r.v += 10
  f()
  if r.v == a + 11: symexTarget("hit")
proc h8d(a: int) =
  if a > 100 or a < -100: return
  var r = R(v: a)
  let f = proc () =
    r = R(v: r.v + 1)
    r.v += 10
  f()
  if r.v == a + 1: symexTarget("hit")

# -- exact since HRV-79c (declined at 619)
proc mkn(a: int): proc (): proc (): int =   # a closure built by a closure
  var n = a
  result = proc (): proc (): int =
    inc n
    result = proc (): int = (inc n; n)
proc d1(a: int) =
  if a > 100 or a < -100: return
  let o = mkn(a)
  let i = o()
  if i() == a + 2: symexTarget("hit")
proc d1d(a: int) =
  if a > 100 or a < -100: return
  let o = mkn(a)
  let i = o()
  if i() == a + 1: symexTarget("hit")
proc bumpRead(x: var int; g: proc (): int): int =
  inc x
  g()
proc d2(a: int) =       # a callee runs a closure over a `var`-returned capture
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = l
  if bumpRead(f(), g) == a + 1: symexTarget("hit")
proc d2d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = l
  if bumpRead(f(), g) == a: symexTarget("hit")


template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-79b: a closure applied away from the frame that built it":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 619
  test "counter returned from a proc, applied twice":
    sat(c1); unsat(c1d)
  test "two calls build two envs":
    sat(c2); unsat(c2d)
  test "applied by a callee":
    sat(c3); unsat(c3d)
  test "two closures share one env":
    sat(s1); unsat(s1d)
  test "a captured seq written by one closure, read by another":
    sat(s2); unsat(s2d)
  test "a per-iteration env":
    sat(l1); unsat(l1d)

suite "HRV-79b: a captured local whose value reaches heap cells":
  test "ref reassigned in the frame":
    sat(h1); unsat(h1d)
  test "ref reassigned away from the frame":
    sat(h2); unsat(h2d)
  test "seq of refs grown away from the frame":
    sat(h3); unsat(h3d)
  test "an alias taken before keeps the old cell":
    sat(h4); unsat(h4d)
  test "the new cell is distinct from a later allocation":
    sat(h5); unsat(h5d)
  test "bound to an existing ref":
    sat(h6); unsat(h6d)
  test "nil then a cell":
    sat(h7); unsat(h7d)
  test "the variable and a cell it reaches":
    sat(h8); unsat(h8d)

suite "HRV-79c: exact since walker 660":
  test "a closure built by a closure":
    sat(d1); unsat(d1d)
  test "a callee runs a closure over a var-returned capture":
    sat(d2); unsat(d2d)
