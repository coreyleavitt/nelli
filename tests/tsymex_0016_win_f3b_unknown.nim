## RFC-0016 WIN-F3b. Precision gaps that were `sxUnknown` on Z3 4.13.4 (the
## Windows Z3) and decided on 5.1, each re-encoded so both decide.
##
## (a) `dropImpliedByteDomains` also drops the byte-domain membership of a
## table's key cell `select(keys, i)`, and of a term a root disjunction
## equates, in every arm, to byte strings (`k == "a" or k == "b"`). Z3 4.13.4
## answered `unknown` to `k in (\x00..\xff)* and (k == "a" or k == "b") and
## len(k) > 4096` (the question whether a table key can pass the 4096 cap)
## after 20 s. The verdicts themselves are pinned in
## tsymex_0016_prc42h_orddollar (d4d).
import std/[unittest, strutils]
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/runtime
import z3

suite "WIN-F3b: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 1005

proc byteDomain(x: Z3String): Z3Bool =
  let ctx = x.ctx
  matches(x, star(range(mkString(ctx, "\x00"), mkString(ctx, "\xff"))))

proc keeps(kept: openArray[Z3Bool]; b: Z3Bool): bool =
  for k in kept:
    if astId(k.ctx, k.raw) == astId(b.ctx, b.raw): return true

suite "WIN-F3b (a): a byte-domain membership implied by a disjunction":
  test "a key cell held to two byte literals loses its membership":
    let ctx = newContext()
    let keys = mkArrayVar[Z3Int, Z3String](ctx, "keys")
    let k = keys[mkInt(ctx, 0)]
    let roots = @[byteDomain(k), (k == mkString(ctx, "a")) or
                                 (k == mkString(ctx, "b"))]
    let kept = dropImpliedByteDomains(ctx, roots)
    check kept.len == 1
    check not kept.keeps(byteDomain(k))
  test "a variable held to two byte literals loses its membership":
    let ctx = newContext()
    let x = mkStringVar(ctx, "x")
    let roots = @[byteDomain(x), (x == mkString(ctx, "a")) or
                                 (x == mkString(ctx, "b"))]
    check dropImpliedByteDomains(ctx, roots).len == 1
  test "an arm that is not an equation keeps the membership":
    let ctx = newContext()
    let x = mkStringVar(ctx, "x")
    let p = mkBoolVar(ctx, "p")
    let roots = @[byteDomain(x), (x == mkString(ctx, "a")) or p]
    check dropImpliedByteDomains(ctx, roots).len == 2
  test "an arm over another term keeps the membership":
    let ctx = newContext()
    let x = mkStringVar(ctx, "x")
    let y = mkStringVar(ctx, "y")
    let roots = @[byteDomain(x), (x == mkString(ctx, "a")) or (y == mkString(ctx, "b"))]
    check dropImpliedByteDomains(ctx, roots).len == 2
  test "an arm over an unconstrained string keeps the membership":
    let ctx = newContext()
    let x = mkStringVar(ctx, "x")
    let z = mkStringVar(ctx, "z")
    let roots = @[byteDomain(x), (x == mkString(ctx, "a")) or (x == z)]
    check dropImpliedByteDomains(ctx, roots).len == 2

suite "WIN-F3b (a): a byte-domain membership implied by a set literal":
  test "a key cell in a literal set of byte strings loses its membership":
    let ctx = newContext()
    let keys = mkArrayVar[Z3Int, Z3String](ctx, "keys")
    let k = keys[mkInt(ctx, 0)]
    let lit = store(store(mkConstArray[Z3String, Z3Bool](ctx, mkBool(ctx, false)),
                          mkString(ctx, "b"), mkBool(ctx, true)),
                    mkString(ctx, "a"), mkBool(ctx, true))
    let roots = @[byteDomain(k), lit[k]]
    check dropImpliedByteDomains(ctx, roots).len == 1
  test "a repeated membership is dropped with its copy":
    let ctx = newContext()
    let x = mkStringVar(ctx, "x")
    let roots = @[byteDomain(x), (x == mkString(ctx, "a")) or
                                 (x == mkString(ctx, "b")), byteDomain(x)]
    check dropImpliedByteDomains(ctx, roots).len == 1
  test "a set that also holds a false member keeps the membership":
    let ctx = newContext()
    let x = mkStringVar(ctx, "x")
    let lit = store(store(mkConstArray[Z3String, Z3Bool](ctx, mkBool(ctx, false)),
                          mkString(ctx, "b"), mkBool(ctx, false)),
                    mkString(ctx, "a"), mkBool(ctx, true))
    let roots = @[byteDomain(x), lit[x]]
    check dropImpliedByteDomains(ctx, roots).len == 2
  test "a lookup in a table of byte strings loses its membership":
    let ctx = newContext()
    let k = mkStringVar(ctx, "k")
    let tab = store(store(mkConstArray[Z3String, Z3String](ctx, mkString(ctx, "")),
                          mkString(ctx, "b"), mkString(ctx, "x")),
                    mkString(ctx, "a"), mkString(ctx, "y"))
    let roots = @[byteDomain(tab[k])]
    check dropImpliedByteDomains(ctx, roots).len == 0
  test "a lookup in a table holding a free string keeps the membership":
    let ctx = newContext()
    let k = mkStringVar(ctx, "k")
    let z = mkStringVar(ctx, "z")
    let tab = store(mkConstArray[Z3String, Z3String](ctx, mkString(ctx, "")),
                    mkString(ctx, "a"), z)
    let roots = @[byteDomain(tab[k])]
    check dropImpliedByteDomains(ctx, roots).len == 1
