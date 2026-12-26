## RFC-0016 WIN-F3c (open). The string sat twins of WIN-F2's permutation
## pins `pt1` and `pt2` (`tests/tsymex_0016_win_f2_sortinv.nim`): the same
## shapes with the refuted comparison turned into one a model satisfies. The
## int twins (`pi1s`, `pi2s`) are `sxSat`; these are `sxUnknown` on Z3 5.1
## as well as 4.13.4, with and without the rank-of-find lemma WIN-F2 dropped,
## so the cost is the string order over `sorted`'s permutation, not that
## lemma and not the Windows Z3. This file pins the current behaviour, a
## decline and never a wrong verdict, until the slice that decides them
## turns each `sxUnknown` here into `sxSat`.
import std/[unittest, strutils, algorithm]
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "WIN-F3c: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 1014

proc pt1s(s: seq[string]) =
  let t = sorted(s)
  if s.len == 3 and t[0] != s[0] and t[1] != s[0] and t[2] == s[0]:
    symexTarget("hit")
proc pt2s(s: seq[string]) =
  let t = sorted(s)
  if s.len >= 1 and t[0] < s[s.len - 1]: symexTarget("hit")

suite "WIN-F3c: the string sat twins decline (open)":
  test "pt1s: s[0] is sorted(s)'s maximum and no other slot":
    let r = pinFind(pt1s, tLabel("hit"))
    check r.status != sxUnsat        # never refuted: a model exists
    check r.status == sxUnknown      # current behaviour (open)
    check r.errors.named(beSolverUndef)   # the solver's own `unknown`
  test "pt2s: sorted(s)'s minimum below s's last":
    let r = pinFind(pt2s, tLabel("hit"))
    check r.status != sxUnsat
    check r.status == sxUnknown
    check r.errors.named(beSolverUndef)
