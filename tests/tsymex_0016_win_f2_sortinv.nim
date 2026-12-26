## RFC-0016 WIN-F2: the `sorted` model's inverse permutation, and the string
## witnesses that decide on Z3 4.13.4.
## `lowerHofOrder` reads `sorted(s)[j]` as `s[find(j)]`, `find` the inverse of
## `rank`. Two pair lemmas tie them: at a source index `i`,
## `find(rank(i)) == i`; at a read index `j`, `find(j) < len`. The lemma
## `rank(find(j)) == j` at a read index nests the recursive `rank` inside a
## `find` term and cost 4.7M units on Z3 4.13.4 against 0.3M without it, which
## ran `sorted(s)[0] < sorted(s)[1]` over strings past `seqQueryRLimit`
## (`Z3: canceled`) where Z3 5.1 decided it. The pins below are the
## refutations that need the permutation (`sorted(s)` holds every element of
## `s`, and only those) and the two witnesses.
import std/[unittest, strutils, algorithm]
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "WIN-F2: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 1000

# the witnesses (W-36k ss3s, W-36l sl2s)
proc ws1(s: seq[string]) =
  let t = sorted(s)
  if t.len >= 2 and t[0] < t[1]: symexTarget("hit")
proc ws2(s: seq[string]) =
  let t = sorted(s, proc (x, y: string): int = cmp(x, y))
  if t.len >= 2 and t[0] < t[1]: symexTarget("hit")

# sorted(s) holds s[0]
proc pi1(s: seq[int]) =
  let t = sorted(s)
  if s.len == 3 and t[0] != s[0] and t[1] != s[0] and t[2] != s[0]:
    symexTarget("hit")
proc pi1s(s: seq[int]) =
  let t = sorted(s)
  if s.len == 3 and t[0] != s[0] and t[1] != s[0] and t[2] == s[0]:
    symexTarget("hit")
proc pt1(s: seq[string]) =
  let t = sorted(s)
  if s.len == 3 and t[0] != s[0] and t[1] != s[0] and t[2] != s[0]:
    symexTarget("hit")
# every element of s is in sorted(s) at a free length: the minimum is at
# most s's last
proc pi2(s: seq[int]) =
  let t = sorted(s)
  if s.len >= 1 and t[0] > s[s.len - 1]: symexTarget("hit")
proc pi2s(s: seq[int]) =
  let t = sorted(s)
  if s.len >= 1 and t[0] < s[s.len - 1]: symexTarget("hit")
proc pt2(s: seq[string]) =
  let t = sorted(s)
  if s.len >= 1 and t[0] > s[s.len - 1]: symexTarget("hit")
# and sorted(s)'s maximum is at least s's first
proc pi3(s: seq[int]) =
  let t = sorted(s)
  if s.len >= 1 and t[t.len - 1] < s[0]: symexTarget("hit")
proc pi3s(s: seq[int]) =
  let t = sorted(s)
  if s.len >= 1 and t[t.len - 1] > s[0]: symexTarget("hit")
# the multiset: the sum, and an element of t is an element of s
proc pi4(s: seq[int]) =
  symexAssume(s.len == 2)
  symexAssume(s[0] >= 0 and s[0] < 100 and s[1] >= 0 and s[1] < 100)
  let t = sorted(s)
  if t[0] + t[1] != s[0] + s[1]: symexTarget("hit")
proc pi4s(s: seq[int]) =
  symexAssume(s.len == 2)
  symexAssume(s[0] >= 0 and s[0] < 100 and s[1] >= 0 and s[1] < 100)
  let t = sorted(s)
  if t[0] + t[1] == s[0] + s[1] + 1: symexTarget("hit")
proc pi5(s: seq[int]) =
  let t = sorted(s)
  if s.len == 2 and t[1] != s[0] and t[1] != s[1]: symexTarget("hit")
proc pi5s(s: seq[int]) =
  let t = sorted(s)
  if s.len == 2 and t[1] == s[0] and t[1] != s[1]: symexTarget("hit")

suite "WIN-F2 (1): the string witnesses decide":
  test "sorted, default and cmp lambda":
    check pinFind(ws1, tLabel("hit")).status == sxSat
    check pinFind(ws2, tLabel("hit")).status == sxSat

suite "WIN-F2 (2): sorted(s) is a permutation of s":
  test "an element of s is in sorted(s)":
    check pinFind(pi1, tLabel("hit")).status == sxUnsat
    check pinFind(pi1s, tLabel("hit")).status == sxSat
    check pinFind(pt1, tLabel("hit")).status == sxUnsat
    check pinFind(pi5, tLabel("hit")).status == sxUnsat
    check pinFind(pi5s, tLabel("hit")).status == sxSat
  test "at a free length: the extremes bound s":
    check pinFind(pi2, tLabel("hit")).status == sxUnsat
    check pinFind(pi2s, tLabel("hit")).status == sxSat
    check pinFind(pt2, tLabel("hit")).status == sxUnsat
    check pinFind(pi3, tLabel("hit")).status == sxUnsat
    check pinFind(pi3s, tLabel("hit")).status == sxSat
  test "the multiset: the sum is kept":
    check pinFind(pi4, tLabel("hit")).status == sxUnsat
    check pinFind(pi4s, tLabel("hit")).status == sxUnsat
  # no string sat twin of pt1/pt2: it is sxUnknown on Z3 5.1 with and without
  # the lemma (the string order's own cost, not the lemma's)
