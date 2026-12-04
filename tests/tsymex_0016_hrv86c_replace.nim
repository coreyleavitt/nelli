## RFC-0016 HRV-86c -- `strutils.replace` on a build without
## `-d:z3WithSeqReplaceAll` (walker 702, renumbered from 726). It declined `seZ3VersionMissing`
## (a fresh string) on every such build: the all-occurrence replace had no
## encoding below Z3's `Z3_mk_seq_replace_all`. It is now strutils' own loop
## as a recursive definition (`runtime_strings.replaceAllRec`), whatever the
## Z3. Every verdict is `pinFind` against the compiled run; each `sxSat` has
## an `sxUnsat` twin.
##
## Native (Nim 2.2.10, c and cpp, probed before the change):
## `"foofoo".replace("foo", "bar")` is `"barbar"`, `"aaa".replace("aa", "b")`
## is `"ba"` (leftmost, non-overlapping), `"aabb".replace("ab", "")` is `"ab"`
## (a written `by` is never reread), `"abc".replace("", "X")` is `"abc"`,
## `"abca".replace('a', 'b')` is `"bbcb"`.
##
## The opt-in native op (`-d:z3WithSeqReplaceAll`) on a Z3 without it takes
## the same definition (`tsymex_0016_hrv86c_z3gate`), so `seZ3VersionMissing`
## has no producer and leaves `SymexErrorKind`.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/types
import ./s8cu_helpers

template ck(name: static string): CellKey = cellKey(axConstruct, "hrv86c/" & name)

# ---- a literal one-byte needle -----------------------------------------------
proc strOne(s: string, n: int) =
  if n == 5 and s.replace("a", "b") == "bb": symexTarget("hit")
proc strOneRef(s: string, n: int) =
  if n == 5 and s.replace("a", "b") == "ab": symexTarget("hit")  # an `a` left
proc charOne(s: string, n: int) =
  if n == 5 and s.replace('a', 'b') == "bb": symexTarget("hit")
proc charOneRef(s: string, n: int) =
  if n == 5 and s.replace('a', 'b').contains('a'): symexTarget("hit")
proc sameLen(s: string) =
  if s.len >= 1 and s.replace("a", "bc").len != s.len: symexTarget("hit")
proc sameLenRef(s: string) =
  if s.replace("a", "b").len != s.len: symexTarget("hit")  # 1 byte for 1

# ---- a literal needle of several bytes ---------------------------------------
proc multi(s: string) =
  if s.replace("foo", "bar") == "barbar" and s != "barbar": symexTarget("hit")
proc multiRef(s: string) =
  if s.len < 6 and s.replace("foo", "bar") == "barbar": symexTarget("hit")
proc noRescan(s: string) =
  if s == "aabb" and s.replace("ab", "") == "ab": symexTarget("hit")
proc noRescanRef(s: string) =
  if s == "aabb" and s.replace("ab", "") == "": symexTarget("hit")
proc leftmost(s: string) =
  if s == "aaa" and s.replace("aa", "b") == "ba": symexTarget("hit")
proc leftmostRef(s: string) =
  if s == "aaa" and s.replace("aa", "b") == "ab": symexTarget("hit")
proc shrinks(s: string) =
  if s.len <= 6 and s.replace("ab", "x").len == s.len - 2: symexTarget("hit")
proc shrinksRef(s: string) =
  if s.replace("ab", "x").len > s.len: symexTarget("hit")

# ---- a needle that is a value ------------------------------------------------
proc symChar(s: string, c: char) =
  if s.len == 2 and s.replace(c, 'x') == "xx" and s != "xx": symexTarget("hit")
proc symCharRef(s: string, c: char) =
  if s.len <= 2 and s.replace(c, 'x').len != s.len: symexTarget("hit")
proc symSub(s, t: string) =
  if t.len == 2 and s.len == 4 and s.replace(t, "") == "": symexTarget("hit")
proc symSubRef(s, t: string) =
  if t.len == 2 and s.len == 3 and s.replace(t, "") == "": symexTarget("hit")
proc emptySub(s, t: string) =
  if t.len == 0 and s.len == 1 and s.replace(t, "x") == s: symexTarget("hit")
proc emptySubRef(s, t: string) =
  if t.len == 0 and s.replace(t, "x") != s: symexTarget("hit")

suite "HRV-86c: replace with a literal one-byte needle":
  test "a string needle reaches its value (sat)":
    check pinFind(strOne, tLabel("hit")).status == sxSat
  test "a string needle leaves none of its byte (refuted)":
    check pinFind(strOneRef, tLabel("hit")).status == sxUnsat
  test "a char needle reaches its value (sat)":
    check pinFind(charOne, tLabel("hit")).status == sxSat
  test "a char needle leaves none of its byte (refuted)":
    check pinFind(charOneRef, tLabel("hit")).status == sxUnsat
  test "a longer by grows the string (sat)":
    check pinFind(sameLen, tLabel("hit")).status == sxSat
  test "one byte for one keeps the length (refuted)":
    check pinFind(sameLenRef, tLabel("hit")).status == sxUnsat

suite "HRV-86c: replace with a literal needle of several bytes":
  test "every occurrence is replaced (sat)":
    check pinFind(multi, tLabel("hit")).status == sxSat
  test "three bytes for three: a shorter receiver cannot (refuted)":
    check pinFind(multiRef, tLabel("hit")).status == sxUnsat
  test "a written by is not reread (sat)":
    check pinFind(noRescan, tLabel("hit")).status == sxSat
  test "a written by is not reread (refuted)":
    check pinFind(noRescanRef, tLabel("hit")).status == sxUnsat
  test "occurrences are leftmost and disjoint (sat)":
    check pinFind(leftmost, tLabel("hit")).status == sxSat
  test "occurrences are leftmost and disjoint (refuted)":
    check pinFind(leftmostRef, tLabel("hit")).status == sxUnsat
  test "two occurrences shrink by two (sat)":
    check pinFind(shrinks, tLabel("hit")).status == sxSat
  test "a shorter by never grows the string (refuted)":
    check pinFind(shrinksRef, tLabel("hit")).status == sxUnsat

suite "HRV-86c: replace with a needle that is a value":
  test "a char value reaching the label: exact where the Z3 decides it, else declined by name":
    # Measured (c): on Z3 5.1.0 `sxUnknown`, `beSolverUndef` (the string
    # query's resource limit, `seqQueryRLimit`): a char needle is
    # `str.from_code` of the char, whose length the facts do not fix.
    # Remainder of HRV-86c. On Z3 4.13.4 (`nelli-dev:z3-4.13.4`, c) the same
    # query is `sxSat` and replays natively, so there the pin is exact.
    if z3FullVersion().startsWith("5."):
      pinDecline(symChar, ck("replace_char_value_sat"), beSolverUndef)
    else:
      check pinFind(symChar, tLabel("hit")).status == sxSat
  test "a char value keeps the length (refuted)":
    check pinFind(symCharRef, tLabel("hit")).status == sxUnsat
  test "a string value (sat)":
    check pinFind(symSub, tLabel("hit")).status == sxSat
  test "two-byte needles cannot empty three bytes (refuted)":
    check pinFind(symSubRef, tLabel("hit")).status == sxUnsat
  test "an empty needle returns the receiver (sat)":
    check pinFind(emptySub, tLabel("hit")).status == sxSat
  test "an empty needle returns the receiver (refuted)":
    check pinFind(emptySubRef, tLabel("hit")).status == sxUnsat

suite "HRV-86c: seZ3VersionMissing left SymexErrorKind":
  test "its last producer is gone":
    check not declared(seZ3VersionMissing)
    for k in SymexErrorKind: check $k != "seZ3VersionMissing"

suite "HRV-86c: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 702
