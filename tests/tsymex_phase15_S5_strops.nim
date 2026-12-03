## Phase 15 — Cluster S, cycle S5: string replace / split / join.
##
## The densest Cluster-S cycle. Wires the replacement / sequence-decomposition
## operations:
##   * `s.replace(old, new)`   → Z3 `(seq.replace_all …)`: EVERY occurrence, as
##                               `strutils.replace` does (RFC-0005 S8c; S5 had
##                               modelled it first-occurrence, and a user
##                               `replaceAll` shim reached the all-occurrence
##                               model by name). On a build without
##                               `-d:z3WithSeqReplaceAll` (this one) it is
##                               strutils' loop as a recursive definition
##                               (RFC-0016 HRV-86c; it was seZ3VersionMissing).
##   * `s.split(sep)`          → symbolic `seq[string]`; tractable special cases:
##                               (a) empty-sep → single-byte parts; (b) concrete
##                               input + length-1 concrete sep → concrete inline parts.
##                               General symbolic split → seZ3StringIncomplete (sxUnknown).
##   * `xs.join(sep)`          → Z3 concat of `xs` with `sep` interleaved          → svString
##
## Byte-faithful (ADR-0006): offsets/lengths are bytes; `split("abc","")` yields
## single-BYTE parts `@["a","b","c"]`.
import std/unittest
import std/strutils  ## replace/split/join on strings
import nelli/symex
import nelli/smt/runtime
import ./s8cu_helpers

# --- replace: every occurrence -- "foofoo" -> "barbar" ---
proc replaceFoo(s: string) =
  if s == "foofoo" and s.replace("foo", "bar") == "barbar":
    symexTarget("hit")

# --- replace is NOT first-occurrence: "barfoo" is unreachable ---
proc replaceFirstOnly(s: string) =
  if s == "foofoo" and s.replace("foo", "bar") == "barfoo":
    symexTarget("hit")

# --- split: concrete-inline path (concrete input, length-1 concrete sep) ---
# The receiver is a string LITERAL, so the walker takes the concrete-inline
# path: it computes the parts in Nim and emits a concrete `seq[string]` — no
# Z3 universal quantifier. `s` is present only so the witness has a parameter.
proc splitConcreteLen(s: string) =
  if s == "x":
    let parts = "a,b,c".split(",")
    if parts.len == 3:
      symexTarget("hit")

proc splitConcreteElem(s: string) =
  if s == "x":
    let parts = "a,b,c".split(",")
    if parts.len == 3 and parts[0] == "a" and parts[2] == "c":
      symexTarget("hit")

# --- split: empty-sep special case → single-byte parts ---
proc splitEmptySep(s: string) =
  if s == "x":
    # RFC-0005 S8g: Nim 2.2.10 gives "abc".split("") == @["abc"] (probed);
    # the byte-wise split this pinned was fictional.
    let parts = "abc".split("")
    if parts.len == 1 and parts[0] == "abc":
      symexTarget("hit")

# --- join over a concrete seq[string] result (split round-trip stays in Z3String) ---
proc splitJoinRoundtrip(s: string) =
  if s == "x" and "a,b,c".split(",").join(",") == "a,b,c":
    symexTarget("hit")

# --- general symbolic split → seZ3StringIncomplete (sxUnknown), never a hang ---
proc splitSymbolic(s: string, sep: string) =
  let parts = s.split(sep)
  if parts.len == 2:
    symexTarget("hit")

suite "symex Phase 15 S5 — string replace/split/join":
  test "replace: \"foofoo\".replace(\"foo\",\"bar\") != \"barfoo\" (never first-occ)":
    ## RFC-0005 S8c: this pin asserted the first-occurrence value `"barfoo"`
    ## as sxSat -- a false verdict (Nim's `replace` replaces every
    ## occurrence). The all-occurrence model makes it unreachable.
    ## RFC-0016 HRV-86c: refuted exactly (it was a replay-refuted decline).
    let r = pinFind(replaceFirstOnly, tLabel("hit"))
    check r.status == sxUnsat

  test "replace: exact on this Z3 build (no decline)":
    ## RFC-0005 S10: s == "foofoo" really replaces to "barbar", so the
    ## label is reachable. It was a `seZ3VersionMissing` fresh string,
    ## replay-confirmed; since RFC-0016 HRV-86c a build without
    ## `-d:z3WithSeqReplaceAll` models strutils' loop (a recursive
    ## definition), so the walk itself decides it, untainted.
    let r = pinFind(replaceFoo, tLabel("hit"))
    check r.status == sxSat
    check rfc0005RawStatus == sxSat
    check r.witness[0] == "foofoo"
    for e in r.errors: check e.kind != seZ3VersionMissing

  test "split: split(\"a,b,c\",\",\") has len 3 (concrete-inline path)":
    let r = pinFind(splitConcreteLen, tLabel("hit"))
    check r.status == sxSat
    check r.witness[0] == "x"

  test "split: split(\"a,b,c\",\",\") parts are a,b,c (concrete-inline, no quantifier)":
    let r = pinFind(splitConcreteElem, tLabel("hit"))
    check r.status == sxSat
    check r.witness[0] == "x"

  test "split empty-sep: split(\"abc\",\"\") yields @[\"abc\"] (S8g)":
    let r = pinFind(splitEmptySep, tLabel("hit"))
    check r.status == sxSat
    check r.witness[0] == "x"

  test "join: split(\"a,b,c\",\",\").join(\",\") == \"a,b,c\" round-trip":
    let r = pinFind(splitJoinRoundtrip, tLabel("hit"))
    check r.status == sxSat
    check r.witness[0] == "x"

  test "split general symbolic: classified seZ3StringIncomplete → sxUnknown (no hang)":
    let r = pinFind(splitSymbolic, tLabel("hit"))
    check r.status == sxUnknown
    check r.errors.len >= 1
    check r.errors[0].kind == seZ3StringIncomplete
