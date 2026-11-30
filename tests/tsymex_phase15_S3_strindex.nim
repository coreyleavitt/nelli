## Phase 15 — Cluster S, cycle S3: string len / index / slice (byte-faithful).
##
## This is the cycle where the byte-faithful model (ADR-0006) becomes
## load-bearing. Under the ≤0xFF char-range constraint asserted on every free
## `string` variable at allocation, **Z3 position == Nim byte index**, so:
##   * `s.len`   → Z3 `(str.len s)`          == Nim byte length
##   * `s[i]`    → char from `toCode(at s i)` (the byte value at byte index i)
##   * `s[a..b]` → Z3 `(seq.extract s a (b-a+1))` byte-offset slice
##   * `s.high`  → `len(s) - 1`               (byte index of last byte)
##
## The ≤0xFF constraint is the soundness mechanism: without it Z3 could pick
## full-Unicode codepoints that don't round-trip to Nim bytes. A free `s` with
## `s.len == 1` must extract a single Nim byte (no multi-byte blowup).
##
## `s[i] == 'c'` (char comparison) is supported via the at→toCode→BV8 char
## bridge. `for c in s` (symbolic iteration over an unknown-length string) stays
## unsupported — NOT for a byte/codepoint reason but because the iteration count
## is unbounded; it classifies honestly as a string-unsupported op (sxUnknown).
from ./s8cu_helpers import named
import std/unittest
import nelli/symex
import ./s8cu_helpers

# --- s.len ---
proc lenIs5(s: string) =
  if s.len == 5:
    symexTarget("hit")

# --- s == lit AND substr ---
proc substrBcd(s: string) =
  if s == "abcde" and s[1..3] == "bcd":
    symexTarget("hit")

# --- single index read, char bridge: s[i] == 'c' ---
proc charAt1IsB(s: string) =
  if s == "abcde" and s[1] == 'b':
    symexTarget("hit")

# --- s.high (byte-faithful supported) ---
proc highIs4(s: string) =
  if s == "hello" and s.high == 4:
    symexTarget("hit")

# --- out-of-bounds index must not crash ---
proc oobIndex(s: string) =
  if s == "ab" and s[5] == '\0':
    symexTarget("hit")

# --- free var, len == 1: witness must be a single Nim byte (≤0xFF round-trip) ---
proc freeLen1(s: string) =
  if s.len == 1:
    symexTarget("hit")

# --- for c in s : honestly classified unsupported (unbounded iteration) ---
proc forCInS(s: string) =
  var n = 0
  for c in s:
    n.inc
  if n == 3:
    symexTarget("hit")

suite "symex Phase 15 S3 — string len/index/slice (byte-faithful)":
  test "s.len == 5 is SAT":
    let r = pinFind(lenIs5, tLabel("hit"))
    check r.status == sxSat

  test "s == \"abcde\" and s[1..3] == \"bcd\" is SAT (substr)":
    let r = pinFind(substrBcd, tLabel("hit"))
    check r.status == sxSat
    check r.witness[0] == "abcde"

  test "s[1] == 'b' single-index char read is SAT (at->toCode->BV8 bridge)":
    let r = pinFind(charAt1IsB, tLabel("hit"))
    check r.status == sxSat
    check r.witness[0] == "abcde"

  test "s.high == 4 byte-faithful is SAT (len-1)":
    let r = pinFind(highIs4, tLabel("hit"))
    check r.status == sxSat
    check r.witness[0] == "hello"

  test "out-of-bounds s[5] does not crash — MIGRATED by SND-4 (ADR-0024, walker v59)":
    ## Pre-SND-4: `s[5]` had no bounds modeling — Z3 returns the empty string
    ## for an out-of-range `at`, `toCode` -> -1, and the verdict was genuinely
    ## underspecified (sat-or-unsat depending on Z3's choice for the
    ## fabricated 0xFF byte). SND-4 gives `s[5]` real IndexDefect semantics.
    ##
    ## The condition is `s == "ab" and s[5] == '\0'`, a SINGLE `and`-combined
    ## boolean expression — `s[5]` is lowered (and its OOB predicate deposited)
    ## BEFORE `s == "ab"` is asserted into the path condition (that assertion
    ## only happens once the whole condBool is conjoined into the branch's
    ## path). So the OOB raise fork is reachable via ANY short string, not just
    ## "ab" specifically (e.g. `s == ""`) — a REAL, uncaught `IndexDefect` is
    ## reachable on this SUT. Per the existing D1a raise-routing precedence
    ## (an uncaught raise outranks `sxUnsat` when no `sxSat` exists anywhere in
    ## the walk — see `tsymex_phase16_D1a_defect_routeraise.nim`), the overall
    ## verdict is now `sxRaised`, not `sxUnsat`: "hit" itself is still
    ## unreachable via the non-raise survivor (`defectSurvivorPc` there carries
    ## `len(s) > 5`, contradicting `s == "ab"`'s `len == 2`), but the walk's
    ## independently-reachable raise dominates the report. This is a genuine
    ## soundness correction, not a regression: real Nim `s[5]` on a short
    ## string DOES raise `IndexDefect`, so reporting that the SUT can raise is
    ## strictly more informative than the old underspecified "maybe sat".
    let r = pinFind(oobIndex, tLabel("hit"))
    check r.status == sxRaised
    check r.raisedTypeId == "IndexDefect"

  test "free s with s.len == 1 round-trips to a single Nim byte (<=0xFF)":
    let r = pinFind(freeLen1, tLabel("hit"))
    check r.status == sxSat
    # byte-faithful soundness: exactly one Nim byte, no multi-byte blowup.
    check r.witness[0].len == 1

  test "for c in s is the index loop (RFC-0016 HRV-81c)":
    # Was `seByteIterUnsupported` (ADR-0006: unbounded iteration). system's
    # `items(string)` is the index loop over the length read once, which the
    # walk bounds by the loop budget like `for i in 0 ..< s.len`.
    let r = pinFind(forCInS, tLabel("hit"))
    check r.status == sxSat
