## RFC-0005 (soundness channels) slice S8bv -- S8bq's remainder, item 1 (a set[char]: ascending order, its only member).
##
## `for x in s` over a builtin `set[T]` declined. It is unrolled over `T`'s
## domain in ascending order, exactly as `system.items` iterates (`T(i) in a`
## re-read at every step), up to `maxBitSetIterDomain` values. Each fixture is
## also run natively (`symexCaptureBegin`): symex's verdict agrees with the
## targets a real run hits. Split so each file stays under 60 s on Windows.
##
## RFC-0005 S8cm: part 2 of 2 of this suite, with
## `tsymex_rfc0005_s8bv_iter_char`. Split so that each part compiles and runs
## in under 60 s on the Windows legs (the whole file took 70 s).
import std/[unittest, strutils, sets]
import nelli/symex
import nelli/smt/types
import nelli/smt/canonicalize
import nelli/engine/markers

proc show(errs: seq[SymexErrorInfo]): string =
  var parts: seq[string]
  for e in errs: parts.add $e.kind & "/" & $e.severity & ": " & e.msg
  "[" & parts.join(", ") & "]"

template verdict(sut: untyped; label: string): SymexResult =
  let r = symexFind(sut, tLabel(label))
  checkpoint label & ": " & $r.status & " " & show(r.errors) & " witness=" &
             (if r.status == sxSat: $r.witness else: "-")
  r

template note(r: untyped; label: string) =
  checkpoint label & ": " & $r.status & " " & show(r.errors) & " witness=" &
             (if r.status == sxSat: $r.witness else: "-")

from ./s8cu_helpers import nativeHits, pinFind

proc itCharFirst(s: set[char]) =
  var first = '\0'
  var seen = false
  for c in s:
    if not seen:
      first = c
      seen = true
  if 'a' in s and 'b' in s and first == 'b': symexTarget("bv_it_char_first")
  if seen and first == 'q' and card(s) == 1: symexTarget("bv_it_char_one")

suite "S8bv (1): for x in a builtin set":
  test "a set[char]: its only member":
    let r = pinFind(itCharFirst, tLabel("bv_it_char_one"))
    note(r, "bv_it_char_one")
    check r.status == sxSat
    check r.errors.len == 0
    check "bv_it_char_one" in nativeHits(itCharFirst({'q'}))
