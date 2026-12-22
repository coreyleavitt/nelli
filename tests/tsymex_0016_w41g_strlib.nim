## RFC-0016 W-41g: a byte above 0x7f in an aligned or cut `fmt` string, and a
## refutation across a precision and an alignment. `alignString` pads by
## `runeLen` where `validateUtf8` finds the string valid, else by its byte
## length; a precision keeps the bytes before rune `p` (`runeOffset`). Both
## are read exactly over every byte string (the byte-faithful model), so each
## verdict here is definite and pinned natively (`pinFind`). The before/after
## of each shape is in the W-41g row.
import std/[unittest, strutils, strformat]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "W-41g: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 632

# ---- alignment of a string with a byte above 0x7f ------------------------------
# natively `fmt"{s:>4}"` of "\xc3\xa9" (one rune, two bytes) pads three spaces
proc alValid(s: string) =
  if fmt"{s:>4}" == "   \xc3\xa9": symexTarget("hit")
# no `s` gives two spaces before the two bytes: a valid `s` ending there has
# at most three runes, so it is padded to four
proc alValidDead(s: string) =
  if fmt"{s:>4}" == "  \xc3\xa9": symexTarget("hit")
# invalid UTF-8 pads by the byte length
proc alInvalid(s: string) =
  if fmt"{s:<3}|" == "\xff  |": symexTarget("hit")
proc alInvalidDead(s: string) =
  if fmt"{s:<3}|" == "\xff |": symexTarget("hit")
# three runes fill a width of three; a width of four pads one more
proc alFull(s: string) =
  if fmt"{s:>3}|" == "\xc3\xa9\xc3\xa9\xc3\xa9|": symexTarget("hit")
proc alFullDead(s: string) =
  if fmt"{s:>4}|" == "\xc3\xa9\xc3\xa9\xc3\xa9|": symexTarget("hit")
# centred: two three-byte runes in five, one before and two after
proc alCentre(s: string) =
  if fmt"{s:^5}" == " \xe2\x82\xac\xe2\x82\xac  ": symexTarget("hit")
# (`s` of six bytes: "  \xe2\x82\xac\xe2\x82\xac " itself is five runes, no pad)
proc alCentreDead(s: string) =
  if fmt"{s:^5}" == "  \xe2\x82\xac\xe2\x82\xac " and s.len == 6:
    symexTarget("hit")
# at the width cap: a two-byte rune and an ASCII byte are two runes, 62 pad;
# a continuation byte third makes the string invalid, padded by its 3 bytes
proc alCap(s: string) =
  if s.len == 3 and s[0] == '\xc3' and s[1] == '\xa9' and
     fmt"{s:>64}".len == 65: symexTarget("hit")
proc alCapInvalid(s: string) =
  if s.len == 3 and s[0] == '\xc3' and s[1] == '\xa9' and
     fmt"{s:>64}".len == 64: symexTarget("hit")
proc alCapDead(s: string) =
  if s.len == 3 and s[0] == '\xc3' and s[1] == '\xa9' and s[2] == 'a' and
     fmt"{s:>64}".len == 64: symexTarget("hit")

suite "W-41g: alignment past a byte above 0x7f is exact":
  test "a valid string pads by its runes":
    check pinFind(alValid, tLabel("hit")).status == sxSat
    check pinFind(alValid, tLabel("hit"),
                  cell = cellKey(axStdlibBody, "strformat.alignString")).status == sxSat
    check pinFind(alValidDead, tLabel("hit")).status == sxUnsat
    check pinFind(alFull, tLabel("hit")).status == sxSat
    check pinFind(alFullDead, tLabel("hit")).status == sxUnsat
    check pinFind(alCentre, tLabel("hit")).status == sxSat
    check pinFind(alCentreDead, tLabel("hit")).status == sxUnsat
  test "an invalid string pads by its bytes":
    check pinFind(alInvalid, tLabel("hit")).status == sxSat
    check pinFind(alInvalidDead, tLabel("hit")).status == sxUnsat
  test "a width of 64":
    check pinFind(alCap, tLabel("hit")).status == sxSat
    check pinFind(alCapInvalid, tLabel("hit")).status == sxSat
    check pinFind(alCapDead, tLabel("hit")).status == sxUnsat

# ---- a precision past a byte above 0x7f ----------------------------------------
# natively `fmt"{u:.1}"` of "\xc3\xa9b" is "\xc3\xa9"
proc cuHigh(s: string) =
  if fmt"{s:.1}" == "\xc3\xa9" and s.len == 3: symexTarget("hit")
# two runes of a four-byte string starting with a two-byte rune keep at least
# three bytes (or all four)
proc cuHighDead(s: string) =
  if fmt"{s:.2}" == "\xc3\xa9" and s.len == 4: symexTarget("hit")
# a lead byte of three overshoots a two-byte string: one rune, nothing cut
proc cuShort(s: string) =
  if fmt"{s:.1}" == "\xe2a" and s.len == 2: symexTarget("hit")
proc cuShortDead(s: string) =
  if fmt"{s:.1}" == "\xe2a" and s.len == 3: symexTarget("hit")

# a precision above 64 keeps the tainted count (W-41h): natively always a hit
# natively never a hit: four two-byte leads spend eight bytes on four runes, so
# the 65 runes kept span at least 69 bytes, never 66; the tainted count is free
proc cuWideNever(s: string) =
  if fmt"{s:.65}".len == 66 and s.len == 70 and s[0] == '\xc3' and
     s[2] == '\xc3' and s[4] == '\xc3' and s[6] == '\xc3': symexTarget("hit")
let nonAsciiCell = cellKey(axStdlibBody, "strformat.alignString/nonAscii")
proc cuWide(s: string) =
  if fmt"{s:.65}" == s and s.len == 2 and s[0] == '\xc3': symexTarget("hit")

suite "W-41g: a precision past a byte above 0x7f is exact":
  test "cut":
    check pinFind(cuHigh, tLabel("hit")).status == sxSat
    check pinFind(cuHighDead, tLabel("hit")).status == sxUnsat
    check pinFind(cuShort, tLabel("hit")).status == sxSat
    check pinFind(cuShortDead, tLabel("hit")).status == sxUnsat
  test "a precision above 64 past a byte above 0x7f is never an UNSAT (W-41h)":
    check pinFind(cuWide, tLabel("hit")).status != sxUnsat
  test "that tainted count declines by the alignString/nonAscii facet":
    pinDecline(cuWideNever, nonAsciiCell, seZ3StringIncomplete,
               needle = render(nonAsciiCell))

# ---- a refutation across a precision and an alignment --------------------------
# a cut keeps at most two runes, and any text ending "abc" after a pad of
# spaces has three
proc paDead(s: string) =
  if fmt"{s:>5.2}" == "   abc": symexTarget("hit")
proc paLive(s: string) =
  if fmt"{s:>5.2}" == "   \xc3\xa9b": symexTarget("hit")

suite "W-41g: a precision and an alignment together":
  test "refuted, and its twin found":
    check pinFind(paDead, tLabel("hit")).status == sxUnsat
    check pinFind(paLive, tLabel("hit")).status == sxSat
