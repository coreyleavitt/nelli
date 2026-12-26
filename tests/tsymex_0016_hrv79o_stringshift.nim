## RFC-0016 HRV-79o: an element store beside a closure that `delete`s from a
## captured seq of `string`.
##
## Native (probed on Nim 2.2.10, c and cpp, debug and release, ASan; handoff
## entry HRV-79o): the shifted-down buffer is kept, and a store `s[i] = v`
## past the new length (the bounds check read the ENTRY length) lands in a
## slot the shrink left behind. A `string` slot there behaves as an int's:
## the stored string is unread (`len` is the new length) and a regrow
## (`setLen`, `add`) reads the empty string, identical on c and cpp. The only
## difference is that the lost string leaks under ASan, which is not a value
## the program can read.
##
## The same holds for a shrink in place (`setLen` down, `pop`, `del`), probed
## the same way: a shrunk seq of `string` is exact too (it was HRV-79j's d5).
##
## Every shape: a sat pin judged by the native run (`pinFind`, c and cpp) and
## a refuting twin.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

proc s1(a: int) =       # delete(0), the store at the old last slot
  if a > 100 or a < -100: return
  var s = @["x", "y", "z"]
  let g = proc (): int = (s.delete(0); a)
  s[2] = $g()
  if s.len == 2 and s[0] == "y" and s[1] == "z": symexTarget("hit")
proc s1d(a: int) =      # the store is lost, not visible
  if a > 100 or a < -100: return
  var s = @["x", "y", "z"]
  let g = proc (): int = (s.delete(0); a)
  s[2] = $g()
  if s.len == 2 and (s[0] == $a or s[1] == $a): symexTarget("hit")
proc s2(a: int) =       # delete(1), the store at the front
  if a > 100 or a < -100: return
  var s = @["xx", "yy", "zz"]
  let g = proc (): int = (s.delete(1); a)
  s[0] = $g()
  if s.len == 2 and s[0] == $a and s[1] == "zz": symexTarget("hit")
proc s2d(a: int) =
  if a > 100 or a < -100: return
  var s = @["xx", "yy", "zz"]
  let g = proc (): int = (s.delete(1); a)
  s[0] = $g()
  if s[0] == "xx" or s[1] == "yy": symexTarget("hit")
proc s3(a: int) =       # the store inside the new length is a shifted slot
  if a > 100 or a < -100: return
  var s = @["x", "y", "z"]
  let g = proc (): int = (s.delete(0); a)
  s[1] = $g()
  if s.len == 2 and s[0] == "y" and s[1] == $a: symexTarget("hit")
proc s3d(a: int) =
  if a > 100 or a < -100: return
  var s = @["x", "y", "z"]
  let g = proc (): int = (s.delete(0); a)
  s[1] = $g()
  if s[1] == "z": symexTarget("hit")
proc s4(a: int) =       # a regrow reads the empty string, not the store
  if a > 100 or a < -100: return
  var s = @["x", "y", "z"]
  let g = proc (): int = (s.delete(0); a)
  s[2] = $g()
  s.setLen(3)
  if s.len == 3 and s[2] == "" and s[0] == "y": symexTarget("hit")
proc s4d(a: int) =
  if a > 100 or a < -100: return
  var s = @["x", "y", "z"]
  let g = proc (): int = (s.delete(0); a)
  s[2] = $g()
  s.setLen(3)
  if s[2] == $a: symexTarget("hit")
proc s5(a: int) =       # a symbolic index
  if a > 2 or a < 0: return
  var s = @["x", "y", "z"]
  let g = proc (): int = (s.delete(0); 5)
  s[a] = $g()
  if a == 2 and s.len == 2 and s[0] == "y" and s[1] == "z": symexTarget("hit")
proc s5d(a: int) =
  if a > 2 or a < 0: return
  var s = @["x", "y", "z"]
  let g = proc (): int = (s.delete(0); 5)
  s[a] = $g()
  if a == 2 and (s[0] == "5" or s[1] == "5"): symexTarget("hit")
proc s6(a: int) =       # two deletes, a long string
  if a > 100 or a < -100: return
  var s = @["aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", "b", "c", "d"]
  let g = proc (): string =
    s.delete(0); s.delete(0)
    "Loooooooooooooooooooooooooooooooooooooooooooooooooo" & $a
  s[3] = g()
  if s.len == 2 and s[0] == "c" and s[1] == "d": symexTarget("hit")
proc s6d(a: int) =
  if a > 100 or a < -100: return
  var s = @["aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", "b", "c", "d"]
  let g = proc (): string =
    s.delete(0); s.delete(0)
    "Loooooooooooooooooooooooooooooooooooooooooooooooooo" & $a
  s[3] = g()
  if s.len == 2 and s[0] == "b": symexTarget("hit")

proc t1(a: int) =       # setLen down (HRV-79j's d5), the store past the new length
  if a > 100 or a < -100: return
  var s = @["x", "y", "z"]
  let g = proc (): int = (s.setLen(1); a)
  s[2] = $g()
  s.setLen(3)
  if s.len == 3 and s[0] == "x" and s[1] == "" and s[2] == "": symexTarget("hit")
proc t1d(a: int) =
  if a > 100 or a < -100: return
  var s = @["x", "y", "z"]
  let g = proc (): int = (s.setLen(1); a)
  s[2] = $g()
  s.setLen(3)
  if s[2] == $a or s[1] == "y": symexTarget("hit")
proc t2(a: int) =       # pop
  if a > 100 or a < -100: return
  var s = @["xx", "yy", "zz"]
  let g = proc (): int = (discard s.pop(); a)
  s[2] = $g()
  if s.len == 2 and s[0] == "xx" and s[1] == "yy": symexTarget("hit")
proc t2d(a: int) =
  if a > 100 or a < -100: return
  var s = @["xx", "yy", "zz"]
  let g = proc (): int = (discard s.pop(); a)
  s[2] = $g()
  if s.len == 2 and (s[0] == $a or s[1] == $a): symexTarget("hit")
proc t3(a: int) =       # del swaps the last element into the slot
  if a > 100 or a < -100: return
  var s = @["xx", "yy", "zz"]
  let g = proc (): int = (s.del(0); a)
  s[2] = $g()
  if s.len == 2 and s[0] == "zz" and s[1] == "yy": symexTarget("hit")
proc t3d(a: int) =
  if a > 100 or a < -100: return
  var s = @["xx", "yy", "zz"]
  let g = proc (): int = (s.del(0); a)
  s[2] = $g()
  if s.len == 2 and s[0] == "xx": symexTarget("hit")

# Declined by name. The closure call sits in an operator operand of the stored
# value (`"L" & $g()`, `1 + g()`): the parser hoists it ahead of the store, so
# the walker reached the store with the length the call left and raised an
# `IndexDefect` natively never raised (a WRONG verdict before HRV-79o, int and
# string seqs alike, c and cpp). The store now records the length read before
# the hoisted call (`iaEntryLen`); a call that changed it declines the path.
proc d1(a: int) =
  if a > 100 or a < -100: return
  var s = @["a", "b", "c", "d"]
  let g = proc (): int = (s.delete(0); a)
  s[3] = "L" & $g()
  if s.len == 3 and s[0] == "b": symexTarget("hit")
proc d2(a: int) =       # the int seq of the same shape (pre-existing)
  if a > 100 or a < -100: return
  var s = @[1, 2, 3, 4]
  let g = proc (): int = (s.delete(0); a)
  s[3] = 1 + g()
  if s.len == 3 and s[0] == 2: symexTarget("hit")
proc e1(a: int) =       # a hoisted call that leaves the length alone stays exact
  if a > 100 or a < -100: return
  var s = @[1, 2, 3, 4]
  let g = proc (): int = (s[0] = a; 7)
  s[3] = 1 + g()
  if s.len == 4 and s[0] == a and s[3] == 8: symexTarget("hit")
proc e1d(a: int) =
  if a > 100 or a < -100: return
  var s = @[1, 2, 3, 4]
  let g = proc (): int = (s[0] = a; 7)
  s[3] = 1 + g()
  if s[3] == 7: symexTarget("hit")

let declKey = cellKey(faGeneric, "hrv79o")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-79o: a closure that deletes from a seq of string beside an element store":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 1029
  test "delete(0), the store at the old last slot":
    sat(s1); unsat(s1d)
  test "delete(1), the store at the front":
    sat(s2); unsat(s2d)
  test "the store inside the new length lands in the shifted slot":
    sat(s3); unsat(s3d)
  test "a regrow reads the empty string":
    sat(s4); unsat(s4d)
  test "a symbolic index":
    sat(s5); unsat(s5d)
  test "setLen down, then a regrow":
    sat(t1); unsat(t1d)
  test "pop":
    sat(t2); unsat(t2d)
  test "del":
    sat(t3); unsat(t3d)
  test "two deletes, a long string":
    sat(s6); unsat(s6d)
  test "a hoisted call that leaves the length alone stays exact":
    sat(e1); unsat(e1d)

suite "HRV-79o: declined by name":
  test "a shifting call inside an operator operand of the stored value":
    pinDecline(d1, declKey, ceCaptureByRefUnmodelled,
               needle = "operator operand")
    pinDecline(d2, declKey, ceCaptureByRefUnmodelled,
               needle = "operator operand")
