## RFC-0016 SND-STRLIT. A `var char` into a string's buffer (`f(s[i])`,
## `f(s[i], s)`) writes through the buffer with no `prepareMutation`: a
## string still on a literal's read-only memory is a SIGSEGV natively
## (`var s = "abc"; fW(s[0])`, on c and cpp, ORC), where `s[i] = c`, `add`
## and `setLen` copy first. The walk modelled it as an owned string, a
## trusted verdict for a crash. Now a `var char` of a string the walk does
## not know owns its memory declines by name; the owned shapes (fresh,
## appended, assigned to, built by `&`) stay exact. A callee that only
## reads the `var char` writes nothing through it and is exact (SND-17b).
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

let strCell = cellKey(axTypeClass, "string")
const why = "may be a literal's"

proc mk(): string =
  result = newStringOfCap(8)
  result.add "abc"
proc fW(c: var char) = c = 'z'
proc vsW(c: var char; s: string; k: int) =
  c = 'z'
  if s[0] == 'z' and k == 3: symexTarget("hit")
proc vsW2(c: var char; s: string; k: int) =
  c = 'z'
  if s[0] == 'a' and k == 3: symexTarget("hit")
proc fR(c: var char; k: int) =
  if c == 'a' and k == 3: symexTarget("hit")
type Box = object
  name: string

# literal-backed: declined
proc l1(k: int) =              # the PRC-STRVIEW shape
  var s = "abc"
  vsW(s[0], s, k)
proc l2(k: int) =              # lone
  var s = "abc"
  fW(s[0])
  if s[0] == 'z' and k == 3: symexTarget("hit")
proc l3(k: int) =              # a copy of a literal shares its memory
  var s = "abc"
  var t = s
  fW(t[0])
  if t[0] == 'z' and k == 3: symexTarget("hit")
proc l4(k: int) =              # a write to another copy does not unshare s
  var s = "abc"
  var t = s
  t[0] = 'x'
  vsW(s[0], s, k)
proc g(s: var string) = fW(s[0])
proc l5(k: int) =              # through a var parameter
  var s = "abc"
  g(s)
  if s[0] == 'z' and k == 3: symexTarget("hit")
proc l6(k: int) =              # owned on one path only
  var s = "abc"
  if k > 5: s.add 'd'
  fW(s[0])
  if s[0] == 'z' and k == 3: symexTarget("hit")
proc l7(k: int) =
  var s = "abc"
  if k > 5: s[0] = 'q'
  fW(s[0])
  if s[0] == 'z' and k == 3: symexTarget("hit")
proc l8(k: int) =              # a string field
  var b = Box(name: "abc")
  fW(b.name[0])
  if b.name[0] == 'z' and k == 3: symexTarget("hit")
proc l9(k: int) =              # read-only callee: native fine, exact (SND-17b)
  var s = "abc"
  fR(s[0], k)
proc l9d(k: int) =
  var s = "xbd"
  fR(s[0], k)

# owned: exact
proc o1(k: int) =
  var s = "abc"
  s.add 'd'
  vsW(s[0], s, k)
proc o1d(k: int) =
  var s = "abc"
  s.add 'd'
  vsW2(s[0], s, k)
proc o2(k: int) =
  var s = "abc"
  s[1] = 'x'
  vsW(s[0], s, k)
proc o3(k: int) =
  var s = $k
  vsW(s[0], s, k)
proc o4(k: int) =
  var s = "abc"
  s.setLen 3
  vsW(s[0], s, k)
proc o5(k: int) =
  var s = "abc"
  s = s & ""
  fW(s[0])
  if s == "zbc" and k == 3: symexTarget("hit")
proc o5d(k: int) =
  var s = "abc"
  s = s & ""
  fW(s[0])
  if s == "abc" and k == 3: symexTarget("hit")
proc o6(k: int) =
  var s = "abc"
  s.add ""
  vsW(s[0], s, k)
proc o7(k: int) =
  var s = mk()
  fW(s[0])
  if s[0] == 'z' and k == 3: symexTarget("hit")
proc o7d(k: int) =
  var s = mk()
  fW(s[0])
  if s[0] == 'a' and k == 3: symexTarget("hit")
proc o8(k: int) =
  var s = "abc"
  s.add 'd'
  s.setLen 3
  fW(s[0])
  if s[0] == 'z' and k == 3: symexTarget("hit")
proc g2(s: var string) = fW(s[0])
proc o9(k: int) =
  var s = mk()
  g2(s)
  if s[0] == 'z' and k == 3: symexTarget("hit")
proc o10(k: int) =
  var b = Box(name: "abc")
  b.name.add 'd'
  fW(b.name[0])
  if b.name[0] == 'z' and k == 3: symexTarget("hit")

# RFC-0016 INT-116: a write into a literal's read-only bytes is the native
# crash. A case that was a decline is now `sxRaised(NilAccessDefect)`, judged
# against the crash-isolated native child (`crashForms`, `runCrashForm`).
crashForms:
  case crashForm()
  of "l2": l2(3)
  of "l3": l3(3)
  of "l5": l5(3)
  of "l6": l6(3)
  of "l7": l7(3)
  of "l8": l8(3)
  else: discard

template crashes(f: untyped) =
  let cr = pinFind(f, tLabel("hit"))
  checkpoint show(cr.errors)
  check cr.status == sxRaised

suite "SND-STRLIT":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 553
  test "a var char into a literal-backed string is the native crash where the callee writes last, and declines by name where it may not":
    pinDecline(l1, strCell, feUnsupportedOp, needle = why)
    crashes(l2)
    crashes(l3)
    pinDecline(l4, strCell, feUnsupportedOp, needle = why)
    crashes(l5)
    crashes(l6)
    crashes(l7)
    crashes(l8)
  test "a read-only callee on a literal-backed string is exact":
    check pinFind(l9, tLabel("hit")).status == sxSat
    check pinFind(l9d, tLabel("hit")).status == sxUnsat
  test "a var char into an owned string stays exact":
    check pinFind(o1, tLabel("hit")).status == sxSat
    check pinFind(o1d, tLabel("hit")).status == sxUnsat
    check pinFind(o2, tLabel("hit")).status == sxSat
    check pinFind(o3, tLabel("hit")).status == sxSat
    check pinFind(o4, tLabel("hit")).status == sxSat
    check pinFind(o5, tLabel("hit")).status == sxSat
    check pinFind(o5d, tLabel("hit")).status == sxUnsat
    check pinFind(o6, tLabel("hit")).status == sxSat
    check pinFind(o7, tLabel("hit")).status == sxSat
    check pinFind(o7d, tLabel("hit")).status == sxUnsat
    check pinFind(o8, tLabel("hit")).status == sxSat
    check pinFind(o9, tLabel("hit")).status == sxSat
    check pinFind(o10, tLabel("hit")).status == sxSat

suite "strlit_view: native crash":
  test "each literal write dies natively with SIGSEGV":
    for f in ["l2", "l3", "l5", "l6", "l7", "l8"]:
      let c = runCrashForm(f)
      checkpoint f & ": rc=" & $c.rc & "\n" & c.output
      check not c.timedOut
      check nativeCrashIs(c.rc, c.output, ceSegv)
