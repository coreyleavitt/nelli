## RFC-0016 SND-12 (a soundness regression the integration gate found): a
## PRC-05c `#galias` callee that holds its by-value seq formal past the
## global's element write.
##
## PRC-05c (`globalAliasBinds`) specialises a callee that writes elements of
## a module-level seq by name with its formal spelled as the global. That is
## Nim's meaning while the formal is read where it stands. Natively a
## `let c = s` or a `var c = s` is a cursor over the payload when cursor
## inference proves the formal unwritten (probed, orc, c and cpp: `c[0]`
## reads the global's later write), and spelled `let c = gseq` the walk
## copied it: a trusted wrong `sxUnsat` (`pv2` in `tsymex_0016_w1p_probes`).
## The formal must now be read in place (`formalReadInPlace`): an element of
## a copied type, a call's actual, a `for`'s iterable or the result. Any
## other use keeps the call's decline ("reaches by name").
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "snd12_galias")

template guardN(): untyped {.dirty.} =
  if n > 1000 or n < -1000 or n == 5: return

var gseq: seq[int]
var gss: seq[seq[int]]

# ---- held past the write: declined -----------------------------------------
proc cur(s: seq[int]): int =       # the SND-12 shape
  let c = s
  gseq[0] = 5
  c[0]
proc varCopy(s: seq[int]): int =   # a `var` is a cursor too, natively
  var c = s
  gseq[0] = 5
  c[0]
proc passCur(s: seq[int]): int =   # passed on to a callee that holds it
  cur(s)
proc elemCur(s: seq[seq[int]]): int =  # an element that owns memory, held
  let c = s[0]
  gss[0][0] = 5
  c[0]
proc clos(s: seq[int]): int =      # captured: a copy natively, not followed
  let f = proc (): int = s[0]
  gseq[0] = 5
  f()
proc forIn(s: seq[int]): int =     # the `for` variable is a view
  for x in s:
    gseq[0] = 5
    result += x

# ---- read in place: exact --------------------------------------------------
proc rdW(t: seq[int]): int =
  gseq[0] = 5
  t[0]
proc passOn(s: seq[int]): int =    # passed on to a callee that writes, reads
  rdW(s)
proc rd(t: seq[int]): int = t[0]
proc passRd(s: seq[int]): int =    # passed on after the write
  gseq[0] = 5
  rd(s)
proc retW(s: seq[int]): seq[int] = # returned before the write: a copy
  result = s
  gseq[0] = 5
proc retAfter(s: seq[int]): seq[int] =  # returned after it
  gseq[0] = 5
  s
proc elemLet(s: seq[int]): int =   # an `int` element held: a copy
  let a = s[0]
  gseq[0] = 5
  a

proc sCur(n: int) =
  guardN()
  gseq = @[n]
  if cur(gseq) == 5: symexTarget("hit")
proc sVarCopy(n: int) =
  guardN()
  gseq = @[n]
  if varCopy(gseq) == 5: symexTarget("hit")
proc sPassCur(n: int) =
  guardN()
  gseq = @[n]
  if passCur(gseq) == 5: symexTarget("hit")
proc sElemCur(n: int) =
  guardN()
  gss = @[@[n]]
  if elemCur(gss) == 5: symexTarget("hit")
proc sClos(n: int) =
  guardN()
  gseq = @[n]
  if clos(gseq) == n: symexTarget("hit")
proc sForIn(n: int) =
  guardN()
  gseq = @[n]
  if forIn(gseq) == 5: symexTarget("hit")
proc sForInNot(n: int) =
  guardN()
  gseq = @[n]
  if forIn(gseq) == n: symexTarget("hit")
proc sPassOn(n: int) =
  guardN()
  gseq = @[n]
  if passOn(gseq) == 5: symexTarget("hit")
proc sPassOnNot(n: int) =
  guardN()
  gseq = @[n]
  if passOn(gseq) == n: symexTarget("hit")
proc sPassRd(n: int) =
  guardN()
  gseq = @[n]
  if passRd(gseq) == 5: symexTarget("hit")
proc sRetW(n: int) =
  guardN()
  gseq = @[n]
  if retW(gseq)[0] == n: symexTarget("hit")
proc sRetWNot(n: int) =
  guardN()
  gseq = @[n]
  if retW(gseq)[0] == 5: symexTarget("hit")
proc sRetAfter(n: int) =
  guardN()
  gseq = @[n]
  if retAfter(gseq)[0] == 5: symexTarget("hit")
proc sElemLet(n: int) =
  guardN()
  gseq = @[n]
  if elemLet(gseq) == n: symexTarget("hit")
proc sElemLetNot(n: int) =
  guardN()
  gseq = @[n]
  if elemLet(gseq) == 5: symexTarget("hit")

template nativeAll(fn: untyped; want: bool) =
  for n in [-1000, -1, 0, 4, 6, 1000]:
    let r = nativeRun(fn(n))
    checkpoint astToStr(fn) & " n=" & $n & " hits=" & $r.hits
    check ("hit" in r.hits) == want

suite "SND-12: a #galias callee's formal held past the global's write":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 587

  test "natively a held formal shares the payload":
    nativeAll(sCur, true)
    nativeAll(sVarCopy, true)
    nativeAll(sPassCur, true)
    nativeAll(sElemCur, true)
    nativeAll(sForIn, true)
    nativeAll(sForInNot, false)

  test "a formal held past the write keeps the decline, never sxUnsat":
    pinDecline(sCur, declKey, feUnsupportedOp, needle = "reaches by name")
    pinDecline(sVarCopy, declKey, feUnsupportedOp, needle = "reaches by name")
    pinDecline(sPassCur, declKey, feUnsupportedOp, needle = "reaches by name")
    pinDecline(sElemCur, declKey, feUnsupportedOp, needle = "reaches by name")
    pinDecline(sClos, declKey, feUnsupportedOp)

  test "a for over the formal is a view and exact":
    # Moved from a decline pin once the lent-loop rows (PRC-05a/05d) bound the
    # loop variable to the element location: `x` reads the global's write, so
    # `forIn(gseq) == 5` holds for every n (natively, c and cpp, `nativeAll`
    # above). Both verdicts are pinFind-ed against the compiled run.
    check pinFind(sForIn, tLabel("hit")).status == sxSat
    check pinFind(sForInNot, tLabel("hit")).status == sxUnsat

  test "a formal read in place is exact":
    check pinFind(sPassOn, tLabel("hit")).status == sxSat
    check pinFind(sPassOnNot, tLabel("hit")).status == sxUnsat
    check pinFind(sPassRd, tLabel("hit")).status == sxSat
    check pinFind(sRetW, tLabel("hit")).status == sxSat
    check pinFind(sRetWNot, tLabel("hit")).status == sxUnsat
    check pinFind(sRetAfter, tLabel("hit")).status == sxSat
    check pinFind(sElemLet, tLabel("hit")).status == sxSat
    check pinFind(sElemLetNot, tLabel("hit")).status == sxUnsat
