## RFC-0016 PRC-05g-c: a string of a module-level variable reached through a
## `var` formal while the callee also reaches the variable by name.
##
## Native (c and cpp, orc), each definite verdict `pinFind`ed:
##
## * (1) a char of a module-level string (`var char`): the formal points into
##   the string's payload. When the walk knows the string owns it (written in
##   the walk from an owned value: `$n`, `add`), a store through the formal is
##   seen by name (native `z`), and a by-name store through the formal
##   (native `q`): one location.
## * (2) a string element of a global seq or array (`var string`): the formal
##   is the element's cell, and a store through either name readies the
##   payload in that cell, so it is one location even on a literal's payload
##   (native `q`, `z`, `3`).
##
## * (7) a store through a `var char` formal into a char of a string element
##   of a global seq or array, read by name in the callee (`v = 'z'` then
##   `gsS[i][0]`): one location (native `z`, the other element unchanged).
##
## Declined by name: (3) a char of a string whose payload may be a literal's
## (a literal assignment: a by-name store copies the payload first and the
## formal keeps the literal, native `a`; a store through the formal faults)
## or is unknown (the entry value); a header write of the string while the
## char is held (`add`: the formal keeps the old payload, which Nim may free).
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05_gc")

template guardN(): untyped {.dirty.} =
  if n > 100 or n < -100 or n == 99 or n == 7: return

# ---- (1) a char of an owned module-level string -----------------------------
var gs: string
proc strF(v: var char; i: int): char =
  v = 'z'
  gs[i]
proc strOwn(n: int) =
  guardN()
  gs = $n
  if strF(gs[0], 0) == 'z': symexTarget("hit")
proc strOwnNot(n: int) =       # one digit: a symbolic-length `$n` splice
  guardN()                     # times out the solver (`beSolverUndef`)
  if n < 0 or n > 9: return
  gs = $n
  if strF(gs[0], 0) != 'z': symexTarget("hit")
proc strW(v: var char): char =
  gs[0] = 'q'
  v
proc strWOwn(n: int) =
  guardN()
  gs = $n
  if strW(gs[0]) == 'q': symexTarget("hit")
proc strWOwnNot(n: int) =
  guardN()
  gs = $n
  if strW(gs[0]) != 'q': symexTarget("hit")
proc strWAdd(n: int) =
  guardN()
  gs = ""
  gs.add chr(65 + (n and 7))
  if strW(gs[0]) == 'q': symexTarget("hit")
proc strWAddNot(n: int) =
  guardN()
  gs = ""
  gs.add chr(65 + (n and 7))
  if strW(gs[0]) != 'q': symexTarget("hit")

# ---- (2) a string element of a global seq or array --------------------------
var gsS: seq[string]
proc sesF(v: var string): int =
  v.add 'x'
  gsS[0].len
proc sesCall(n: int) =
  guardN()
  gsS = @["ab"]
  if sesF(gsS[0]) == 3: symexTarget("hit")
proc sesNot(n: int) =
  guardN()
  gsS = @["ab"]
  if sesF(gsS[0]) != 3: symexTarget("hit")
proc sesW(v: var string): char =
  gsS[0][0] = 'q'
  v[0]
proc sesWLit(n: int) =
  guardN()
  gsS = @["ab"]
  if sesW(gsS[0]) == 'q': symexTarget("hit")
proc sesWLitNot(n: int) =
  guardN()
  gsS = @["ab"]
  if sesW(gsS[0]) != 'q': symexTarget("hit")
proc sesV(v: var string): char =
  v[0] = 'z'
  gsS[0][0]
proc sesVLit(n: int) =
  guardN()
  gsS = @["ab"]
  if sesV(gsS[0]) == 'z': symexTarget("hit")
proc sesVLitNot(n: int) =
  guardN()
  gsS = @["ab"]
  if sesV(gsS[0]) != 'z': symexTarget("hit")
var gaS: array[2, string]
proc aesF(v: var string): char =
  v[0] = 'z'
  gaS[1][0]
proc aesCall(n: int) =
  guardN()
  gaS = ["ab", $n]
  if aesF(gaS[1]) == 'z': symexTarget("hit")
proc aesNot(n: int) =
  guardN()
  gaS = ["ab", $n]
  if aesF(gaS[1]) != 'z': symexTarget("hit")

# ---- (3) declined by name ---------------------------------------------------
proc strLit(n: int) =          # a literal's payload: native `a` (detached)
  guardN()
  gs = "abc"
  if strW(gs[0]) == 'a': symexTarget("hit")
proc strR(v: var char): char =  # reads the formal only: no `strchar` check
  gs[0] = 'q'
  result = v
proc strLitR(n: int) =         # the binding's own ownership guard: native `a`
  guardN()
  gs = "abc"
  if strR(gs[0]) == 'q': symexTarget("hit")
proc strEntry(n: int) =        # the entry value: ownership unknown
  guardN()
  if gs.len < 1: return
  if strW(gs[0]) == 'q': symexTarget("hit")
proc strGrow(v: var char): char =
  gs.add 'x'
  v
proc strGrowCall(n: int) =     # a header write while the char is held
  guardN()
  gs = $n
  if strGrow(gs[0]) == ($n)[0]: symexTarget("hit")
proc secW(v: var char): char =
  gsS[0][0] = 'q'
  v
proc secLit(n: int) =          # a char of a seq's string element: native `a`
  guardN()
  gsS = @["ab"]
  if secW(gsS[0][0]) == 'a': symexTarget("hit")

# ---- (4) a char of an owned string element of a global seq or array -------
proc secOwn(n: int) =
  guardN()
  gsS = @[$n]
  if secW(gsS[0][0]) == 'q': symexTarget("hit")
proc secOwnNot(n: int) =
  guardN()
  gsS = @[$n]
  if secW(gsS[0][0]) != 'q': symexTarget("hit")
proc secV(v: var char; i: int): char =
  v = 'z'
  gsS[i][0]
proc secVOwn(n: int) =
  guardN()
  gsS = @["ab", $n]
  if secV(gsS[1][0], 1) == 'z': symexTarget("hit")
proc secVOwnNot(n: int) =
  guardN()
  gsS = @["ab", $n]
  if secV(gsS[1][0], 1) != 'z': symexTarget("hit")
proc secVK(v: var char; i, k: int): char =
  v = 'z'
  gsS[i][k]
proc secVKOwn(n: int) =        # a computed char index
  guardN()
  if n < 10: return
  let k = n and 1
  gsS = @["ab", $n]
  if secVK(gsS[1][k], 1, k) == 'z': symexTarget("hit")
proc secVKOwnNot(n: int) =
  guardN()
  if n < 10: return
  let k = n and 1
  gsS = @["ab", $n]
  if secVK(gsS[1][k], 1, k) != 'z': symexTarget("hit")
proc secVOther(n: int) =       # the other element keeps its byte
  guardN()
  gsS = @["ab", $n]
  if secV(gsS[1][0], 0) == 'a': symexTarget("hit")
proc secVOtherNot(n: int) =
  guardN()
  gsS = @["ab", $n]
  if secV(gsS[1][0], 0) != 'a': symexTarget("hit")
proc secAV(v: var char; i: int): char =
  v = 'z'
  gaS[i][0]
proc secAVOwn(n: int) =
  guardN()
  gaS = ["ab", $n]
  if secAV(gaS[1][0], 1) == 'z': symexTarget("hit")
proc secAVOwnNot(n: int) =
  guardN()
  gaS = ["ab", $n]
  if secAV(gaS[1][0], 1) != 'z': symexTarget("hit")
proc secA(v: var char): char =
  gaS[1][0] = 'q'
  v
proc secAOwn(n: int) =
  guardN()
  gaS = ["ab", $n]
  if secA(gaS[1][0]) == 'q': symexTarget("hit")
proc secAOwnNot(n: int) =
  guardN()
  gaS = ["ab", $n]
  if secA(gaS[1][0]) != 'q': symexTarget("hit")
proc secGrow(v: var char): char =   # the element's header: `add`
  gsS[0].add 'x'
  v
proc secGrowCall(n: int) =
  guardN()
  gsS = @[$n]
  if secGrow(gsS[0][0]) == ($n)[0]: symexTarget("hit")
proc growElem() = gsS[0].setLen 0
proc secGrowH(v: var char): char =  # through a helper: `setLen`
  growElem()
  v
proc secGrowHCall(n: int) =
  guardN()
  gsS = @[$n]
  if secGrowH(gsS[0][0]) == ($n)[0]: symexTarget("hit")
proc secWhole(v: var char): char =  # a whole assignment of the element
  gsS[0] = "zz"
  v
proc secWholeCall(n: int) =
  guardN()
  gsS = @[$n]
  if secWhole(gsS[0][0]) == ($n)[0]: symexTarget("hit")

# ---- (5) a char formal passed on to a further callee -------------------------
proc strPass(v: var char): char = strW(v)
proc strPassOwn(n: int) =
  guardN()
  gs = $n
  if strPass(gs[0]) == 'q': symexTarget("hit")
proc strPassOwnNot(n: int) =
  guardN()
  gs = $n
  if strPass(gs[0]) != 'q': symexTarget("hit")
proc strPassLit(n: int) =
  guardN()
  gs = "abc"
  if strPass(gs[0]) == 'a': symexTarget("hit")

# ---- (6) ownership known only as a term --------------------------------------
# `gaS[i]` at a symbolic index merges the elements (`iteSV`): the copy's
# ownership is the term `ite(i == 1, owned, literal)`.
proc strTerm(n: int) =
  guardN()
  let i = n and 1
  gaS = ["ab", $n]
  gs = gaS[i]
  if i == 1:
    if strR(gs[0]) == 'q': symexTarget("hit")
proc strTermNot(n: int) =
  guardN()
  let i = n and 1
  gaS = ["ab", $n]
  gs = gaS[i]
  if i == 1:
    if strR(gs[0]) != 'q': symexTarget("hit")
proc strTermOpen(n: int) =     # not provably owned on the path: declined
  guardN()
  let i = n and 1
  gaS = ["ab", $n]
  gs = gaS[i]
  if strR(gs[0]) == 'q': symexTarget("hit")

suite "PRC-05g-c: a string of a global reached through a var formal and by name":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 800

  test "(1) a char of an owned module-level string: exact":
    check pinFind(strOwn, tLabel("hit")).status == sxSat
    check pinFind(strOwnNot, tLabel("hit")).status == sxUnsat
    check pinFind(strWOwn, tLabel("hit")).status == sxSat
    check pinFind(strWOwnNot, tLabel("hit")).status == sxUnsat
    check pinFind(strWAdd, tLabel("hit")).status == sxSat
    check pinFind(strWAddNot, tLabel("hit")).status == sxUnsat

  test "(2) a string element of a global seq or array: exact":
    check pinFind(sesCall, tLabel("hit")).status == sxSat
    check pinFind(sesNot, tLabel("hit")).status == sxUnsat
    check pinFind(sesWLit, tLabel("hit")).status == sxSat
    check pinFind(sesWLitNot, tLabel("hit")).status == sxUnsat
    check pinFind(sesVLit, tLabel("hit")).status == sxSat
    check pinFind(sesVLitNot, tLabel("hit")).status == sxUnsat
    check pinFind(aesCall, tLabel("hit")).status == sxSat
    check pinFind(aesNot, tLabel("hit")).status == sxUnsat

  test "(3) a literal or unknown payload, a header write: declined by name":
    pinDecline(strLit, declKey, feUnsupportedOp, needle = "gs")
    pinDecline(strLitR, declKey, feUnsupportedOp, needle = "gs")
    pinDecline(strEntry, declKey, feUnsupportedOp, needle = "gs")
    pinDecline(strGrowCall, declKey, feUnsupportedOp, needle = "resized or assigned whole")
    pinDecline(secLit, declKey, feUnsupportedOp, needle = "gsS")

  test "(4) a char of an owned string element of a global seq or array: exact":
    check pinFind(secOwn, tLabel("hit")).status == sxSat
    check pinFind(secOwnNot, tLabel("hit")).status == sxUnsat
    check pinFind(secAOwn, tLabel("hit")).status == sxSat
    check pinFind(secAOwnNot, tLabel("hit")).status == sxUnsat

  test "(4) the element string's header written while its char is held: declined":
    pinDecline(secGrowCall, declKey, feUnsupportedOp, needle = "gsS")
    pinDecline(secGrowHCall, declKey, feUnsupportedOp, needle = "gsS")
    pinDecline(secWholeCall, declKey, feUnsupportedOp, needle = "gsS")

  test "(7) a store through the char formal into the element string: exact":
    check pinFind(secVOwn, tLabel("hit")).status == sxSat
    check pinFind(secVOwnNot, tLabel("hit")).status == sxUnsat
    check pinFind(secVKOwn, tLabel("hit")).status == sxSat
    check pinFind(secVKOwnNot, tLabel("hit")).status == sxUnsat
    check pinFind(secVOther, tLabel("hit")).status == sxSat
    check pinFind(secVOtherNot, tLabel("hit")).status == sxUnsat
    check pinFind(secAVOwn, tLabel("hit")).status == sxSat
    check pinFind(secAVOwnNot, tLabel("hit")).status == sxUnsat

  test "(5) a char formal passed on to a further callee: exact":
    check pinFind(strPassOwn, tLabel("hit")).status == sxSat
    check pinFind(strPassOwnNot, tLabel("hit")).status == sxUnsat
    pinDecline(strPassLit, declKey, feUnsupportedOp, needle = "gs")

  test "(6) ownership a term, proven owned on the path: exact":
    check pinFind(strTerm, tLabel("hit")).status == sxSat
    check pinFind(strTermNot, tLabel("hit")).status == sxUnsat
    pinDecline(strTermOpen, declKey, feUnsupportedOp, needle = "gs")
