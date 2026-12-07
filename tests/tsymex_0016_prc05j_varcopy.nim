## RFC-0016 PRC-05j. A callee that receives an `mpairs` view and its Table and
## holds the Table in a local. `var c = t` is a copy on every setting: the
## view's write (`v = 77`) after the copy point is not seen through `c`, and
## `c`'s own write is not seen by the view or the caller's Table. `let c = t`
## over a formal is a cursor under orc and arc (cursor inference, `deps`
## l. 675: a formal is borrowed from), so it shares the caller's memory: that
## stays declined (`bindsViewWhole`, "holding the whole of one").
##
## Measured natively (c and cpp; orc and arc; default, `-d:release`,
## `-d:danger`, 12 settings, identical): with the caller's entry 5,
## `var c = t; v = 77; c[k]` reads 5, then `c[k] = 1` leaves the view and the
## caller's Table at 77 (by-value and `var` Table formal alike); `let c = t;
## v = 77; c[k]` reads 77.
import std/[unittest, strutils, tables]
import nelli
import nelli/symex
import nelli/smt/types
import nelli/smt/canonicalize
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05j")

template guardT(): untyped {.dirty.} =
  if t0.len != 1 or "a" notin t0: return
  let x = t0["a"]
  if x > 100 or x < -100 or x == 77 or x == 1: return

# ---- behaviour 1: a mutated `var` copy, a by-value Table formal -----------
proc tcv(v: var int; t: Table[string, int]; k: string): int =
  var c = t
  v = 77
  result = c[k]
  c[k] = 1
proc varByVal(t0: Table[string, int]) =
  guardT()
  var t = t0
  for k, v in t.mpairs:
    let r = tcv(v, t, k)
    if r == x: symexTarget("old")
    if r == 77: symexTarget("new")
    if v == 77: symexTarget("viewSeen")
    if v == 1: symexTarget("copyLeak")
  if t["a"] == 77: symexTarget("tabSeen")
  if t["a"] == 1: symexTarget("tabLeak")

# ---- behaviour 1: a `var` Table formal ---------------------------------------
proc tcw(v: var int; t: var Table[string, int]; k: string): int =
  var c = t
  v = 77
  result = c[k]
  c[k] = 1
proc varByVar(t0: Table[string, int]) =
  guardT()
  var t = t0
  for k, v in t.mpairs:
    let r = tcw(v, t, k)
    if r == x: symexTarget("old")
    if r == 77: symexTarget("new")
  if t["a"] == 77: symexTarget("tabSeen")
  if t["a"] == 1: symexTarget("tabLeak")

# ---- behaviour 3: `c` read after the view's write and after its own ---------
proc tcr(v: var int; t: Table[string, int]; k: string): int =
  var c = t
  v = 77
  c[k] = c[k] + 1
  c[k]
proc readAfter(t0: Table[string, int]) =
  guardT()
  var t = t0
  for k, v in t.mpairs:
    let r = tcr(v, t, k)
    if r == x + 1: symexTarget("old")
    if r == 78: symexTarget("new")

# ---- behaviour 2: a `let` over a formal is a cursor --------------------------
proc tcl(v: var int; t: Table[string, int]; k: string): int =
  let c = t
  v = 77
  c[k]
proc letCursor(t0: Table[string, int]) =
  guardT()
  var t = t0
  for k, v in t.mpairs:
    if tcl(v, t, k) == 77: symexTarget("hit")

suite "PRC-05j: a callee's local copy of the Table under a view":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 774

  test "a `var` binding and a `let` binding have different cache keys":
    let v = canonicalize(mkLet("c", tInt(), mkIntLit(1), isVarCopy = true))
    let l = canonicalize(mkLet("c", tInt(), mkIntLit(1)))
    check v != l

  test "a mutated `var` copy, by-value Table formal: exact":
    check pinFind(varByVal, tLabel("old")).status == sxSat
    check pinFind(varByVal, tLabel("new")).status == sxUnsat
    check pinFind(varByVal, tLabel("viewSeen")).status == sxSat
    check pinFind(varByVal, tLabel("copyLeak")).status == sxUnsat
    check pinFind(varByVal, tLabel("tabSeen")).status == sxSat
    check pinFind(varByVal, tLabel("tabLeak")).status == sxUnsat

  test "a mutated `var` copy, `var` Table formal: exact":
    check pinFind(varByVar, tLabel("old")).status == sxSat
    check pinFind(varByVar, tLabel("new")).status == sxUnsat
    check pinFind(varByVar, tLabel("tabSeen")).status == sxSat
    check pinFind(varByVar, tLabel("tabLeak")).status == sxUnsat

  test "the copy read after the view's write holds the copy point's value":
    check pinFind(readAfter, tLabel("old")).status == sxSat
    check pinFind(readAfter, tLabel("new")).status == sxUnsat

  test "a `let` over a formal (a cursor) stays declined":
    pinDecline(letCursor, declKey, feUnsupportedOp,
               needle = "holding the whole of one")
