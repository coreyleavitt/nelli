## RFC-0016 slice 114ac': a table loop's iteration checks stay emitted when
## the body may write the table without naming it.
##
## 114ac' drops the iterator's length assert and the key-removal check of a
## `for` over a table variable whose body cannot write it
## (`bodyKeepsContainer`, over `mayWriteRoot`). That is sound only while no
## write can reach the table through another name: a closure capturing it,
## a callee reaching a global by name, a `var` formal, a `ptr` from `addr`,
## or a second ref to the object holding it. Each body below inserts a key
## through such an alias, so the native run raises the iterator's
## `AssertionDefect` (the length changed) at the first iteration and the
## label after the loop is unreachable. The symbolic side must not claim it.

import std/[unittest, strutils, tables]
import nelli
import nelli/symex

proc show(errs: seq[SymexErrorInfo]): string =
  var parts: seq[string]
  for e in errs: parts.add $e.kind & "/" & $e.severity & ": " & e.msg
  "[" & parts.join(", ") & "]"

template raisesNative(call: untyped): bool =
  block:
    var raised = false
    symexCaptureBegin()
    try: call
    except AssertionDefect: raised = true
    discard symexCaptureEnd()
    raised

# A closure capturing the table, called from the body.
proc viaClosure(t0: Table[string, int]) =
  if t0.len != 1 or t0.hasKey("zz"): return
  var t = t0
  let bump = proc () = t["zz"] = 1
  for k in t.keys:
    bump()
  symexTarget("after_closure")

# A nested routine capturing the table by name.
proc viaNested(t0: Table[string, int]) =
  if t0.len != 1 or t0.hasKey("zz"): return
  var t = t0
  proc bump() = t["zz"] = 1
  for k in t.keys:
    bump()
  symexTarget("after_nested")

# A module global written by a callee that names it.
var gTab: Table[string, int]
proc bumpGlobal() = gTab["zz"] = 1
proc viaGlobal(t0: Table[string, int]) =
  if t0.len != 1 or t0.hasKey("zz"): return
  gTab = t0
  for k in gTab.keys:
    bumpGlobal()
  symexTarget("after_global")

# A `var` formal of a called proc.
proc addZ(t: var Table[string, int]) = t["zz"] = 1
proc viaVarFormal(t0: Table[string, int]) =
  if t0.len != 1 or t0.hasKey("zz"): return
  var t = t0
  for k in t.keys:
    addZ(t)
  symexTarget("after_varformal")

# A `ptr` taken before the loop.
proc viaPtr(t0: Table[string, int]) =
  if t0.len != 1 or t0.hasKey("zz"): return
  var t = t0
  let p = addr t
  for k in t.keys:
    p[]["zz"] = 1
  symexTarget("after_ptr")

# A second ref to the object holding the table.
type Box = ref object
  t: Table[string, int]
proc viaRefAlias(t0: Table[string, int]) =
  if t0.len != 1 or t0.hasKey("zz"): return
  let b = Box(t: t0)
  let c = b
  for k in b.t.keys:
    c.t["zz"] = 1
  symexTarget("after_refalias")

proc one(): Table[string, int] =
  result = initTable[string, int]()
  result["a"] = 1

template noClaim(fn: untyped; label: string) =
  let r = symexFind(fn, tLabel(label))
  checkpoint $r.status & " " & show(r.errors)
  check r.status != sxSat

template raisesFirst(fn: untyped; label: string) =
  ## The scan answered "may write": the length assert is emitted and its
  ## `AssertionDefect` is the path's end (`sxRaised`), as natively.
  let r = symexFind(fn, tLabel(label))
  checkpoint $r.status & " " & show(r.errors)
  check r.status == sxRaised

suite "114ac': the native run raises the length assert through each alias":

  test "every shape raises at the first iteration":
    check raisesNative(viaClosure(one()))
    check raisesNative(viaNested(one()))
    check raisesNative(viaGlobal(one()))
    check raisesNative(viaVarFormal(one()))
    check raisesNative(viaPtr(one()))
    check raisesNative(viaRefAlias(one()))

suite "114ac': a write through an alias keeps the iteration checks":

  test "a closure capturing the table":
    raisesFirst(viaClosure, "after_closure")

  test "a nested routine capturing the table":
    raisesFirst(viaNested, "after_nested")

  test "a global written by a callee":
    raisesFirst(viaGlobal, "after_global")

  test "a `var` formal of a callee":
    raisesFirst(viaVarFormal, "after_varformal")

  test "a `ptr` taken before the loop":
    # `addr` of a Table declines before the loop (RFC-0005 S8ax): no claim.
    noClaim(viaPtr, "after_ptr")

  test "a second ref to the object holding the table":
    raisesFirst(viaRefAlias, "after_refalias")
