## RFC-0016 INT-128 (soundness): the element of a string handed to a `var char`
## formal (`bump(h[k])`) is the string's character store: the callee's write
## reaches it. Owned origins are exact (`_new` sat, `_old` unsat, each
## confirmed against native by `pinExact`); a literal-backed string's write is
## a native SIGSEGV (INT-116): the walk takes it as the crash
## (`sxRaised(NilAccessDefect)`), judged against the crash-isolated native
## child by `pinExact` (a fault there agrees).
import std/unittest
import nelli
import nelli/symex
import ./s8cu_helpers

proc bump(c: var char) = inc c

let cell = cellKey(faGeneric, "int128/varchar")
let doms = sampled([-1, 0, 1, 2])

proc oStoreNew(k: int) =
  if k < 0 or k > 1: return
  var h = "ab"
  h[0] = 'a'
  let before = h[k]
  bump(h[k])
  if h[k] != before: symexTarget("new")
proc oStoreOld(k: int) =
  if k < 0 or k > 1: return
  var h = "ab"
  h[0] = 'a'
  let before = h[k]
  bump(h[k])
  if h[k] == before: symexTarget("old")
proc oNewStrNew(k: int) =
  if k < 0 or k > 1: return
  var h = newString(2)
  h[0] = '\0'
  let before = h[k]
  bump(h[k])
  if h[k] != before: symexTarget("new")
proc oNewStrOld(k: int) =
  if k < 0 or k > 1: return
  var h = newString(2)
  h[0] = '\0'
  let before = h[k]
  bump(h[k])
  if h[k] == before: symexTarget("old")
proc oConcatNew(k: int) =
  if k < 0 or k > 1: return
  let t = "b"
  var h = "a" & t
  let before = h[k]
  bump(h[k])
  if h[k] != before: symexTarget("new")
proc oConcatOld(k: int) =
  if k < 0 or k > 1: return
  let t = "b"
  var h = "a" & t
  let before = h[k]
  bump(h[k])
  if h[k] == before: symexTarget("old")
proc oCopyNew(k: int) =
  if k < 0 or k > 1: return
  var src = "ab"
  src[0] = 'a'
  var h = src
  h[1] = 'b'
  let before = h[k]
  bump(h[k])
  if h[k] != before: symexTarget("new")
proc oCopyOld(k: int) =
  if k < 0 or k > 1: return
  var src = "ab"
  src[0] = 'a'
  var h = src
  h[1] = 'b'
  let before = h[k]
  bump(h[k])
  if h[k] == before: symexTarget("old")

proc litNew(k: int) =
  if k < 0 or k > 1: return
  var h = "ab"
  bump(h[k])
  symexTarget("new")


type
  Obj = object
    f: string
  RObj = ref object
    f: string

proc bump2(c: var char) = bump(c)
proc bumpOA(c: var openArray[char]) = inc c[0]

proc fldNew(k: int) =
  if k < 0 or k > 1: return
  var o = Obj(f: "ab")
  o.f[0] = 'a'
  let before = o.f[k]
  bump(o.f[k])
  if o.f[k] != before: symexTarget("new")
proc fldOld(k: int) =
  if k < 0 or k > 1: return
  var o = Obj(f: "ab")
  o.f[0] = 'a'
  let before = o.f[k]
  bump(o.f[k])
  if o.f[k] == before: symexTarget("old")
proc elemNew(k: int) =
  if k < 0 or k > 1: return
  var q = @["ab", "cd"]
  q[0][0] = 'a'
  let before = q[0][k]
  bump(q[0][k])
  if q[0][k] != before: symexTarget("new")
proc elemOld(k: int) =
  if k < 0 or k > 1: return
  var q = @["ab", "cd"]
  q[0][0] = 'a'
  let before = q[0][k]
  bump(q[0][k])
  if q[0][k] == before: symexTarget("old")
proc nestNew(k: int) =
  if k < 0 or k > 1: return
  var h = "ab"
  h[0] = 'a'
  let before = h[k]
  bump2(h[k])
  if h[k] != before: symexTarget("new")
proc nestOld(k: int) =
  if k < 0 or k > 1: return
  var h = "ab"
  h[0] = 'a'
  let before = h[k]
  bump2(h[k])
  if h[k] == before: symexTarget("old")
proc oaNew(k: int) =
  if k < 0 or k > 1: return
  var h = "ab"
  h[0] = 'a'
  let before = h[0]
  bumpOA(h)
  if h[0] != before: symexTarget("new")
proc oaOld(k: int) =
  if k < 0 or k > 1: return
  var h = "ab"
  h[0] = 'a'
  let before = h[0]
  bumpOA(h)
  if h[0] == before: symexTarget("old")
proc refNew(k: int) =
  if k < 0 or k > 1: return
  var r = RObj(f: "ab")
  r.f[0] = 'a'
  let before = r.f[k]
  bump(r.f[k])
  if r.f[k] != before: symexTarget("new")
proc refOld(k: int) =
  if k < 0 or k > 1: return
  var r = RObj(f: "ab")
  r.f[0] = 'a'
  let before = r.f[k]
  bump(r.f[k])
  if r.f[k] == before: symexTarget("old")
proc swapNew(k: int) =
  if k < 0 or k > 1: return
  var a = "ab"
  var b = "cd"
  a[0] = 'a'
  b[0] = 'c'
  let before = a[k]
  swap(a[k], b[k])
  if a[k] != before: symexTarget("new")
proc swapOld(k: int) =
  if k < 0 or k > 1: return
  var a = "ab"
  var b = "cd"
  a[0] = 'a'
  b[0] = 'c'
  let before = a[k]
  swap(a[k], b[k])
  if a[k] == before: symexTarget("old")
proc litNested(k: int) =
  if k < 0 or k > 1: return
  var h = "ab"
  bump2(h[k])
  symexTarget("new")
proc litField(k: int) =
  if k < 0 or k > 1: return
  var o = Obj(f: "ab")
  bump(o.f[k])
  symexTarget("new")

suite "INT-128 var char write-back":
  test "owned after a store":
    check pinExact(oStoreNew, cell, tLabel("new"), doms).status == sxSat
    check pinExact(oStoreOld, cell, tLabel("old"), doms).status == sxUnsat
  test "newString":
    check pinExact(oNewStrNew, cell, tLabel("new"), doms).status == sxSat
    check pinExact(oNewStrOld, cell, tLabel("old"), doms).status == sxUnsat
  test "concat":
    check pinExact(oConcatNew, cell, tLabel("new"), doms).status == sxSat
    check pinExact(oConcatOld, cell, tLabel("old"), doms).status == sxUnsat
  test "copy":
    check pinExact(oCopyNew, cell, tLabel("new"), doms).status == sxSat
    check pinExact(oCopyOld, cell, tLabel("old"), doms).status == sxUnsat
  test "literal is the native crash":
    check pinExact(litNew, cell, tLabel("new"), doms).status == sxRaised
  test "field string o.f[k]":
    check pinExact(fldNew, cell, tLabel("new"), doms).status == sxSat
    check pinExact(fldOld, cell, tLabel("old"), doms).status == sxUnsat
  test "seq element q[0][k]":
    check pinExact(elemNew, cell, tLabel("new"), doms).status == sxSat
    check pinExact(elemOld, cell, tLabel("old"), doms).status == sxUnsat
  test "passed on to a nested callee":
    check pinExact(nestNew, cell, tLabel("new"), doms).status == sxSat
    check pinExact(nestOld, cell, tLabel("old"), doms).status == sxUnsat
  test "var openArray[char] over a string":
    check pinExact(oaNew, cell, tLabel("new"), doms).status == sxSat
    check pinExact(oaOld, cell, tLabel("old"), doms).status == sxUnsat
  test "ref object's string r.f[k]":
    check pinExact(refNew, cell, tLabel("new"), doms).status == sxSat
    check pinExact(refOld, cell, tLabel("old"), doms).status == sxUnsat
  test "swap across two strings":
    check pinExact(swapNew, cell, tLabel("new"), doms).status == sxSat
    check pinExact(swapOld, cell, tLabel("old"), doms).status == sxUnsat
  test "literal-backed, nested and field are the native crash":
    check pinExact(litNested, cell, tLabel("new"), doms).status == sxRaised
    check pinExact(litField, cell, tLabel("new"), doms).status == sxRaised
