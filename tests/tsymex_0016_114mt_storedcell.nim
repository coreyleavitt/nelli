## RFC-0016 slice 114mt: a read of a ref's field at the address the heap's
## last store wrote is that store's value (`storedAt`), so it asserts no
## well-formedness of the INPUT cell there. Every `o.f` read of an object the
## program built (`R(f: "ab")`) asserted `str.in_re (select heap_f ref) (re.*
## (re.range 0 255))` of a cell nothing read, and Z3's sequence solver took
## the regex on every query: the K8c `hoRef` string suite ran its targets
## 5-16 times slower than the same program over a local string.
##
## Pinned by cost, against the program's local twin: the walk of the two is
## the same but for where the string lives, so the ref program's Z3 units
## (`ownContextUnits`) are bounded by the local one's. Measured (Z3 5.1.0):
## before the fix, ref/local was 106.0M/12.0M units on `old` and 18.5M/5.9M
## on `aux` (24.6M/12.8M on `new`); after it 11.5M/12.0M, 6.4M/5.9M and
## 13.8M/12.8M. The bound is twice the local spend plus a fixed slack for
## the heap's own facts (`ref != nil`, the allocation's freshness).
##
## The input cell keeps its facts where the read IS of it: a ref parameter's
## string field is a byte string in the witness (`paramField`).
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/runtime
import nelli/smt/canonicalize
import ./s8cu_helpers

type R = ref object
  f: string

proc refInc(k: int) =
  if k < 0 or k > 1: return
  let o = R(f: "ab")
  o.f[0] = 'a'
  let before = o.f[k]
  let len0 = o.f.len
  inc(o.f[k])
  if o.f[k] != before: symexTarget("new")
  if o.f[k] == before: symexTarget("old")
  if o.f.len != len0: symexTarget("aux")

proc locInc(k: int) =
  if k < 0 or k > 1: return
  var h = "ab"
  h[0] = 'a'
  let before = h[k]
  let len0 = h.len
  inc(h[k])
  if h[k] != before: symexTarget("new")
  if h[k] == before: symexTarget("old")
  if h.len != len0: symexTarget("aux")

proc paramField(o: R) =
  if o != nil and o.f.len == 1 and o.f[0] == '\xfe': symexTarget("hi")

const slackUnits = 2_000_000
  ## The heap's own facts the local twin has none of; well under one
  ## regex-bearing query (several million units each before the fix).

template spend(body: untyped): int =
  block:
    let u0 = ownContextUnits
    body
    ownContextUnits - u0

suite "114mt: a read of a stored ref cell asserts no input-cell facts":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 972

  template twins(lab: static string; want: SymexStatusKind) =
    test "the ref program's " & lab & " target costs what the local one's does":
      var rs, ls: SymexStatusKind
      let refUnits = spend:
        let r = symexFind(refInc, tLabel(lab))
        rs = r.status
        if r.status == sxSat:
          check lab in nativeHits(refInc(r.witness[0]))   # native replay
      let locUnits = spend:
        ls = symexFind(locInc, tLabel(lab)).status
      echo "114mt ", lab, ": ref units=", refUnits, " local units=", locUnits
      check rs == want
      check ls == want
      check refUnits <= 2 * locUnits + slackUnits

  twins("new", sxSat)
  twins("old", sxUnsat)
  twins("aux", sxUnsat)

  test "a ref parameter's string field is still a byte string":
    let r = symexFind(paramField, tLabel("hi"))
    check r.status == sxSat
    if r.status == sxSat:
      let o = r.witness[0]
      check o != nil
      check o.f.len == 1
      check o.f[0] == '\xfe'
      check "hi" in nativeHits(paramField(o))   # native replay
