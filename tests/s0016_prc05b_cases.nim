## RFC-0016 PRC-05b. The cases `tsymex_0016_prc05b_orc` and
## `tsymex_0016_prc05b_arc` pin, one file per memory manager (each with its
## `.nim.cfg`), so no test branches on the build. Included, never compiled
## alone.
##
## `let c = s` over memory (a seq, a string, a Table, an object holding one)
## that is written while `c` is read. Under orc and arc `c` is a cursor only
## when cursor inference proves it (Nim 2.2.10 `compiler/varpartitions.nim`):
## never over a global (`deps`, "do not borrow from a global variable"), and
## over a routine's `var` only when nothing writes it while `c` lives
## (`isReassigned`, `dangerousMutation`). So a write by name is never read
## through `c`: it is a copy at the `let`. Measured natively (c; default,
## `-d:release`, `-d:danger`): every case below reads the old value. Each
## case has a sat twin (`old`, the value at the `let`) and a refuting twin
## (`new`, the written 99). Over a by-value formal `c` is a cursor and shares
## the caller's memory, which a write by another name reaches: declined.
import std/[unittest, strutils, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05b")

type H = object
  s: seq[int]

var gs: seq[int]
var gh: H
var gstr: string
var gt: Table[string, int]

template guardN(): untyped {.dirty.} =
  if n > 100 or n < -100 or n == 99: return

proc wg() = gs[0] = 99
proc mut(x: var seq[int]) = x[0] = 99

proc gCallee(n: int) =
  guardN()
  gs = @[n]
  let c = gs
  wg()
  if c[0] == n: symexTarget("old")
  if c[0] == 99: symexTarget("new")
proc gDirect(n: int) =
  guardN()
  gs = @[n]
  let c = gs
  gs[0] = 99
  if c[0] == n: symexTarget("old")
  if c[0] == 99: symexTarget("new")
proc gField(n: int) =
  guardN()
  gh = H(s: @[n])
  let c = gh.s
  gh.s[0] = 99
  if c[0] == n: symexTarget("old")
  if c[0] == 99: symexTarget("new")
proc gHolder(n: int) =
  guardN()
  gh = H(s: @[n])
  let c = gh
  gh.s[0] = 99
  if c.s[0] == n: symexTarget("old")
  if c.s[0] == 99: symexTarget("new")
proc gString(n: int) =
  guardN()
  gstr = "a" & $n
  let c = gstr
  gstr[0] = 'z'
  if c[0] == 'a': symexTarget("old")
  if c[0] == 'z': symexTarget("new")
proc gTab(n: int) =
  guardN()
  gt = {"a": n}.toTable
  let c = gt
  gt["a"] = 99
  if c["a"] == n: symexTarget("old")
  if c["a"] == 99: symexTarget("new")
proc lDirect(n: int) =
  guardN()
  var s = @[n]
  let c = s
  s[0] = 99
  if c[0] == n: symexTarget("old")
  if c[0] == 99: symexTarget("new")
proc lVarArg(n: int) =
  guardN()
  var s = @[n]
  let c = s
  mut(s)
  if c[0] == n: symexTarget("old")
  if c[0] == 99: symexTarget("new")
proc lWhole(n: int) =
  guardN()
  var s = @[n]
  let c = s
  s = @[99]
  if c[0] == n: symexTarget("old")
  if c[0] == 99: symexTarget("new")
proc lAdd(n: int) =
  guardN()
  var s = @[n]
  let c = s
  s.add 5
  s[0] = 99
  if c[0] == n and c.len == 1: symexTarget("old")
  if c[0] == 99: symexTarget("new")
proc lElem(n: int) =
  guardN()
  var s = @[@[n]]
  let c = s[0]
  s[0][0] = 99
  if c[0] == n: symexTarget("old")
  if c[0] == 99: symexTarget("new")
proc lHolder(n: int) =
  guardN()
  var h = H(s: @[n])
  let c = h
  h.s[0] = 99
  if c.s[0] == n: symexTarget("old")
  if c.s[0] == 99: symexTarget("new")
proc lTab(n: int) =
  guardN()
  var t = {"a": n}.toTable
  let c = t
  t["a"] = 99
  if c["a"] == n: symexTarget("old")
  if c["a"] == 99: symexTarget("new")
proc lString(n: int) =
  guardN()
  var st = "a" & $n
  let c = st
  st[0] = 'z'
  if c[0] == 'a': symexTarget("old")
  if c[0] == 'z': symexTarget("new")

# Declined by design: a by-value formal is a cursor and shares the caller's
# memory (PRC-05e owns the pointer-write form).
proc letFormal(s: seq[int]) =
  let c = s
  gs[0] = 99
  if c[0] == 99: symexTarget("new")
proc fFormal(n: int) =
  guardN()
  gs = @[n]
  letFormal(gs)

template twins(p: untyped) =
  check pinFind(p, tLabel("old")).status == sxSat
  check pinFind(p, tLabel("new")).status == sxUnsat

proc prc05bSuite*(mmName: string) =
  suite "PRC-05b: a `let` over memory written while it is read (" & mmName & ")":
    test "walker version floor":
      check parseInt(symexWalkerVersion) >= 738
    test "a global: never a cursor, a copy at the `let`":
      twins(gCallee)
      twins(gDirect)
      twins(gField)
      twins(gHolder)
      twins(gString)
      twins(gTab)
    test "a routine's `var` written while `c` lives: a copy at the `let`":
      twins(lDirect)
      twins(lVarArg)
      twins(lWhole)
      twins(lAdd)
      twins(lElem)
      twins(lHolder)
      twins(lTab)
      twins(lString)
    test "a by-value formal: a cursor sharing the caller's memory, declined":
      pinDecline(fFormal, declKey, feUnsupportedOp, needle = "memory")
