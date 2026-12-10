## RFC-0005 (soundness channels) slice S8bl, item 1 -- the guard against a
## silent no-op magic. A system magic with a `var` parameter that no parser
## arm models was registered with an EMPTY body before S8bl, so its write to
## the argument was dropped without a record. Every such magic is now either
## modelled or declined by name (`magicAxis`, `varMagicDecline`). This
## file scans the stdlib's system sources for `var`-parameter magics, so a
## toolchain that adds one fails here until it is classified.
import ./s8cu_helpers
import std/[unittest, os, strutils, compilesettings, sets]
import nelli
import nelli/symex
import nelli/smt/types
import nelli/smt/canonicalize
import nelli/smt/dsl_parser
import nelli/smt/admission   # ADM-1: `keys`
import nelli/smt/magic_rows  # K4a: the magic axis

const nimLib = querySetting(libPath)

proc scanVarParamMagics(file: string): seq[tuple[routine, magic: string]] =
  ## The `proc`/`func` declarations of `file` with a `magic` pragma and a
  ## `var` formal. A declaration is read from its keyword to its pragma's
  ## close (`.}`) or its body's `=`, at most eight lines on.
  let lines = readFile(file).splitLines
  var i = 0
  while i < lines.len:
    let l = lines[i].strip
    if l.startsWith("proc ") or l.startsWith("func "):
      var decl = l
      var j = i
      while ".}" notin decl and not decl.endsWith("=") and j < i + 8 and
            j + 1 < lines.len:
        inc j
        decl.add " " & lines[j].strip
      let mg = decl.find("magic: \"")
      let po = decl.find('(')
      let pc = decl.find(')')
      if mg >= 0 and po >= 0 and pc > po:
        let params = decl[po + 1 ..< pc]
        if (" " & params.replace(":", " ") & " ").contains(" var "):
          let start = mg + "magic: \"".len
          let magic = decl[start ..< decl.find('"', start)]
          let head = decl.split({' ', '(', '[', '*'})
          result.add (routine: head[1], magic: magic)
    inc i

type
  FinRef = ref object   # a finalizer with nothing to observe
    v: int
  FinObs = ref object   # a finalizer that writes a global
    v: int
var gFinObs = 0
proc finRef(x: FinRef) {.nimcall.} = discard
proc finObs(x: FinObs) {.nimcall.} = gFinObs = gFinObs + 1

proc pnew(x: int) =
  var p: FinRef
  new(p, finRef)
  if x == 1: symexTarget("new_finalizer")
proc pnewUnsat(x: int) =
  var p: FinRef
  new(p, finRef)
  if p.v != 0: symexTarget("new_finalizer")
proc pnewObserved(x: int) =
  var p: FinObs
  new(p, finObs)
  p = nil
  if gFinObs == 1 and x == 1: symexTarget("new_finalizer")

proc idx(i: int): int = i + 1

proc pswapImpure(x: int) =
  var a = [x, 1, 2]
  swap(a[idx(x and 1)], a[0])   # an index with a call: read once, not twice
  if a[0] == 1: symexTarget("swap_impure")
proc pswapImpureUnsat(x: int) =
  var a = [x, 1, 2]
  swap(a[idx(x and 1)], a[0])
  if a[0] == 3: symexTarget("swap_impure")

let newFinCell = cellKey(axMagic, "NewFinalize")
let swapCell = cellKey(axMagic, "Swap")
let scanDom = sampled([0, 1, 2, 3])

suite "S8bl (1): every system magic with a var parameter is classified":
  test "the scan sees the stdlib's var-parameter magics":
    var files = @[nimLib / "system.nim"]
    for f in walkFiles(nimLib / "system" / "*.nim"): files.add f
    var found: seq[tuple[routine, magic: string]]
    for f in files: found.add scanVarParamMagics(f)
    checkpoint $found
    var names: HashSet[string]
    for m in found: names.incl m.magic
    # Not vacuous: the scan finds the magics S8bl was written against.
    for m in ["Swap", "WasMoved", "Move", "SetLengthSeq", "SetLengthStr",
              "AppendStrCh", "AppendStrStr", "AppendSeqElem", "Inc", "Dec",
              "New", "NewSeq", "Asgn", "Incl", "Excl"]:
      checkpoint m
      check m in names
    var classified: HashSet[string]
    for m in magicAxis.keys: classified.incl m
    for m in found:
      checkpoint "unclassified var-parameter magic `" & m.routine &
                 "` (magic \"" & m.magic & "\"): add it to `magicAxis`"
      check m.magic in classified

  test "a declined magic is a decline that names it, never a no-op":
    # `new(p, finalizer)` with a finalizer that writes a global is observed
    # (it runs when the last reference goes): declined by name (PRC-19).
    pinDecline(pnewObserved, newFinCell, feUnsupportedOp,
               target = tLabel("new_finalizer"), needle = "`new(p, finalizer)`")

  test "a modelled var magic is exact, never a no-op (INT-108)":
    # INT-108: PRC-19 (walker 540) models `new(p, finalizer)` for a finalizer
    # with nothing to observe, and PRC-28 (walker 543) evaluates the call in
    # a `swap` index once, in order. Both were pinned as declines here and the
    # pins went stale; each is now exact, sat and refuting twin, both judged
    # against the native run.
    check pinExact(pnew, newFinCell, tLabel("new_finalizer"), scanDom).status == sxSat
    check pinExact(pnewUnsat, newFinCell, tLabel("new_finalizer"), scanDom).status == sxUnsat
    check pinExact(pswapImpure, swapCell, tLabel("swap_impure"), scanDom).status == sxSat
    check pinExact(pswapImpureUnsat, swapCell, tLabel("swap_impure"), scanDom).status == sxUnsat

  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 213
