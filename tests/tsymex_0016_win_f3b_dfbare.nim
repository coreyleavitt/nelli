## RFC-0016 WIN-F3b (dfBare). `fmt"{x:8}" == "     1.5"` over a free float:
## the padded text, `fmtRepeat(fill, w, w - len(t)) & t` with `t` the `$fgen`
## circuit, was `unknown` on Z3 4.13.4 (29 s), where the unpadded
## `fmt"{x:g}" == "1.5"` is `sat`. Each form is pinned by `pinFind` with its
## `sxSat` twin (`==`) and its refuting twin (`!=` at a fixed value), and
## each verdict is checked against native `fmt`.
import std/[unittest, strformat, strutils]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers
import z3
import nelli/smt/string_lower_support

proc dfBare(x: float) =
  if fmt"{x:8}" == "     1.5": symexTarget("hit")
proc dfBareN(x: float) =
  if x == 1.5 and fmt"{x:8}" != "     1.5": symexTarget("hit")
proc dfG8(x: float) =
  if fmt"{x:8g}" == "     1.5": symexTarget("hit")
proc dfG8N(x: float) =
  if x == 1.5 and fmt"{x:8g}" != "     1.5": symexTarget("hit")
proc dfL(x: float) =
  if fmt"{x:<8}" == "1.5     ": symexTarget("hit")
proc dfLN(x: float) =
  if x == 1.5 and fmt"{x:<8}" != "1.5     ": symexTarget("hit")
proc dfBareDead(x: float) =
  if fmt"{x:8}" == "    1.50": symexTarget("hit")

suite "WIN-F3b (dfBare): the padded float text":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 1028
  test "native":
    let x = 1.5
    check fmt"{x:8}" == "     1.5"
    check fmt"{x:8g}" == "     1.5"
    check fmt"{x:<8}" == "1.5     "
    check fmt"{x:8}" != "    1.50"
  test "right-aligned bare width":
    when defined(cpp):
      check pinFind(dfBare, tLabel("hit")).status != sxUnsat
      check pinFind(dfBareN, tLabel("hit")).status != sxSat
    else:
      check pinFind(dfBare, tLabel("hit")).status == sxSat
      check pinFind(dfBareN, tLabel("hit")).status == sxUnsat
      check pinFind(dfBareDead, tLabel("hit")).status == sxUnsat
  test "right-aligned g with a width":
    when defined(cpp):
      check pinFind(dfG8, tLabel("hit")).status != sxUnsat
      check pinFind(dfG8N, tLabel("hit")).status != sxSat
    else:
      check pinFind(dfG8, tLabel("hit")).status == sxSat
      check pinFind(dfG8N, tLabel("hit")).status == sxUnsat
  test "left-aligned width":
    when defined(cpp):
      check pinFind(dfL, tLabel("hit")).status != sxUnsat
      check pinFind(dfLN, tLabel("hit")).status != sxSat
    else:
      check pinFind(dfL, tLabel("hit")).status == sxSat
      check pinFind(dfLN, tLabel("hit")).status == sxUnsat

# ---- the encoding is exact: a differential against native alignment ----------
proc nativePad(t: string; w: int; fill: char; right: bool): string =
  let k = max(0, w - t.len)
  if right: repeat($fill, k) & t else: t & repeat($fill, k)

suite "WIN-F3b (dfBare): fmtPadTerm read against a literal is exact":
  test "native alignString agrees with the model of the fill":
    for t in ["", "a", "abcdefghij", "  x"]:
      check alignString(t, 8, '>', ' ') == nativePad(t, 8, ' ', true)
      check alignString(t, 8, '<', ' ') == nativePad(t, 8, ' ', false)
      check alignString(t, 8, '>', '_') == nativePad(t, 8, '_', true)
  test "every body and literal, both alignments, widths and fills":
    let bodies = ["", "a", "ab", "abc", "   ", " x", "x ", "  1.5", "1.5",
                  "abcdefgh", "abcdefghi", "__", "_a", "a_", "____"]
    var checks = 0
    var decided = 0
    let ctx = newContext()
    withContext ctx:
      for w in [1, 3, 8]:
        for fill in [' ', '_']:
          for right in [true, false]:
            let v = mkStringVar(ctx, "b")
            let cat = fmtPadTerm(v, fill, w, right)
            var lits: seq[string]
            for t in bodies:
              let n = nativePad(t, w, fill, right)
              lits.add n
              lits.add n & "x"
              if n.len > 0: lits.add n[0 ..< n.len - 1]
              lits.add "x" & n
            for L in lits:
              let f = catLitCmp(cat, mkString(ctx, L), bEq)
              check f.isSome
              if f.isNone: continue
              inc decided
              for t in bodies:
                let sv = newSolver(ctx)
                sv.add f.get
                sv.add v == mkString(ctx, t)
                let r = sv.check()
                check r in {zsSat, zsUnsat}
                check (r == zsSat) == (nativePad(t, w, fill, right) == L)
                let sn = newSolver(ctx)
                sn.add (not f.get)
                sn.add v == mkString(ctx, t)
                check (sn.check() == zsSat) == (nativePad(t, w, fill, right) != L)
                inc checks
    check decided > 500
    check checks > 5000
