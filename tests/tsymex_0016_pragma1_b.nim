## RFC-0016 Wave 5, PRAGMA-1 (part b) -- the parameter and routine cells of
## the pragma axis, and the cells no program carries (`never`: the toolchain
## rejects the pragma at that place).
import std/[unittest, os, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

# --- parameters ----------------------------------------------------------------
type P1Big = object
  a, b, c, d: int

proc byCopyInt(x {.bycopy.}: int): int = x + 1
proc byCopyBig(x {.bycopy.}: P1Big): int = x.a + x.d
proc byRefInt(x {.byref.}: int): int = x + 1
proc noAliasInt(x {.noalias.}: ptr int): int = x[] + 1

proc pByCopyInt(k: int) =
  if byCopyInt(k) == 4: symexTarget("hit")
proc pByCopyBig(k: int) =
  let o = P1Big(a: k, d: 1)
  if byCopyBig(o) == 4: symexTarget("hit")
proc pByRef(k: int) =
  if byRefInt(k) == 4: symexTarget("hit")
proc pNoAlias(k: int) =
  var v = k
  if noAliasInt(addr v) == 4: symexTarget("hit")

# --- routines ------------------------------------------------------------------
# `__declspec(naked)` is not accepted for x64 by cl.exe (C4235): no vcc build
# carries it (the cell is allowlisted on that row)
when not defined(vcc):
  proc rAsmNoStackFrame(x: int) {.asmNoStackFrame.} = discard
proc rVarargs(x: int): int {.varargs.} = x
# the name is a compiler proc of `system` (the compiler looks it up by name)
proc chckRange64(i, a, b: int64): int64 {.importCompilerProc.}

when not defined(vcc):
  proc tAsmNoStackFrame(k: int) =
    rAsmNoStackFrame(k)
    if k == 3: symexTarget("hit")
proc tVarargs(k: int) =
  if rVarargs(k) == 3: symexTarget("hit")
proc tImportCompilerProc(k: int) =
  if chckRange64(int64(k), 0, 9) == 3: symexTarget("hit")

# `constructor` is C++ only ("constructor procs are only supported in C++"):
# the cell is a cell of the cpp rows (`pragmaBackend`)
when defined(cpp):
  type P1Obj {.exportc.} = object
    x: cint
  proc p1Make(x: cint): P1Obj {.constructor.} = result.x = x
  proc tConstructor(k: int) =
    if p1Make(cint(k)).x == 3: symexTarget("hit")

suite "RFC-0016 PRAGMA-1: parameter and routine pragmas":
  test "param/bycopy is exact over a scalar":
    discard pinExact(pByCopyInt, cellKey(axPragma, "param/bycopy"))
  test "param/bycopy is exact over a record":
    discard pinExact(pByCopyBig, cellKey(axPragma, "param/bycopy"))
  test "param/byref declines":
    pinDecline(pByRef, cellKey(axPragma, "param/byref"), feUnsupportedOp,
               needle = "byref")
  test "param/noalias declines":
    pinDecline(pNoAlias, cellKey(axPragma, "param/noalias"), feUnsupportedOp,
               needle = "noalias")
  when not defined(vcc):
    test "routine/asmNoStackFrame declines":
      pinDecline(tAsmNoStackFrame, cellKey(axPragma, "routine/asmNoStackFrame"),
                 feUnsupportedOp, needle = "asmNoStackFrame")
  when defined(cpp):
    test "routine/constructor declines":
      pinDecline(tConstructor, cellKey(axPragma, "routine/constructor"),
                 feUnsupportedOp, needle = "constructor")
  test "routine/varargs declines":
    pinDecline(tVarargs, cellKey(axPragma, "routine/varargs"),
               feUnsupportedOp, needle = "varargs")
  test "routine/importCompilerProc declines":
    pinDecline(tImportCompilerProc,
               cellKey(axPragma, "routine/importCompilerProc"),
               feUnsupportedOp, needle = "importCompilerProc")

  test "never: Nim rejects these pragmas at their place":
    block:
      let c = compiles((block:
        var x {.bitsize: 3.}: int
        discard x))
      pinNever(cellKey(axPragma, "local/bitsize"), not c,
               "`{.bitsize.}` on a local: invalid pragma")
    block:
      let c = compiles((block:
        var x {.size: 4.} = 1
        discard x))
      pinNever(cellKey(axPragma, "local/size"), not c,
               "`{.size.}` on a local: invalid pragma")
    block:
      let c = compiles((block:
        var x = 1
        var x {.redefine.} = 2
        discard x))
      pinNever(cellKey(axPragma, "local/redefine"), not c,
               "`{.redefine.}` on a local: invalid pragma")
    block:
      let c = compiles((proc (x: int): int {.emit: "".} = x))
      pinNever(cellKey(axPragma, "routine/emit"), not c,
               "`{.emit.}` on a routine: invalid pragma (a statement pragma)")
