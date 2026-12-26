## RFC-0016 Wave 5, PRAGMA-1 -- one pin per cell of the pragma axis the
## allowlist held (`tests/0016-allowlist/pragma.txt`). A cell is exact where
## the pragma changes no value a single-threaded walk computes (native replay
## agrees), a decline where the pragma needs memory or code the walk cannot
## see, and a `never` where the toolchain rejects the program that would carry
## it.
import std/[unittest, os, strutils, locks, decls]
import nelli
import nelli/symex
import nelli/smt/pragmaaxes
import ./s8cu_helpers

var gLock: Lock

# --- locals: transparent -----------------------------------------------------
proc lAlign(k: int) =
  var x {.align: 16.} = k
  if x == 3: symexTarget("hit")
proc lDeprecated(k: int) =
  var x {.deprecated.} = k
  if x == 3: symexTarget("hit")
proc lRegister(k: int) =
  var x {.register.} = k
  if x == 3: symexTarget("hit")
proc lVolatile(k: int) =
  var x {.volatile.} = k
  if x == 3: symexTarget("hit")
proc lGuard(k: int) =
  var x {.guard: gLock.} = k
  if x == 3: symexTarget("hit")
proc lCompileTime(k: int) =
  var x {.compileTime.} = 4
  if k == 3: symexTarget("hit")
proc lByaddr(k: int) =
  var y = k
  var x {.byaddr.} = y
  y = y + 1
  if x == 4: symexTarget("hit")

# --- locals: declined --------------------------------------------------------
proc lCodegenDecl(k: int) =
  var x {.codegenDecl: "$# $#".} = k
  if x == 3: symexTarget("hit")
proc lExportc(k: int) =
  var x {.exportc: "p1_lexportc".} = k
  if x == 3: symexTarget("hit")
proc lExtern(k: int) =
  var x {.extern: "p1_lextern".} = k
  if x == 3: symexTarget("hit")
proc lNodecl(k: int) =
  var x {.nodecl.} = k
  if x == 3: symexTarget("hit")
proc lHeader(k: int) =
  var x {.header: "<stdio.h>".} = k
  if x == 3: symexTarget("hit")
proc lImportc(k: int) =
  var x {.importc: "errno", header: "<errno.h>".}: cint
  x = cint(k)
  if x == 3: symexTarget("hit")
proc lDynlib(k: int) =
  # The C name is this test's own, not a CRT export: a local importc var is
  # declared in C under its importc name, and `_environ` is a macro of the
  # Windows CRT (`__p__environ()`), so the declaration failed to compile there.
  # mingw and MSVC alike; the cell only pins the dynlib decline, so any name
  # no CRT header defines works (wip/w6-f1c's WIN-C and wip/w7-pragma1 each
  # made this fix).
  var x {.importc: "p1_dynvar", dynlib: "(msvcrt.dll|libc.so.6)".}: pointer
  if k == 3 and x == nil: symexTarget("hit")
proc lThreadvar(k: int) =
  var x {.threadvar.}: int
  x = k
  if x == 3: symexTarget("hit")

suite "RFC-0016 PRAGMA-1: local pragmas":
  test "the walker version floor":
    check parseInt(symexWalkerVersion) >= 519

  test "local/align is exact":
    discard pinExact(lAlign, cellKey(axPragma, "local/align"))
  test "local/deprecated is exact":
    discard pinExact(lDeprecated, cellKey(axPragma, "local/deprecated"))
  test "local/register is exact":
    discard pinExact(lRegister, cellKey(axPragma, "local/register"))
  test "local/volatile is exact":
    discard pinExact(lVolatile, cellKey(axPragma, "local/volatile"))
  test "local/guard is exact":
    discard pinExact(lGuard, cellKey(axPragma, "local/guard"))
  test "local/compileTime is exact":
    discard pinExact(lCompileTime, cellKey(axPragma, "local/compileTime"))
  test "local/byaddr is exact":
    discard pinExact(lByaddr, cellKey(axPragma, "local/byaddr"))

  test "local/codegenDecl declines":
    pinDecline(lCodegenDecl, cellKey(axPragma, "local/codegenDecl"),
               feLocalPragma, needle = "codegenDecl")
  test "local/exportc declines":
    pinDecline(lExportc, cellKey(axPragma, "local/exportc"),
               feLocalPragma, needle = "exportc")
  test "local/extern declines":
    pinDecline(lExtern, cellKey(axPragma, "local/extern"),
               feLocalPragma, needle = "extern")
  test "local/nodecl declines":
    pinDecline(lNodecl, cellKey(axPragma, "local/nodecl"),
               feLocalPragma, needle = "nodecl")
  test "local/header declines":
    pinDecline(lHeader, cellKey(axPragma, "local/header"),
               feLocalPragma, needle = "header")
  test "local/importc declines":
    pinDecline(lImportc, cellKey(axPragma, "local/importc"),
               feLocalPragma, needle = "importc")
  test "local/dynlib declines":
    pinDecline(lDynlib, cellKey(axPragma, "local/dynlib"),
               feLocalPragma, needle = "dynlib")
  test "local/threadvar declines":
    pinDecline(lThreadvar, cellKey(axPragma, "local/threadvar"),
               feLocalPragma, needle = "threadvar")

suite "RFC-0016 PRAGMA-1: a pragma Nim rejects is not a cell":
  ## `bitsize` and `size` are field and type pragmas, `redefine` is not a local
  ## pragma, `emit` is a statement pragma: the compiler refuses each at the
  ## place, so no program carries it and the axis has no row for it (it was a
  ## `never` row of reason `nrPlatform`, which misstates why).
  test "local/bitsize is rejected on a local":
    check not compiles((block:
      var x {.bitsize: 3.}: int
      discard x))
  test "local/size is rejected on a local":
    check not compiles((block:
      var x {.size: 4.} = 1
      discard x))
  test "local/redefine is rejected on a local":
    check not compiles((block:
      var x = 1
      var x {.redefine.} = 2
      discard x))
  test "routine/emit is rejected on a routine":
    check not compiles((proc (x: int): int {.emit: "".} = x))
  test "the axis holds no row for any of the four":
    var have: seq[string]
    for c in pragmaAxis.cells: have.add render(c.cell)
    for k in ["local/bitsize", "local/size", "local/redefine", "routine/emit"]:
      check ("pragma:" & k) notin have
