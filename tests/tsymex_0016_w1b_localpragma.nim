## RFC-0016 W1-b -- a local pragma outside the allowlist declines
## `feLocalPragma` (W-02). `{.cursor.}` makes the local share the source's
## memory, which the walk modelled as a copy: the verdict was a trusted false
## pair. PRC-39 models the alias (`tsymex_0016_prc39_cursor_alias`, `_moves`, `_paths`): the two cursor
## shapes here are exact now. `noinit` and `global` stay modelled.
import std/[unittest, os, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

var gs: seq[int]

proc varCursor(k: int) =
  gs = @[k]
  var c {.cursor.} = gs
  gs[0] = 9
  if c[0] == 9: symexTarget("shared")

proc letCursor(k: int) =
  gs = @[k]
  let c {.cursor.} = gs
  gs[0] = 9
  if c[0] == 9: symexTarget("shared")

proc alignedSut(k: int) =
  var x {.codegenDecl: "$# $#".} = k
  if x == 7: symexTarget("hit")

proc noinitSut(k: int) =
  var x {.noinit.}: int
  x = k
  if x == 7: symexTarget("hit")

var gcount {.global.}: int
proc globalSut(k: int) =
  var seen {.global.} = 0
  if k == 3 and seen == 0: symexTarget("hit")

suite "RFC-0016 W1-b: local pragmas":
  test "the walker version floor":
    check parseInt(symexWalkerVersion) >= 275

  test "native: a cursor aliases the source, so the write shows through":
    for k in [-5, 0, 3, 9]:
      check "shared" in nativeRun(varCursor(k)).hits
      check "shared" in nativeRun(letCursor(k)).hits

  test "a var cursor over a global is exact (PRC-39)":
    discard pinExact(varCursor, cellKey(axPragma, "local/cursor"))

  test "a let cursor over a global is exact (PRC-39)":
    discard pinExact(letCursor, cellKey(axPragma, "local/cursor"))

  test "a pragma outside the allowlist still names itself":
    let r = symexFind(alignedSut, tLabel("hit"), pinSettingsConst)
    check "codegenDecl" in show(r.errors)

  test "noinit (written before read) is unchanged":
    discard pinExact(noinitSut, cellKey(axPragma, "local/noinit"))

  test "global is unchanged":
    discard pinExact(globalSut, cellKey(axPragma, "local/global"))
