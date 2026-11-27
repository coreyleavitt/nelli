## RFC-0016 W4 (SND-13, the order rule). Templates and macros whose expansion
## moves the check-option stack at the module's level of the module that
## calls them (`tsymex_0016_w4_order`). They live in a module of their own:
## the check scan reads a push in a template's text as a possible state of
## its own module's positions, and the order rule (`expHiddenPushBefore`) is
## what must catch a push whose text is in another module.

import std/macros

type RX* = range[0 .. 10]

template pushOffT*() =
  ## A push with no pop of its own text: the caller's stack keeps it.
  {.push rangeChecks: off.}

template popT*() =
  ## A pop of the caller's push.
  {.pop.}

template rangeOffX*(body: untyped) =
  ## Balanced: every pop of its text matches a push of its text, and none
  ## stays open. Transparent to the order rule.
  {.push rangeChecks: off.}
  body
  {.pop.}

template mkHitX*(name: untyped) =
  ## A routine the caller names: its definition's text is this module's, its
  ## name's position the caller's.
  proc name(v: int) =
    if int(RX(v)) == 300: symexTarget("hit")

macro pushOffS*(): untyped =
  ## A macro-built push: no pragma stands in any text the scan reads.
  parseStmt("{.push " & "rangeChecks: off.}")

macro popS*(): untyped =
  parseStmt("{.pop.}")

macro pushTwiceS*(): untyped =
  ## Two pushes: one written `{.pop.}` leaves one in force.
  parseStmt("{.push " & "rangeChecks: off.}\n{.push " & "rangeChecks: off.}")
