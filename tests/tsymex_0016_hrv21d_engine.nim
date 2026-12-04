## RFC-0016 HRV-21d -- a whole-object write of an exception object.
##
## Native (Nim 2.2.10, c and cpp, one forked child per shape): `x[] = h[]`
## copies `h`'s type header into the object `x` points to, so a later
## `raise` of any reference to that object raises `h`'s type. Measured
## through the local itself, a `let` and a `var` copy, a ref field, a seq
## element, a callee's by-value `ref` formal, an `except ... as e` binding,
## `getCurrentException()` and a bare `raise` after the write.
##
## Before (walker 703): the raise ids are static, and the heap store's own
## decline is scoped to the store, so `raise e` after such a write named the
## old type: `tRaisedExn("HCErr")` was a false `sxUnsat` for every copy,
## field, element, direct and callee shape. Now (walker 704) a
## statement naming an exception object whole (a deref that is not a field
## access) or casting its address away ends the path, declined by name
## (`feUnsupportedOp`); the paths that never reach it stay exact, and a copy
## read only through its fields stays exact (so a `var` argument whose
## callee only copies it is exact now).
import std/[unittest, strutils]
import nelli/symex
import ./s8cu_helpers

type
  HCErr = object of ValueError
  HC2 = object of ValueError
  Box = ref object
    x: ref ValueError

# ---- (1) a whole-object write through an alias ------------------------------
proc hdVarCopy(n: int) =
  var e = newException(ValueError, "x")
  let f = e
  let h = newException(HCErr, "y")
  if n == 3: f[] = h[]
  if n >= 1: raise e

proc hdLetCopy(n: int) =
  let e = newException(ValueError, "x")
  let f = e
  let h = newException(HCErr, "y")
  if n == 3: f[] = h[]
  if n >= 1: raise e

proc hdTracked(n: int) =
  var e = newException(ValueError, "x")
  if n == 9: e = newException(HC2, "z")
  let f = e
  let h = newException(HCErr, "y")
  if n == 3: f[] = h[]
  if n >= 1: raise e

proc hdVarAlias(n: int) =
  let e = newException(ValueError, "x")
  var f = e
  let h = newException(HCErr, "y")
  if n == 3: f[] = h[]
  if n >= 1: raise e

proc hdField(n: int) =
  let e = newException(ValueError, "x")
  let b = Box(x: e)
  let h = newException(HCErr, "y")
  if n == 3: b.x[] = h[]
  if n >= 1: raise e

proc hdElem(n: int) =
  let e = newException(ValueError, "x")
  let s = @[e]
  let h = newException(HCErr, "y")
  if n == 3: s[0][] = h[]
  if n >= 1: raise e

proc hdDirect(n: int) =
  let e = newException(ValueError, "x")
  let h = newException(HCErr, "y")
  if n == 3: e[] = h[]
  if n >= 1: raise e

proc clobber(x: ref ValueError) =
  x[] = newException(HCErr, "y")[]

proc hdCallee(n: int) =
  let e = newException(ValueError, "x")
  if n == 3: clobber(e)
  if n >= 1: raise e

proc hdBinding(n: int) =
  try:
    if n >= 1: raise newException(ValueError, "x")
  except ValueError as e:
    if n == 3: e[] = newException(HCErr, "y")[]
    raise e

proc hdCurrent(n: int) =
  try:
    if n >= 1: raise newException(ValueError, "x")
  except ValueError as e:
    if n == 3: getCurrentException()[] = newException(HCErr, "y")[]
    raise e

proc hdReraise(n: int) =
  try:
    if n >= 1: raise newException(ValueError, "x")
  except ValueError as e:
    if n == 3: e[] = newException(HCErr, "y")[]
    raise

# ---- (2) a copy read only through its fields: exact -------------------------
# The reads come before the rewrite: a field read of the local once two
# exception types reach it was a walker sort fault (exact since HRV-21e,
# `hdMsgAfter`).
proc hdCopyRead(n: int) =
  var e = newException(ValueError, "x")
  let f = e
  if f.msg.len > 5: return
  if n == 2: e = newException(HCErr, "y")
  if n >= 1: raise e

proc copyIt(x: var ref ValueError): int =
  let f = x
  f.msg.len

proc hdVarCopied(n: int) =
  var e = newException(ValueError, "x")
  if copyIt(e) > 5: return
  if n == 2: e = newException(HCErr, "y")
  if n >= 1: raise e

proc hdMsgAfter(n: int) =
  var e = newException(ValueError, "x")
  if n == 2: e = newException(HCErr, "yy")
  if e.msg.len == 2: raise e

template declinedByName(fn: typed; ty: string) =
  let r = symexFind(fn, tRaisedExn(ty))
  check r.status == sxUnknown
  check r.errors.named(feUnsupportedOp)

suite "RFC-0016 HRV-21d: a whole-object write ends the path, by name":
  # Each shape raises `HCErr` natively on n == 3 (the write) and
  # `ValueError` on any other n >= 1; the write's path declines, the others
  # stay exact.
  for (name, fnIx) in [("a let copy of a var local", 0),
                       ("a let copy of a let local", 1),
                       ("a let copy of a rewritten local", 2),
                       ("a var copy", 3), ("a ref field", 4),
                       ("a seq element", 5), ("the local itself", 6),
                       ("a callee's by-value ref formal", 7),
                       ("an except binding", 8),
                       ("getCurrentException()", 9),
                       ("a bare raise after it", 10)]:
    test name & ": the written type is declined by name":
      case fnIx
      of 0: declinedByName(hdVarCopy, "HCErr")
      of 1: declinedByName(hdLetCopy, "HCErr")
      of 2: declinedByName(hdTracked, "HCErr")
      of 3: declinedByName(hdVarAlias, "HCErr")
      of 4: declinedByName(hdField, "HCErr")
      of 5: declinedByName(hdElem, "HCErr")
      of 6: declinedByName(hdDirect, "HCErr")
      of 7: declinedByName(hdCallee, "HCErr")
      of 8: declinedByName(hdBinding, "HCErr")
      of 9: declinedByName(hdCurrent, "HCErr")
      else: declinedByName(hdReraise, "HCErr")

  test "the declared type on the other paths (sat, each shape)":
    check pinFind(hdVarCopy, tRaisedExn("ValueError")).status == sxRaised
    check pinFind(hdLetCopy, tRaisedExn("ValueError")).status == sxRaised
    check pinFind(hdTracked, tRaisedExn("ValueError")).status == sxRaised
    check pinFind(hdVarAlias, tRaisedExn("ValueError")).status == sxRaised
    check pinFind(hdField, tRaisedExn("ValueError")).status == sxRaised
    check pinFind(hdElem, tRaisedExn("ValueError")).status == sxRaised
    check pinFind(hdDirect, tRaisedExn("ValueError")).status == sxRaised
    check pinFind(hdCallee, tRaisedExn("ValueError")).status == sxRaised
    check pinFind(hdBinding, tRaisedExn("ValueError")).status == sxRaised
    check pinFind(hdCurrent, tRaisedExn("ValueError")).status == sxRaised
    check pinFind(hdReraise, tRaisedExn("ValueError")).status == sxRaised

  test "a rewrite on another path stays exact (sat)":
    check pinFind(hdTracked, tRaisedExn("HC2")).status == sxRaised

suite "RFC-0016 HRV-21d: a copy read through its fields stays exact":
  test "a let copy read (sat)":
    check pinFind(hdCopyRead, tRaisedExn("HCErr")).status == sxRaised

  test "a let copy read: the declared type (sat)":
    check pinFind(hdCopyRead, tRaisedExn("ValueError")).status == sxRaised

  test "a let copy read (refuted)":
    check pinFind(hdCopyRead, tRaisedExn("HC2")).status == sxUnsat

  test "a var argument the callee copies (sat; declined before)":
    check pinFind(hdVarCopied, tRaisedExn("HCErr")).status == sxRaised

  test "a var argument the callee copies: the declared type (sat)":
    check pinFind(hdVarCopied, tRaisedExn("ValueError")).status == sxRaised

  test "a var argument the callee copies (refuted)":
    check pinFind(hdVarCopied, tRaisedExn("IOError")).status == sxUnsat

suite "RFC-0016 HRV-21d: a field read once two exception types reach the local":
  # Natively n == 2 raises HCErr. Was a walker fault (the two ref sorts met
  # at the read, `sxUnknown`); exact since HRV-21e (one exception sort).
  test "the rewritten type (sat)":
    check pinFind(hdMsgAfter, tRaisedExn("HCErr")).status == sxRaised

  test "the declared type (refuted)":
    check pinFind(hdMsgAfter, tRaisedExn("ValueError")).status == sxUnsat

suite "RFC-0016 HRV-21d: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 704
