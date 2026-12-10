## RFC-0005 (soundness channels) slice S8d -- silent substitution by
## NAME-classified type heads (§2.2's class, one level below S8c's callees).
## `classifyType` (`dsl_typebridge.nim`) and the parser's type-dependent arms
## recognised `seq`/`Table`/`HashSet`/`range`/`array`/`sink`/`lent`, the
## builtin scalar spellings (`int8`, `bool`, `Natural`, ...) and the
## `unicode.Rune` intercept by the type's NAME. A user type spelled the same
## way -- a user generic `seq`/`Table`/`HashSet`, a user alias `Natural = int`
## or `int8 = int`, a user `Rune`, a user enum named `bool` -- was modelled as
## the stdlib type, so the engine claimed `sxSat`/`sxUnsat` about semantics
## the program does not have, with nothing recorded.
##
## S8d resolves the type head by SYMBOL (`isStdlibTypeSym`): the stdlib model
## applies only when the head is a compiler builtin or is declared in Nim's
## `lib/` tree. A user type of the same name is classified by its structure
## like any other user type (an enum is an enum), or reaches the existing
## recorded decline for its shape (a user generic instance or plain alias is
## `feUnsupportedParamType`, as every other user generic/alias already is).
## Walker 150 -> 151.
import ./s8cu_helpers
import std/[unittest, strutils, sets, tables, options, unicode]
import nelli/symex
import nelli/smt/types
import nelli/smt/canonicalize
from ./s8d_user_types import s8dSeqLen, s8dTableLen, s8dSetLen, s8dOption,
  s8dNatural, s8dLowInt8, s8dRune, s8dBool

proc hasKind(errs: seq[SymexErrorInfo]; k: SymexErrorKind): bool =
  for e in errs:
    if e.kind == k: return true
  false

proc dump(errs: seq[SymexErrorInfo]) =
  for e in errs: checkpoint($e.kind & " sev=" & $e.severity & ": " & e.msg)

# =============================================================================
# Controls: the REAL stdlib types keep their models.
# =============================================================================

proc s8dRealSeqLen(s: seq[int]) =
  let n = s.len
  if n == 4:
    symexTarget("s8d_real_seq_len")

proc s8dRealTableLen(t: Table[string, int]) =
  let n = t.len
  if n == 4:
    symexTarget("s8d_real_table_len")

proc s8dRealSetLen(s: HashSet[int]) =
  let n = s.len
  if n == 4:
    symexTarget("s8d_real_set_len")

proc s8dRealNatural(x: Natural) =
  if x < 0:
    symexTarget("s8d_real_natural")

proc s8dRealLowInt8(x: int8) =
  if x < low(int8):
    symexTarget("s8d_real_low_int8")

proc s8dRealRune(r: Rune) =
  if int32(r) < 0:
    symexTarget("s8d_real_rune")

proc s8dRealBool(b: bool) =
  if b and not b:
    symexTarget("s8d_real_bool")

proc s8dRealOption(o: Option[proc (x: int): int {.closure.}]) =
  if o.isSome:
    symexTarget("s8d_real_option")

# =============================================================================
# Tests
# =============================================================================

suite "RFC-0005 S8d -- a user type named like a stdlib type head is not the stdlib type":

  test "user generic `seq` (an array[3]): the array it names, its len is 3 (was a false sxSat)":
    # RFC-0016 INT-106: `seq[int]` is a generic alias instance of
    # `array[3, V]`, which Nim gives one identity with that array: `len` is
    # 3 and `n == 4` is unreachable, as the native run says. It was a
    # `feUnsupportedParamType` decline (S8d), never a symbolic length.
    let r = symexFind(s8dSeqLen, tLabel("s8d_seq_len"))
    dump(r.errors)
    check r.status != sxSat
    check r.status == sxUnsat
    check not r.errors.hasKind(feUnsupportedParamType)

  test "user generic `Table` (an array[3]): the array it names, its len is 3 (was a false sxSat)":
    # RFC-0016 INT-106: `Table[string, int]` is a generic alias instance of
    # `array[3, V]`, which Nim gives one identity with that array: `len` is
    # 3 and `n == 4` is unreachable, as the native run says. It was a
    # `feUnsupportedParamType` decline (S8d), never a symbolic length.
    let r = symexFind(s8dTableLen, tLabel("s8d_table_len"))
    dump(r.errors)
    check r.status != sxSat
    check r.status == sxUnsat
    check not r.errors.hasKind(feUnsupportedParamType)

  test "user generic `HashSet` (an array[3]): the array it names, its len is 3 (was a false sxSat)":
    # RFC-0016 INT-106: `HashSet[int]` is a generic alias instance of
    # `array[3, V]`, which Nim gives one identity with that array: `len` is
    # 3 and `n == 4` is unreachable, as the native run says. It was a
    # `feUnsupportedParamType` decline (S8d), never a symbolic length.
    let r = symexFind(s8dSetLen, tLabel("s8d_set_len"))
    dump(r.errors)
    check r.status != sxSat
    check r.status == sxUnsat
    check not r.errors.hasKind(feUnsupportedParamType)

  test "user generic `Option`: a user generic object, never options.Option's model":
    ## RFC-0005 S8bn (item 8) classifies a user generic object instance, so
    ## this real hit is sxSat (it was the recorded user-generic decline);
    ## `options.Option` of a pointer type below stays declined (PRC-GEN: of a
    ## value type it is walked).
    let r = symexFind(s8dOption, tLabel("s8d_option"))
    dump(r.errors)
    check r.status == sxSat

  test "user alias `Natural = int`: not range[0..high(int)] (was a false sxUnsat)":
    let r = symexFind(s8dNatural, tLabel("s8d_natural"))
    dump(r.errors)
    # RFC-0005 S8bl moved this pin: a plain alias classifies as its target
    # (this `Natural` is `int`), so the negative input is an exact witness;
    # it was the alias decline.
    check r.status == sxSat
    check not r.errors.hasKind(feUnsupportedParamType)

  test "user alias `int8 = int`: `low(int8)` is not -128 (was a false sxSat)":
    let r = symexFind(s8dLowInt8, tLabel("s8d_low_int8"))
    dump(r.errors)
    check r.status != sxSat
    check r.status == sxUnknown
    check r.errors.hasKind(feUnsupportedExprKind)

  test "user `Rune = distinct RuneImpl`: not a Unicode scalar (was a false sxUnsat)":
    let r = symexFind(s8dRune, tLabel("s8d_rune"))
    dump(r.errors)
    # RFC-0005 S8bl moved this pin: `RuneImpl = int32` is a plain alias,
    # now its target, so the distinct reads as an int32 and a negative one
    # is an exact witness (was the alias decline).
    check r.status == sxSat
    check not r.errors.hasKind(feUnsupportedParamType)

  test "user enum named `bool`: its third member is reachable (was a false sxUnsat)":
    let r = symexFind(s8dBool, tLabel("s8d_bool"))
    dump(r.errors)
    check r.status == sxSat

suite "RFC-0005 S8d -- controls: the stdlib type heads keep their models":

  test "seq[int] length is symbolic":
    let r = symexFind(s8dRealSeqLen, tLabel("s8d_real_seq_len"))
    dump(r.errors)
    check r.status == sxSat

  test "Table[string, int] size is symbolic":
    let r = symexFind(s8dRealTableLen, tLabel("s8d_real_table_len"))
    dump(r.errors)
    check r.status == sxSat

  test "HashSet[int] cardinality is symbolic":
    let r = symexFind(s8dRealSetLen, tLabel("s8d_real_set_len"))
    dump(r.errors)
    check r.status == sxSat

  test "system.Natural excludes negatives (clean sxUnsat)":
    let r = symexFind(s8dRealNatural, tLabel("s8d_real_natural"))
    dump(r.errors)
    check r.status == sxUnsat

  test "system low(int8) folds to -128 (clean sxUnsat)":
    let r = symexFind(s8dRealLowInt8, tLabel("s8d_real_low_int8"))
    dump(r.errors)
    check r.status == sxUnsat

  test "unicode.Rune is any int32: a negative one is reachable (clean sxSat)":
    # RFC-0016 INT-72: the stdlib Rune was pinned to [0, 0x10FFFF] here, a
    # false sxUnsat (native `s8dRealRune(Rune(-1))` reaches the target); it
    # now ranges over int32, as the user `Rune` above does. The intercept by
    # symbol still decides `$r` (UTF-8, tsymex_a7_rune). `pinFind` is the same
    # `symexFind` call, its sxSat witness replayed natively and recorded.
    let r = pinFind(s8dRealRune, tLabel("s8d_real_rune"))
    dump(r.errors)
    check r.status == sxSat
    check r.witness[0] < 0

  test "system.bool is two-valued (clean sxUnsat)":
    let r = symexFind(s8dRealBool, tLabel("s8d_real_bool"))
    dump(r.errors)
    check r.status == sxUnsat

  test "options.Option of a proc stays the recorded decline":
    let r = symexFind(s8dRealOption, tLabel("s8d_real_option"))
    dump(r.errors)
    check r.status == sxUnknown
    check r.errors.named(feUnsupportedParamType)

suite "RFC-0005 S8d -- walker version pin":

  test "walker version floor >= 151 (S8d: type heads resolved by symbol)":
    check parseInt(symexWalkerVersion) >= 151
