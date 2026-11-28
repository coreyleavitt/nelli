## RFC-0016 K9c-b. Decline pins for the se error kinds: each SUT reaches its
## kind through `symexFind` and `pinDeclineJudge` records the `errorkind:<kind>`
## evidence (a `pvDeclined` record naming the kind).
##
## Not pinned here, no program reaches them: seByteIndexUnsupported,
## seBytesLengthTooLarge, seBytesSymbolicLength, seParseIntPreE (no producer:
## errorkind.nim retires or reserves each and nothing under src/ emits it; their
## deletion is W-64, K10d), and seVariantFieldOnDeclinedCtor (its only producer,
## runtime.nim `isVariantField`'s non-variant receiver arm, is never reached:
## every declined variant constructor tried (a missing discriminant, directly,
## through a callee, by reassignment, a ref variant; a multi-case constructor
## with symbolic tags) records only feUnsupportedExprKind and no variant-field
## halt).
import std/[unittest, tables, sets, strutils, unicode]
import nelli/symex
import nelli/smt/types
import ./s8cu_helpers

template ck(name: static string): CellKey = cellKey(axConstruct, "k9c/" & name)

template pinK(r: untyped; name: static string; tgt: SymexTarget;
             kind: SymexErrorKind; excluding: set[SymexErrorKind] = {}) =
  pinDeclineJudge(r, ck(name), tgt, kind, "tsymex_0016_k9c_kinds_b.nim",
                  "", excluding)

# seParseIntLaxSyntax: parseInt on a string with an underscore (Nim accepts it).
proc parseUnderscore(s: string) =
  let n = parseInt(s)
  if s == "1_0" and n == 11: symexTarget("hit")

# seRecursiveValueDepth: a read past the unrolled depth of a recursive value.
type RTree = object
  kids: seq[RTree]
  v: int

proc treeDeep(p: RTree) =
  if p.kids.len == 1 and p.kids[0].kids.len == 1 and
     p.kids[0].kids[0].kids.len == 1:
    symexTarget("hit")

# seRuneDecodeSymbolic: runeLen of a symbolic string.
proc runeLenLive(s: string) =
  if runeLen(s) == 2: symexTarget("hit")

# seUnsupportedCompoundSortLeaf: a pointer read after a closure rearms an object.
type
  CK = enum cA, cB
  CObj = object
    case k: CK
    of cA: a: int
    of cB: b: int
  CHold = object
    cb: proc() {.closure.}

proc compoundLeaf(n: int) =
  if n > 1000 or n < -1000 or n == 99: return
  var o = CObj(k: cA, a: n)
  var h = CHold(cb: proc() = o = CObj(k: cB, b: 7))
  let p = addr o.a
  h.cb()
  if p[] == 7: symexTarget("hit")

# seUnsupportedTableKeyType / seUnsupportedTableValType /
# seUnsupportedSetCharInterop: an unallocatable field reached by a heap deref.
type
  DistinctTup = distinct (int, int)
  BadHeap = object
    tableKeyBad: Table[(int, int), string]
    tableValBad: Table[string, DistinctTup]
    setBad: HashSet[string]
  BadOuter = object
    next: ref BadHeap
    m: int

var intSink: int

proc tableKey(p: ref BadOuter) =
  if p != nil and p.next != nil:
    intSink = p.next.tableKeyBad.len
    symexTarget("hit")

proc tableVal(p: ref BadOuter) =
  if p != nil and p.next != nil:
    intSink = p.next.tableValBad.len
    symexTarget("hit")

proc setElem(p: ref BadOuter) =
  if p != nil and p.next != nil:
    intSink = p.next.setBad.len
    symexTarget("hit")

# seZ3VersionMissing: the all-occurrence replace has no encoding on any build.
proc replaceAll(s: string, n: int) =
  let t = s.replace("a", "b")
  if n == 5 and t.len != s.len: symexTarget("hit")

# seZ3StringIncomplete: a split the walker does not model.
proc generalSplit(s: string, n: int) =
  let parts = s.split(",")
  if n == 5 and parts.len == 0: symexTarget("hit")

suite "RFC-0016 K9c-b: se kinds":
  test "seParseIntLaxSyntax":
    pinK(symexFind(parseUnderscore, tLabel("hit"), pinSettingsConst), "seParseIntLaxSyntax", tLabel("hit"), seParseIntLaxSyntax)
  test "seRecursiveValueDepth":
    pinK(symexFind(treeDeep, tLabel("hit"), pinSettingsConst), "seRecursiveValueDepth", tLabel("hit"), seRecursiveValueDepth)
  test "seRuneDecodeSymbolic":
    pinK(symexFind(runeLenLive, tLabel("hit"), pinSettingsConst), "seRuneDecodeSymbolic", tLabel("hit"), seRuneDecodeSymbolic)
  test "seUnsupportedCompoundSortLeaf":
    pinK(symexFind(compoundLeaf, tLabel("hit"), pinSettingsConst), "seUnsupportedCompoundSortLeaf", tLabel("hit"), seUnsupportedCompoundSortLeaf)
  test "seUnsupportedTableKeyType":
    pinK(symexFind(tableKey, tLabel("hit"), pinSettingsConst), "seUnsupportedTableKeyType", tLabel("hit"), seUnsupportedTableKeyType)
  test "seUnsupportedTableValType":
    pinK(symexFind(tableVal, tLabel("hit"), pinSettingsConst), "seUnsupportedTableValType", tLabel("hit"), seUnsupportedTableValType)
  test "seUnsupportedSetCharInterop":
    pinK(symexFind(setElem, tLabel("hit"), pinSettingsConst), "seUnsupportedSetCharInterop", tLabel("hit"), seUnsupportedSetCharInterop)
  test "seZ3VersionMissing":
    pinK(symexFind(replaceAll, tLabel("hit"), pinSettingsConst), "seZ3VersionMissing", tLabel("hit"), seZ3VersionMissing)
  test "seZ3StringIncomplete":
    pinK(symexFind(generalSplit, tLabel("hit"), pinSettingsConst), "seZ3StringIncomplete", tLabel("hit"), seZ3StringIncomplete)
