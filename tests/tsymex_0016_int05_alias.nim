## RFC-0016 INT-05: an alias of an object type, and a chain of them, is the
## object. `type O1 = O; O2 = O1` declined `feUnsupportedParamType`, as did
## a single `type O1 = O`: the typed symbol on an alias's right resolves
## (`getTypeInst`) back to the alias being classified, so the alias arm of
## `classifyType` stopped there. It now classifies that symbol as it stands
## (`classifyResolvedType`) and follows the chain by its definitions.
##
## Every exact verdict goes through `pinFind` (native replay on c and cpp: a
## witness replayed, or an `sxUnsat` run over the generated domain), and each
## SAT shape has a refuting twin that is exactly `sxUnsat`. The sibling
## positions are pinned too: an alias chain as a top-level parameter, an
## object field, a seq element, a tuple member, a ref-object field, behind a
## `ref` and a named `ref`, and under `distinct` (which stays distinct: the
## base is reached only by a conversion). `distinct ObjTwo` was worse than a
## decline before INT-05: its witness rendered the unsupported placeholder
## `0`, and the build stopped (`expected 'DistObj = distinct ObjBase'`).
## The scalar positions were already exact; they are pinned against a
## regression.
import std/[unittest, strutils]
import nelli/smt/canonicalize
import nelli/symex
import nelli/smt/errorkind
import ./s8cu_helpers
import ./int05_privbase

type
  IntA = int
  IntB = IntA
  ObjBase = object
    x: int
  ObjOne = ObjBase
  ObjTwo = ObjOne
  FieldTwo = object
    f: IntB
  HoldsTwo = object
    o: ObjTwo
    k: int
  RefFieldTwo = ref object
    f: IntB
  RefToTwo = ref ObjTwo
  DistOverAlias = distinct IntB
  DistObj = distinct ObjTwo
  TupTwo = tuple[o: ObjTwo, a: IntB]
  Kind = enum kA, kB
  KindOne = Kind
  KindTwo = KindOne
  Ord = enum oA = 2, oB = 5, oC = 9
  OrdOne = Ord
  OrdTwo = OrdOne
  VarBase = object
    case k: Kind
    of kA: a: int
    of kB: b: int
  VarTwo = VarBase
  VarAliasDisc = object
    case k: KindTwo
    of kA: a: int
    of kB: c: int
  HoldsOrd = object
    e: OrdTwo
  RObj = ref object
    x: int
  RObjTwo = RObj
  Gen[T] = object
    v: T
  GenOne = Gen[int]
  GenTwo = GenOne
  ArrTwo = array[3, IntB]
  ArrTwoTwo = ArrTwo

proc objTwo(a: ObjTwo) =
  if a.x == 7: symexTarget("t")
proc objTwoNo(a: ObjTwo) =
  if a.x > 7 and a.x < 8: symexTarget("t")
proc objOne(a: ObjOne) =
  if a.x == -3: symexTarget("t")
proc objOneNo(a: ObjOne) =
  if a.x == -3 and a.x * 2 != -6: symexTarget("t")
proc holdsTwo(h: HoldsTwo) =
  if h.o.x == 7 and h.k == 2: symexTarget("t")
proc holdsTwoNo(h: HoldsTwo) =
  if h.k == 2 and h.o.x == 7 and h.o.x != h.k + 5: symexTarget("t")
proc fieldTwo(a: FieldTwo) =
  if a.f == 7: symexTarget("t")
proc fieldTwoNo(a: FieldTwo) =
  if a.f > 7 and a.f < 8: symexTarget("t")
proc topTwo(a: IntB) =
  if a == 7: symexTarget("t")
proc seqObjTwo(s: seq[ObjTwo]) =
  if s.len == 1 and s[0].x == 7: symexTarget("t")
proc seqObjTwoNo(s: seq[ObjTwo]) =
  if s.len == 1 and s[0].x == 7 and s[0].x != 7: symexTarget("t")
proc seqIntTwo(s: seq[IntB]) =
  if s.len == 1 and s[0] == 7: symexTarget("t")
proc tupTwo(t: TupTwo) =
  if t.o.x == 7 and t.a == 1: symexTarget("t")
proc tupTwoNo(t: TupTwo) =
  if t.o.x == 7 and t.a == 1 and t.o.x + t.a != 8: symexTarget("t")
proc refFieldTwo(r: RefFieldTwo) =
  if r != nil and r.f == 7: symexTarget("t")
proc refToTwo(r: RefToTwo) =
  if r != nil and r.x == 7: symexTarget("t")
proc refToTwoNo(r: RefToTwo) =
  if r != nil and r.x > 7 and r.x < 8: symexTarget("t")
proc inlineRefTwo(r: ref ObjTwo) =
  if r != nil and r.x == 7: symexTarget("t")
proc distOverAlias(d: DistOverAlias) =
  if int(d) == 7: symexTarget("t")
proc distObj(d: DistObj) =
  if ObjTwo(d).x == 7: symexTarget("t")
proc localTwo(k: int) =
  var o: ObjTwo
  o.x = k
  let b = ObjOne(x: 3)
  if o.x == b.x + 4: symexTarget("t")
proc localTwoNo(k: int) =
  var o: ObjTwo
  o.x = k
  let b = ObjOne(x: 3)
  if o.x == b.x + 4 and k != 7: symexTarget("t")

proc kindTwo(e: KindTwo) =
  if e == kB: symexTarget("t")
proc kindOne(e: KindOne) =
  if e == kB: symexTarget("t")
proc ordTwo(e: OrdTwo) =
  if ord(e) == 5: symexTarget("t")
proc ordTwoNo(e: OrdTwo) =
  if ord(e) == 4: symexTarget("t")
proc holdsOrd(h: HoldsOrd) =
  if h.e == oC: symexTarget("t")
proc holdsOrdNo(h: HoldsOrd) =
  if h.e == oC and ord(h.e) != 9: symexTarget("t")
proc localOrd(k: int) =
  var e: OrdTwo = oA
  if k == 1: e = oC
  if ord(e) == 9: symexTarget("t")
proc localOrdNo(k: int) =
  var e: OrdTwo = oA
  if k == 1: e = oC
  if ord(e) == 9 and k != 1: symexTarget("t")
proc varTwo(v: VarTwo) =
  if v.k == kB and v.b == 7: symexTarget("t")
proc varAliasDisc(v: VarAliasDisc) =
  if v.k == kB and v.c == 3: symexTarget("t")
proc varAliasDiscNo(v: VarAliasDisc) =
  if v.k == kB and v.c == 3 and v.k != kB: symexTarget("t")
proc rObjTwo(r: RObjTwo) =
  if r != nil and r.x == 7: symexTarget("t")
proc genTwo(g: GenTwo) =
  if g.v == 7: symexTarget("t")
proc arrTwo(a: ArrTwoTwo) =
  if a[1] == 7: symexTarget("t")

proc privAlias(a: PubAlias) =
  if a.x == 7: symexTarget("t")
proc privAliasNo(a: PubAlias) =
  if a.x > 7 and a.x < 8: symexTarget("t")

template exact(call: untyped; want: SymexStatusKind) =
  let r = call
  for e in r.errors: checkpoint $e.kind & ": " & e.msg
  check r.status == want
  for e in r.errors: check e.kind != feUnsupportedParamType

suite "INT-05: an alias of an object is the object":
  test "the walker is past INT-05":
    check parseInt(symexWalkerVersion) >= 650

  test "two aliases to an object (was: declined as main did)":
    exact(pinFind(objTwo, tLabel("t")), sxSat)
    exact(pinFind(objTwoNo, tLabel("t")), sxUnsat)

  test "one alias to an object":
    exact(pinFind(objOne, tLabel("t")), sxSat)
    exact(pinFind(objOneNo, tLabel("t")), sxUnsat)

  test "an object field of a two-alias object type":
    exact(pinFind(holdsTwo, tLabel("t")), sxSat)
    exact(pinFind(holdsTwoNo, tLabel("t")), sxUnsat)

  test "a field of a two-alias scalar type":
    exact(pinFind(fieldTwo, tLabel("t")), sxSat)
    exact(pinFind(fieldTwoNo, tLabel("t")), sxUnsat)

  test "a top-level parameter of a two-alias scalar type":
    exact(pinFind(topTwo, tLabel("t")), sxSat)

  test "a seq element":
    exact(pinFind(seqObjTwo, tLabel("t")), sxSat)
    exact(pinFind(seqObjTwoNo, tLabel("t")), sxUnsat)
    exact(pinFind(seqIntTwo, tLabel("t")), sxSat)

  test "a tuple member":
    exact(pinFind(tupTwo, tLabel("t")), sxSat)
    exact(pinFind(tupTwoNo, tLabel("t")), sxUnsat)

  test "a ref-object field":
    exact(pinFind(refFieldTwo, tLabel("t")), sxSat)

  test "a named and an inline ref to the alias":
    exact(pinFind(refToTwo, tLabel("t")), sxSat)
    exact(pinFind(refToTwoNo, tLabel("t")), sxUnsat)
    exact(pinFind(inlineRefTwo, tLabel("t")), sxSat)

  test "distinct over an alias stays distinct":
    exact(pinFind(distOverAlias, tLabel("t")), sxSat)
    exact(pinFind(distObj, tLabel("t")), sxSat)

  test "locals of the alias types":
    exact(pinFind(localTwo, tLabel("t")), sxSat)
    exact(pinFind(localTwoNo, tLabel("t")), sxUnsat)

  test "an exported alias of an object its module does not export":
    exact(pinFind(privAlias, tLabel("t")), sxSat)
    exact(pinFind(privAliasNo, tLabel("t")), sxUnsat)

  test "an enum through one and two aliases":
    exact(pinFind(kindTwo, tLabel("t")), sxSat)
    exact(pinFind(kindOne, tLabel("t")), sxSat)
    exact(pinFind(ordTwo, tLabel("t")), sxSat)
    exact(pinFind(ordTwoNo, tLabel("t")), sxUnsat)

  test "an enum alias as a field, a local and a discriminator":
    exact(pinFind(holdsOrd, tLabel("t")), sxSat)
    exact(pinFind(holdsOrdNo, tLabel("t")), sxUnsat)
    exact(pinFind(localOrd, tLabel("t")), sxSat)
    exact(pinFind(localOrdNo, tLabel("t")), sxUnsat)
    exact(pinFind(varAliasDisc, tLabel("t")), sxSat)
    exact(pinFind(varAliasDiscNo, tLabel("t")), sxUnsat)

  test "aliases of a case object, a ref object, a generic instance, an array":
    exact(pinFind(varTwo, tLabel("t")), sxSat)
    exact(pinFind(rObjTwo, tLabel("t")), sxSat)
    exact(pinFind(genTwo, tLabel("t")), sxSat)
    exact(pinFind(arrTwo, tLabel("t")), sxSat)
