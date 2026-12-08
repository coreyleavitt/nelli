## RFC-0016 INT-06d: an array of object variants read or written at a
## symbolic index is exact, narrow (an ite chain, `iteSV`) and wide (one flat
## conjunct, `flatArraySelect`). A merged variant is the `ite` of its
## discriminator, of every plain field and of every arm's every field (live or
## not; a field of an arm the merged discriminator does not select is never
## read as a value), with the byte image and the cpp active member merged too
## (`tsymex_0016_int06d_variant_fieldoff`). Before INT-06d `iteSV` declined
## every variant merge, so both widths declined.
##
## Every exact verdict goes through `pinFind` (native replay on c and cpp) and
## has a refuting twin that is exactly `sxUnsat`.
import std/[unittest, strutils]
import nelli/smt/canonicalize
import nelli/symex
import ./s8cu_helpers

type
  VK = enum vkA, vkB
  V = object
    tag: int
    case kind: VK
    of vkA: a: int
    of vkB: b: string
  MK = enum mkX, mkY
  M = object                      ## two `case` parts: a multi-axis variant
    case kind: VK
    of vkA: a: int
    of vkB: b: int
    case m: MK
    of mkX: x: int
    of mkY: y: int

# --- narrow: array[4, V] ---------------------------------------------------
proc nDisc(k: int) =
  var pad: array[4, V]
  pad[2] = V(kind: vkB, b: "x")
  if k >= 0 and k < 4:
    if pad[k].kind == vkB: symexTarget("t")
proc nDiscNo(k: int) =
  var pad: array[4, V]
  pad[2] = V(kind: vkB, b: "x")
  if k >= 0 and k < 4:
    if pad[k].kind == vkB and k != 2: symexTarget("t")
proc nField(k: int) =
  var pad: array[4, V]
  pad[2] = V(kind: vkB, b: "x")
  pad[1] = V(tag: 7, kind: vkA, a: 9)
  if k >= 0 and k < 4:
    if pad[k].kind == vkA and pad[k].a == 9 and pad[k].tag == 7:
      symexTarget("t")
proc nFieldNo(k: int) =
  var pad: array[4, V]
  pad[2] = V(kind: vkB, b: "x")
  pad[1] = V(tag: 7, kind: vkA, a: 9)
  if k >= 0 and k < 4:
    if pad[k].kind == vkA and pad[k].a == 9 and k != 1: symexTarget("t")
proc nWrongArm(k: int) =         ## the wrong arm stays a FieldDefect
  var pad: array[4, V]
  pad[2] = V(kind: vkB, b: "x")
  if k >= 0 and k < 4:
    try:
      if pad[k].b == "x": discard
    except FieldDefect:
      if k == 3: symexTarget("t")
proc nWrongArmNo(k: int) =
  var pad: array[4, V]
  pad[2] = V(kind: vkB, b: "x")
  if k >= 0 and k < 4:
    try:
      if pad[k].b == "x": discard
    except FieldDefect:
      if k == 2: symexTarget("t")
proc nWrite(k: int) =
  var pad: array[4, V]
  if k >= 0 and k < 4:
    pad[k] = V(kind: vkB, b: "y")
  if pad[3].kind == vkB and pad[3].b == "y" and k == 3: symexTarget("t")
proc nWriteNo(k: int) =
  var pad: array[4, V]
  if k >= 0 and k < 4:
    pad[k] = V(kind: vkB, b: "y")
  if pad[3].kind == vkB and k != 3: symexTarget("t")
proc nMulti(k: int) =
  var pad: array[4, M]
  pad[2] = M(kind: vkB, b: 3, m: mkY, y: 5)
  if k >= 0 and k < 4:
    if pad[k].m == mkY and pad[k].y == 5: symexTarget("t")
proc nMultiNo(k: int) =
  var pad: array[4, M]
  pad[2] = M(kind: vkB, b: 3, m: mkY, y: 5)
  if k >= 0 and k < 4:
    if pad[k].m == mkY and k != 2: symexTarget("t")

# --- wide: array[300, V] ---------------------------------------------------
proc wDisc(k: int) =
  var pad: array[300, V]
  pad[290] = V(kind: vkB, b: "x")
  if k >= 0 and k < 300:
    if pad[k].kind == vkB: symexTarget("t")
proc wDiscNo(k: int) =
  var pad: array[300, V]
  pad[290] = V(kind: vkB, b: "x")
  if k >= 0 and k < 300:
    if pad[k].kind == vkB and k != 290: symexTarget("t")
proc wField(k: int) =
  var pad: array[300, V]
  pad[290] = V(kind: vkB, b: "x")
  pad[17] = V(tag: 7, kind: vkA, a: 9)
  if k >= 0 and k < 300:
    if pad[k].kind == vkB and pad[k].b == "x": symexTarget("t")
proc wFieldNo(k: int) =
  var pad: array[300, V]
  pad[290] = V(kind: vkB, b: "x")
  pad[17] = V(tag: 7, kind: vkA, a: 9)
  if k >= 0 and k < 300:
    if pad[k].kind == vkA and pad[k].a == 9 and pad[k].tag != 7:
      symexTarget("t")
proc wWrongArm(k: int) =
  var pad: array[300, V]
  pad[290] = V(kind: vkB, b: "x")
  if k >= 0 and k < 300:
    try:
      if pad[k].b == "x": discard
    except FieldDefect:
      if k == 299: symexTarget("t")
proc wWrongArmNo(k: int) =
  var pad: array[300, V]
  pad[290] = V(kind: vkB, b: "x")
  if k >= 0 and k < 300:
    try:
      if pad[k].b == "x": discard
    except FieldDefect:
      if k == 290: symexTarget("t")
proc wWrite(k: int) =
  var pad: array[300, V]
  if k >= 0 and k < 300:
    pad[k] = V(kind: vkB, b: "y")
  if pad[3].kind == vkB and pad[3].b == "y" and k == 3: symexTarget("t")
proc wWriteNo(k: int) =
  var pad: array[300, V]
  if k >= 0 and k < 300:
    pad[k] = V(kind: vkB, b: "y")
  if pad[3].kind == vkB and k != 3: symexTarget("t")
proc wMulti(k: int) =
  var pad: array[300, M]
  pad[290] = M(kind: vkB, b: 3, m: mkY, y: 5)
  if k >= 0 and k < 300:
    if pad[k].m == mkY and pad[k].y == 5: symexTarget("t")
proc wMultiNo(k: int) =
  var pad: array[300, M]
  pad[290] = M(kind: vkB, b: 3, m: mkY, y: 5)
  if k >= 0 and k < 300:
    if pad[k].m == mkY and k != 290: symexTarget("t")

template exact(call: untyped; want: SymexStatusKind) =
  let r = call
  for e in r.errors: checkpoint $e.kind & ": " & e.msg
  check r.status == want
  check r.errors.len == 0

suite "INT-06d: a narrow array of variants at a symbolic index is exact":
  test "the discriminator":
    exact(pinFind(nDisc, tLabel("t")), sxSat)
    exact(pinFind(nDiscNo, tLabel("t")), sxUnsat)
  test "an arm field and a plain field":
    exact(pinFind(nField, tLabel("t")), sxSat)
    exact(pinFind(nFieldNo, tLabel("t")), sxUnsat)
  test "a field of the wrong arm stays a FieldDefect":
    exact(pinFind(nWrongArm, tLabel("t")), sxSat)
    exact(pinFind(nWrongArmNo, tLabel("t")), sxUnsat)
  test "a write":
    exact(pinFind(nWrite, tLabel("t")), sxSat)
    exact(pinFind(nWriteNo, tLabel("t")), sxUnsat)
  test "a multi-axis variant":
    exact(pinFind(nMulti, tLabel("t")), sxSat)
    exact(pinFind(nMultiNo, tLabel("t")), sxUnsat)

suite "INT-06d: a wide array of variants at a symbolic index is exact":
  test "the discriminator":
    exact(pinFind(wDisc, tLabel("t")), sxSat)
    exact(pinFind(wDiscNo, tLabel("t")), sxUnsat)
  test "an arm field and a plain field":
    exact(pinFind(wField, tLabel("t")), sxSat)
    exact(pinFind(wFieldNo, tLabel("t")), sxUnsat)
  test "a field of the wrong arm stays a FieldDefect":
    exact(pinFind(wWrongArm, tLabel("t")), sxSat)
    exact(pinFind(wWrongArmNo, tLabel("t")), sxUnsat)
  test "a write":
    exact(pinFind(wWrite, tLabel("t")), sxSat)
    exact(pinFind(wWriteNo, tLabel("t")), sxUnsat)
  test "a multi-axis variant":
    exact(pinFind(wMulti, tLabel("t")), sxSat)
    exact(pinFind(wMultiNo, tLabel("t")), sxUnsat)

suite "INT-06d: the walker's version floor":
  test "floor":
    check parseInt(symexWalkerVersion) >= 793
