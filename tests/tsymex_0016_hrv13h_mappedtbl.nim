## RFC-0016 HRV-13h (slice 114g): a strategy MAPPED to a table or a set. The
## assist walks the combining function's construction (`toTable`, `[]=`,
## `incl`), so a gate over the mapped value is reached by the flip. Each reach
## has an infeasible twin that claims nothing.

import std/[unittest, strutils, tables, sets]
import nelli
import nelli/concolic
import nelli/symex

proc tblGate(t: Table[int, int]) {.cover.} =
  if t.len == 2 and t[2] - t[1] == 77777: discard "gate"
  else: discard "miss"

proc tblGateNo(t: Table[int, int]) {.cover.} =
  if t.len == 2 and t[2] - t[1] == 250000: discard "gate"
  else: discard "miss"

proc setGate(s: HashSet[int]) {.cover.} =
  if 77777 in s: discard "gate"
  else: discard "miss"

proc setGateNo(s: HashSet[int]) {.cover.} =
  if 250000 in s: discard "gate"
  else: discard "miss"

proc tblSGate(t: Table[string, int]) {.cover.} =
  if t.len == 2 and "77777" in t: discard "gate"
  else: discard "miss"

proc tblIStrGate(t: Table[int, string]) {.cover.} =
  if t.len == 2 and t[1] == "77777": discard "gate"
  else: discard "miss"

proc tblIFGate(t: Table[int, float]) {.cover.} =
  if t.len == 2 and t[1] == 77777.0: discard "gate"
  else: discard "miss"

proc tblSOrdGate(t: Table[string, int]) {.cover.} =
  # The combiner always stores two distinct keys ("x..." and "y..."), so no
  # flip can be solved to a one-key table: every covered flip carries a
  # two-entry prediction, and the native confirm compares its entry order.
  if t.len == 2 and "x77777" in t: discard "gate"
  else: discard "miss"

proc tblFKGate(t: Table[float, int]) {.cover.} =
  if t.len == 2 and 77777.0 in t: discard "gate"
  else: discard "miss"

proc tblIF32Gate(t: Table[int, float32]) {.cover.} =
  if t.len == 2 and t[1] == 77777'f32: discard "gate"
  else: discard "miss"

proc tblF32KGate(t: Table[float32, int]) {.cover.} =
  if t.len == 2 and 77777'f32 in t: discard "gate"
  else: discard "miss"

proc tblZKGate(t: Table[float, int]) {.cover.} =
  # The first key is `float(-a - 1) * 0.0`, always `-0.0` natively; the gate
  # needs that zero key and the x.5 key only a flip supplies. The keys never
  # collide (zero vs x.5), so every flip carries a two-entry prediction.
  if t.len == 2 and 0.0 in t and 77777.5 in t: discard "gate"
  else: discard "miss"

proc setF32Gate(s: HashSet[float32]) {.cover.} =
  if s.len == 2 and 77777'f32 in s: discard "gate"
  else: discard "miss"

proc setFGate(s: HashSet[float]) {.cover.} =
  if s.len == 2 and 77777.0 in s: discard "gate"
  else: discard "miss"

proc setSGate(s: HashSet[string]) {.cover.} =
  if "77777" in s: discard "gate"
  else: discard "miss"

template run(strat, prop: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60), assist = assist)

template reached(rr: FuzzReport) =
  let r = rr
  check r.coverageHits == 2
  check r.stats.concolicYield.intendedCovered > 0
  check r.stats.concolicYield.paramsConcretized == 0

template claimsNothing(rr: FuzzReport) =
  let r = rr
  check r.coverageHits == 1
  check r.stats.concolicYield.intendedCovered == 0

proc pairTable(a, b: int): Table[int, int] = {1: a, 2: b}.toTable

proc built(a, b: int): Table[int, int] =
  result[1] = a
  result[2] = b

proc initSized(a, b: int): Table[int, int] =
  var t = initTable[int, int](2)
  t[1] = a
  t[2] = b
  t

proc initBare(a, b: int): Table[int, int] =
  var t = initTable[int, int]()
  t[1] = a
  t[2] = b
  t

let tblInitSized = map(integers(0, 100000), integers(0, 100000), initSized)
let tblInitSizedNo = map(integers(0, 100000), integers(0, 100000), initSized)
let tblInitBare = map(integers(0, 100000), integers(0, 100000), initBare)
let tblInitBareNo = map(integers(0, 100000), integers(0, 100000), initBare)

let tblInitLam = map(integers(0, 100000), integers(0, 100000),
                     proc(a, b: int): Table[int, int] =
                       var t = initTable[int, int](2)
                       t[1] = a
                       t[2] = b
                       t)
let tblInitLamNo = map(integers(0, 100000), integers(0, 100000),
                       proc(a, b: int): Table[int, int] =
                         var t = initTable[int, int](2)
                         t[1] = a
                         t[2] = b
                         t)
let tblInitRes = map(integers(0, 100000), integers(0, 100000),
                     proc(a, b: int): Table[int, int] =
                       result = initTable[int, int](2)
                       result[1] = a
                       result[2] = b)
let tblInitResNo = map(integers(0, 100000), integers(0, 100000),
                       proc(a, b: int): Table[int, int] =
                         result = initTable[int, int](2)
                         result[1] = a
                         result[2] = b)

let tblLet = map(integers(0, 100000), integers(0, 100000), pairTable)
let tblLetNo = map(integers(0, 100000), integers(0, 100000), pairTable)
let tblBuilt = map(integers(0, 100000), integers(0, 100000),
                   proc(a, b: int): Table[int, int] =
                     result[1] = a
                     result[2] = b)
let setLet = map(integers(0, 100000), integers(0, 100000),
                 proc(a, b: int): HashSet[int] =
                   result.incl a
                   result.incl b)
let setLetNo = map(integers(0, 100000), integers(0, 100000),
                   proc(a, b: int): HashSet[int] =
                     result.incl a
                     result.incl b)

proc pairTableShift(a, b: int): Table[int, int] = {1: a, 2: b + 1}.toTable

var tblVarNamed = map(integers(0, 100000), integers(0, 100000), pairTable)
var tblVarBuilt = map(integers(0, 100000), integers(0, 100000),
                      proc(a, b: int): Table[int, int] =
                        result[1] = a
                        result[2] = b)
var tblVarNamedShift = map(integers(0, 100000), integers(0, 100000), pairTable)
tblVarNamedShift = map(integers(0, 100000), integers(0, 100000), pairTableShift)
var tblVarBuiltShift = map(integers(0, 100000), integers(0, 100000),
                           proc(a, b: int): Table[int, int] =
                             result[1] = a
                             result[2] = b)
tblVarBuiltShift = map(integers(0, 100000), integers(0, 100000),
                       proc(a, b: int): Table[int, int] =
                         result[1] = a
                         result[2] = b + 1)
var setVar = map(integers(0, 100000), integers(0, 100000),
                 proc(a, b: int): HashSet[int] =
                   result.incl a
                   result.incl b)
var setVarShift = map(integers(0, 100000), integers(0, 100000),
                      proc(a, b: int): HashSet[int] =
                        result.incl a
                        result.incl b)
setVarShift = map(integers(0, 100000), integers(0, 100000),
                  proc(a, b: int): HashSet[int] =
                    result.incl a + 250000
                    result.incl b + 250000)

proc pickTable(a, b: int): Table[int, int] =
  ## Two paths bind the call result differently; only the `else` one can
  ## reach `tblGate` (its entries differ by `b - a`, the other's are equal).
  if a > b: {1: a, 2: a}.toTable
  else: {1: a, 2: b}.toTable

let tblLamPick = map(integers(0, 100000), integers(0, 100000),
                     proc(a, b: int): Table[int, int] = pickTable(a, b))

proc pickTableDead(a, b: int): Table[int, int] =
  ## `pickTable`'s shape with a combiner decision that cannot flip: `a` is
  ## drawn from 0 .. 100000, so `a < 0` is infeasible and the flip of that
  ## decision is unsat. `intendedCovered` counts a covered flip of ANY
  ## decision, the combiner's own included (a `pickTable` twin reported 14
  ## covers, every one a flip of its own `a > b`, with no native run ever
  ## hitting the gate). Keeping the combiner's decision unflippable leaves the
  ## gate's flips the only source of a cover, so `claimsNothing` still proves
  ## no claim on the gate, at full strength, while both arms still build
  ## their own definition of the minted call result.
  if a < 0: {1: a, 2: a}.toTable
  else: {1: a, 2: b}.toTable

let tblLamPickNo = map(integers(0, 100000), integers(0, 100000),
                       proc(a, b: int): Table[int, int] = pickTableDead(a, b))
let tblLamPickDead = map(integers(0, 100000), integers(0, 100000),
                         proc(a, b: int): Table[int, int] = pickTableDead(a, b))

let tblLam = map(integers(0, 100000), integers(0, 100000),
                 proc(a, b: int): Table[int, int] = {1: a, 2: b}.toTable)
let tblLamNo = map(integers(0, 100000), integers(0, 100000),
                   proc(a, b: int): Table[int, int] = {1: a, 2: b}.toTable)

## One lambda applying a table-minting call TWICE with different arguments
## (a named routine; a local closure applied twice defeats reach for a reason
## independent of the hoist, see the 114l handoff entry): the descent
## is per application, each minting its own constants, so the two hoisted
## definitions are distinct and neither over-constrains the other.
let tblLamTwiceNamed = map(integers(0, 100000), integers(0, 100000),
                           proc(a, b: int): Table[int, int] =
                             let p = pairTable(a, b)
                             let q = pairTable(b, a)
                             result[1] = p[2]
                             result[2] = q[2])
let tblLamTwiceNamedNo = map(integers(0, 100000), integers(0, 100000),
                             proc(a, b: int): Table[int, int] =
                               let p = pairTable(a, b)
                               let q = pairTable(b, a)
                               result[1] = p[2]
                               result[2] = q[2])
let tblLamOnceClo = map(integers(0, 100000), integers(0, 100000),
                        proc(a, b: int): Table[int, int] =
                          let mk = proc(x, y: int): Table[int, int] =
                            {1: x, 2: y}.toTable
                          mk(a, b))

let tblLocalIntTwice = map(integers(0, 100000), integers(0, 100000),
                              proc(a, b: int): Table[int, int] =
                                  let f = proc (x: int): int = x + 1
                                  result[1] = f(a)
                                  result[2] = f(b))
let tblLocalIntTwiceNo = map(integers(0, 100000), integers(0, 100000),
                                proc(a, b: int): Table[int, int] =
                                    let f = proc (x: int): int = x + 1
                                    result[1] = f(a)
                                    result[2] = f(b))
let tblLocalTblTwice = map(integers(0, 100000), integers(0, 100000),
                              proc(a, b: int): Table[int, int] =
                                  let mk = proc (x, y: int): Table[int, int] =
                                    {1: x, 2: y}.toTable
                                  let p = mk(a, b)
                                  let q = mk(b, a)
                                  result[1] = p[2]
                                  result[2] = q[2])
let tblLocalTblTwiceNo = map(integers(0, 100000), integers(0, 100000),
                                proc(a, b: int): Table[int, int] =
                                    let mk = proc (x, y: int): Table[int, int] =
                                      {1: x, 2: y}.toTable
                                    let p = mk(a, b)
                                    let q = mk(b, a)
                                    result[1] = p[2]
                                    result[2] = q[2])

var tblVarStr = map(integers(0, 100000), integers(0, 100000),
                    proc(a, b: int): Table[string, int] =
                      result[$a] = 1
                      result[$b] = 2)
var tblVarStrShift = map(integers(0, 100000), integers(0, 100000),
                         proc(a, b: int): Table[string, int] =
                           result[$a] = 1
                           result[$b] = 2)
tblVarStrShift = map(integers(0, 100000), integers(0, 100000),
                     proc(a, b: int): Table[string, int] =
                       result[$(a + 250000)] = 1
                       result[$(b + 250000)] = 2)
var tblVarIStr = map(integers(0, 100000), integers(0, 100000),
                     proc(a, b: int): Table[int, string] =
                       result[1] = $a
                       result[2] = $b)
var tblVarIStrShift = map(integers(0, 100000), integers(0, 100000),
                          proc(a, b: int): Table[int, string] =
                            result[1] = $a
                            result[2] = $b)
tblVarIStrShift = map(integers(0, 100000), integers(0, 100000),
                      proc(a, b: int): Table[int, string] =
                        result[1] = $(a + 250000)
                        result[2] = $(b + 250000))
var tblVarIF = map(integers(0, 100000), integers(0, 100000),
                   proc(a, b: int): Table[int, float] =
                     result[1] = float(a)
                     result[2] = float(b))
var tblVarIFShift = map(integers(0, 100000), integers(0, 100000),
                        proc(a, b: int): Table[int, float] =
                          result[1] = float(a)
                          result[2] = float(b))
tblVarIFShift = map(integers(0, 100000), integers(0, 100000),
                    proc(a, b: int): Table[int, float] =
                      result[1] = float(a) + 250000.0
                      result[2] = float(b) + 250000.0)
var setVarStr = map(integers(0, 100000), integers(0, 100000),
                    proc(a, b: int): HashSet[string] =
                      result.incl $a
                      result.incl $b)
var setVarStrShift = map(integers(0, 100000), integers(0, 100000),
                         proc(a, b: int): HashSet[string] =
                           result.incl $a
                           result.incl $b)
setVarStrShift = map(integers(0, 100000), integers(0, 100000),
                     proc(a, b: int): HashSet[string] =
                       result.incl $(a + 250000)
                       result.incl $(b + 250000))

var tblVarSOrd = map(integers(0, 100000), integers(0, 100000),
                     proc(a, b: int): Table[string, int] =
                       result["x" & $a] = 1
                       result["y" & $b] = 2)
var tblVarSOrdShift = map(integers(0, 100000), integers(0, 100000),
                          proc(a, b: int): Table[string, int] =
                            result["x" & $a] = 1
                            result["y" & $b] = 2)
tblVarSOrdShift = map(integers(0, 100000), integers(0, 100000),
                      proc(a, b: int): Table[string, int] =
                        result["x" & $(a + 250000)] = 1
                        result["y" & $(b + 250000)] = 2)
var tblVarFK = map(integers(0, 100000), integers(0, 100000),
                   proc(a, b: int): Table[float, int] =
                     result[float(a)] = 1
                     result[float(b)] = 2)
var tblVarFKShift = map(integers(0, 100000), integers(0, 100000),
                        proc(a, b: int): Table[float, int] =
                          result[float(a)] = 1
                          result[float(b)] = 2)
tblVarFKShift = map(integers(0, 100000), integers(0, 100000),
                    proc(a, b: int): Table[float, int] =
                      result[float(a) + 250000.0] = 1
                      result[float(b) + 250000.0] = 2)
var setVarF = map(integers(0, 100000), integers(0, 100000),
                  proc(a, b: int): HashSet[float] =
                    result.incl float(a)
                    result.incl float(b))
var setVarFShift = map(integers(0, 100000), integers(0, 100000),
                       proc(a, b: int): HashSet[float] =
                         result.incl float(a)
                         result.incl float(b))
setVarFShift = map(integers(0, 100000), integers(0, 100000),
                   proc(a, b: int): HashSet[float] =
                     result.incl float(a) + 250000.0
                     result.incl float(b) + 250000.0)
var tblVarIF32 = map(integers(0, 100000), integers(0, 100000),
                     proc(a, b: int): Table[int, float32] =
                       result[1] = float32(a)
                       result[2] = float32(b))
var tblVarIF32Shift = map(integers(0, 100000), integers(0, 100000),
                          proc(a, b: int): Table[int, float32] =
                            result[1] = float32(a)
                            result[2] = float32(b))
tblVarIF32Shift = map(integers(0, 100000), integers(0, 100000),
                      proc(a, b: int): Table[int, float32] =
                        result[1] = float32(a) + 250000'f32
                        result[2] = float32(b) + 250000'f32)

var tblVarF32K = map(integers(0, 100000), integers(0, 100000),
                     proc(a, b: int): Table[float32, int] =
                       result[float32(a)] = 1
                       result[float32(b)] = 2)
var tblVarF32KShift = map(integers(0, 100000), integers(0, 100000),
                          proc(a, b: int): Table[float32, int] =
                            result[float32(a)] = 1
                            result[float32(b)] = 2)
tblVarF32KShift = map(integers(0, 100000), integers(0, 100000),
                      proc(a, b: int): Table[float32, int] =
                        result[float32(a) + 250000'f32] = 1
                        result[float32(b) + 250000'f32] = 2)
var setVarF32 = map(integers(0, 100000), integers(0, 100000),
                    proc(a, b: int): HashSet[float32] =
                      result.incl float32(a)
                      result.incl float32(b))
var setVarF32Shift = map(integers(0, 100000), integers(0, 100000),
                         proc(a, b: int): HashSet[float32] =
                           result.incl float32(a)
                           result.incl float32(b))
setVarF32Shift = map(integers(0, 100000), integers(0, 100000),
                     proc(a, b: int): HashSet[float32] =
                       result.incl float32(a) + 250000'f32
                       result.incl float32(b) + 250000'f32)
var tblVarZK = map(integers(0, 100000), integers(0, 100000),
                   proc(a, b: int): Table[float, int] =
                     result[float(-a - 1) * 0.0] = 1
                     result[float(b) + 0.5] = 2)
var tblVarZKShift = map(integers(0, 100000), integers(0, 100000),
                        proc(a, b: int): Table[float, int] =
                          result[float(-a - 1) * 0.0] = 1
                          result[float(b) + 0.5] = 2)
tblVarZKShift = map(integers(0, 100000), integers(0, 100000),
                    proc(a, b: int): Table[float, int] =
                      result[float(-a - 1) * 0.0] = 1
                      result[float(b) + 250000.5] = 2)

proc capTbl(a, b: int): Table[int, int] =
  var t = initTable[int, int](a mod 4 + 1)
  t[1] = a
  t[2] = b
  t

let tblCap = map(integers(0, 100000), integers(0, 100000), capTbl)
let tblCapNo = map(integers(0, 100000), integers(0, 100000), capTbl)

suite "HRV-13h mapped table and set: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 949

suite "HRV-13h mapped table and set: a let-held mapped value":
  test "a mapped table (named toTable) reaches its gate":
    reached run(tblLet, tblGate)
  test "twin: an infeasible mapped table gate claims nothing":
    claimsNothing run(tblLetNo, tblGateNo)
  test "a mapped table built by initTable(2) reaches its gate":
    reached run(tblInitSized, tblGate)
  test "twin: an infeasible initTable(2) table gate claims nothing":
    claimsNothing run(tblInitSizedNo, tblGateNo)
  test "a mapped table built by initTable() reaches its gate":
    reached run(tblInitBare, tblGate)
  test "twin: an infeasible initTable() table gate claims nothing":
    claimsNothing run(tblInitBareNo, tblGateNo)
  test "a lambda building var t = initTable(2) reaches its gate":
    reached run(tblInitLam, tblGate)
  test "twin: an infeasible lambda initTable(2) gate claims nothing":
    claimsNothing run(tblInitLamNo, tblGateNo)
  test "a lambda assigning result = initTable(2) reaches its gate":
    reached run(tblInitRes, tblGate)
  test "twin: an infeasible result = initTable(2) gate claims nothing":
    claimsNothing run(tblInitResNo, tblGateNo)
  test "a mapped table built by []= reaches its gate":
    reached run(tblBuilt, tblGate)
  test "a mapped table (lambda toTable) reaches its gate":
    reached run(tblLam, tblGate)
  test "a lambda calling a two-path table routine reaches its gate":
    reached run(tblLamPick, tblGate)
  test "a lambda calling a two-path table routine with a dead arm reaches its gate":
    reached run(tblLamPickDead, tblGate)
  test "twin: an infeasible lambda two-path table gate claims nothing":
    claimsNothing run(tblLamPickNo, tblGateNo)
  test "a lambda applying a named table routine twice reaches its gate":
    reached run(tblLamTwiceNamed, tblGate)
  test "a lambda applying a local toTable closure once reaches its gate":
    reached run(tblLamOnceClo, tblGate)
  test "a lambda applying a local int closure twice reaches its gate":
    reached run(tblLocalIntTwice, tblGate)
  test "twin: an infeasible local int closure twice gate claims nothing":
    claimsNothing run(tblLocalIntTwiceNo, tblGateNo)
  test "a lambda applying a local table closure twice reaches its gate":
    reached run(tblLocalTblTwice, tblGate)
  test "twin: an infeasible local table closure twice gate claims nothing":
    claimsNothing run(tblLocalTblTwiceNo, tblGateNo)
  test "twin: an infeasible twice-applied table gate claims nothing":
    claimsNothing run(tblLamTwiceNamedNo, tblGateNo)
  test "twin: an infeasible lambda toTable gate claims nothing":
    claimsNothing run(tblLamNo, tblGateNo)
  test "a mapped set (incl) reaches its gate":
    reached run(setLet, setGate)
  test "twin: an infeasible mapped set gate claims nothing":
    claimsNothing run(setLetNo, setGateNo)


suite "HRV-13h mapped table and set: a var-held mapped value":
  test "a var-held mapped table (named toTable) reaches its gate":
    reached run(tblVarNamed, tblGate)
  test "a var-held mapped table built by []= reaches its gate":
    reached run(tblVarBuilt, tblGate)
  test "a var-held mapped set (incl) reaches its gate":
    reached run(setVar, setGate)
  test "twin: a named-toTable var reassigned to a shifted function claims nothing":
    claimsNothing run(tblVarNamedShift, tblGate)
  test "twin: a []= var reassigned to a shifted function claims nothing":
    claimsNothing run(tblVarBuiltShift, tblGate)
  test "twin: a set var reassigned to a shifted function claims nothing":
    claimsNothing run(setVarShift, setGate)
  test "a var-held mapped Table[string, int] reaches its gate":
    reached run(tblVarStr, tblSGate)
  test "a var-held mapped Table[int, string] reaches its gate":
    reached run(tblVarIStr, tblIStrGate)
  test "a var-held mapped Table[int, float] reaches its gate":
    reached run(tblVarIF, tblIFGate)
  test "a var-held mapped HashSet[string] reaches its gate":
    reached run(setVarStr, setSGate)
  test "twin: a Table[string, int] var reassigned to a shifted function claims nothing":
    claimsNothing run(tblVarStrShift, tblSGate)
  test "twin: a Table[int, string] var reassigned to a shifted function claims nothing":
    claimsNothing run(tblVarIStrShift, tblIStrGate)
  test "twin: a Table[int, float] var reassigned to a shifted function claims nothing":
    claimsNothing run(tblVarIFShift, tblIFGate)
  test "twin: a HashSet[string] var reassigned to a shifted function claims nothing":
    claimsNothing run(setVarStrShift, setSGate)
  test "a var-held mapped Table[string, int] keyed x/y reaches its gate":
    reached run(tblVarSOrd, tblSOrdGate)
  test "twin: a x/y-keyed Table[string, int] var reassigned claims nothing":
    claimsNothing run(tblVarSOrdShift, tblSOrdGate)
  test "a var-held mapped Table[float, int] reaches its gate":
    reached run(tblVarFK, tblFKGate)
  test "twin: a Table[float, int] var reassigned to a shifted function claims nothing":
    claimsNothing run(tblVarFKShift, tblFKGate)
  test "a var-held mapped HashSet[float] reaches its gate":
    reached run(setVarF, setFGate)
  test "twin: a HashSet[float] var reassigned to a shifted function claims nothing":
    claimsNothing run(setVarFShift, setFGate)
  test "a var-held mapped Table[int, float32] reaches its gate":
    reached run(tblVarIF32, tblIF32Gate)
  test "twin: a Table[int, float32] var reassigned to a shifted function claims nothing":
    claimsNothing run(tblVarIF32Shift, tblIF32Gate)
  test "a var-held mapped Table[float32, int] reaches its gate":
    reached run(tblVarF32K, tblF32KGate)
  test "twin: a Table[float32, int] var reassigned to a shifted function claims nothing":
    claimsNothing run(tblVarF32KShift, tblF32KGate)
  test "a var-held mapped HashSet[float32] reaches its gate":
    reached run(setVarF32, setF32Gate)
  test "twin: a HashSet[float32] var reassigned to a shifted function claims nothing":
    claimsNothing run(setVarF32Shift, setF32Gate)
  test "a var-held mapped Table[float, int] whose gate needs a -0.0 key reaches it":
    reached run(tblVarZK, tblZKGate)
  test "twin: a zero-keyed Table[float, int] var reassigned claims nothing":
    claimsNothing run(tblVarZKShift, tblZKGate)

suite "HRV-13h mapped table and set: a computed initTable capacity":
  test "a mapped table built by initTable(a mod 4 + 1) reaches its gate":
    reached run(tblCap, tblGate)
  test "twin: an infeasible computed-capacity table gate claims nothing":
    claimsNothing run(tblCapNo, tblGateNo)
