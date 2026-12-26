## RFC-0005 S8ct. The state a re-executed replay child (`replayproc.nim`) is
## handed: the witness, and the variables the SUT may reach. A plain binary
## encoding of Nim values, inside one program: both ends are the same binary, so
## it carries no type information and has no compatibility to keep.
##
## What cannot cross a process raises `WireError` at the host's end and the
## replay declines: a non-nil `pointer` or `cstring`, a non-nil `ptr` that is
## not data a copy can stand for (`ptrPointeeWhy`; or that points into memory
## another value of the wire holds, `WireWriter.holds`), a closure with a
## captured environment other than its bytes alone (RFC-0016 W3-z R10), and a
## proc value naming no routine of `procs`. A `ref`
## crosses with its identity kept (two references to one cell are one cell in
## the child, and a cycle closes), so that a graph of them means what it did.
## RFC-0016 WIN-I4: so does a non-nil `ptr` to data, which the child gets as
## an allocation of its own holding the pointee's value, a forked child's
## ptr being the host's own memory.
## So does a closure's environment (RFC-0016 0.10.0 review H1): two closures
## sharing one environment on the host share one in the child, whether they
## are held by variables, by the fields of a `ref`, or both. An environment
## linked to an enclosing routine's (its `up` field) does not cross at all
## (`envRefusal`'s destructor, `symex.envCodecs`), so no sharing through that
## link is lost.
##
## A proc value crosses by identity (RFC-0016 PRC-02): an address differs
## between two processes of one binary (ASLR), but the child is the same
## binary, so both ends are given the same `procs`, a table of the routines the
## replayed code names, in one order. A proc value is written as its index, and
## read as the routine at that index. Those routines are the ones the footprint
## scan has read, so what a proc value runs is code whose state the child was
## handed.
##
## `isWireableType` is the compile-time half: a type that cannot be encoded
## whatever its value holds (an imported C struct, whose fields Nim does not
## know; a `ref` to an inheritable object, whose dynamic type the encoding does
## not carry). A case object crosses: the discriminator, then the active
## branch (RFC-0016 PRC-01).
##
## RFC-0016 INT-30: the reader trusts no count. Every seq element is backed by
## at least one byte (`wirePad`), elements are allocated as they are read, and
## both ends refuse a value nested deeper than `wireDepthLimit`.

import std/[macros, tables]
import std/typetraits

type
  Span = tuple[lo, hi: uint, id: int]
  WireError* = object of CatchableError
  RoutineSlots* = seq[pointer]
    ## RFC-0016 W3-z R10 follow-up. The routine table's type, by one symbol:
    ## a replay's child entry declares its table `{.global.}`, and spelled
    ## `seq[pointer]` inside a routine that declaration's type is a call of
    ## every `[]` in scope, which a scan of that routine then reads.
  EnvPut* = proc (w: var WireWriter; env: pointer) {.nimcall.}
    ## RFC-0016 W3-z R11. Writes the one value a closure environment holds.
  EnvGet* = proc (r: var WireReader; env: pointer) {.nimcall.}
    ## RFC-0016 W3-z R11. Reads it into the child's environment.
  WireWriter* = object
    data*: string
    cells: Table[pointer, int]
      ## Every `ref` cell and closure environment written, by address: its
      ## identity on the wire. One table for both, so the child numbers them
      ## as the host did (`WireReader.cells`).
    envCells: seq[bool]
      ## RFC-0016 0.10.0 review H1. Per id of `cells`: an environment, not a
      ## `ref` cell. An address met as both is not one the encoding can name.
    ptrCells: seq[bool]
      ## RFC-0016 WIN-I4. Per id of `cells`: a `ptr`'s cell. An address met as
      ## a `ptr` and as a `ref` is not one the encoding can name.
    holds: seq[Span]
      ## RFC-0016 WIN-I4. The memory the wire carries by value: the variables
      ## handed over (`wireHold`), each `ref` cell, each string's and seq's
      ## buffer. A `ptr` into any of it is a second name for what the child is
      ## handed once, so it is refused (a copy would drop the aliasing).
    ptrSpans: seq[Span]
      ## RFC-0016 WIN-I4. The memory each `ptr` written addresses, with its id.
    globals: seq[Span]
      ## RFC-0016 WIN-I5. Each variable handed over, in the order the child
      ## registers them (`wireNoteGlobal`); the id is the index. A `ptr` into
      ## one is written as that index and an offset, which the child resolves
      ## against its own copy of the variable.
    known*: seq[Span]
      ## RFC-0016 WIN-I5. The `ref` cells the whole wire will carry, from a
      ## scouting pass (`scout`): a `ptr` into one that is not yet written can
      ## name it all the same.
    scout*: bool
      ## RFC-0016 WIN-I5. The scouting pass: it only collects `known`, and
      ## carries any aliasing without refusing it.
    patches: seq[tuple[pos: int, key: pointer]]
      ## RFC-0016 WIN-I5. A `ptr` written ahead of the `ref` cell it points
      ## into: where that cell's id goes once it is numbered.
    unstable: bool
      ## RFC-0016 WIN-I5. Writing a seq element, whose place in the child
      ## moves as the seq grows: a `ptr` to be resolved later cannot sit there.
    procs*: seq[pointer]
    envOk*: seq[bool]
      ## RFC-0016 W3-z R10. Per slot of `procs`: a closure of that routine
      ## may carry its environment (its captured values are their bytes
      ## alone; `symex.nim`'s `envPlainWhy`). Missing: it may not.
    envBenign*: seq[bool]
      ## RFC-0016 W3-z R11. Per slot of `procs`: a closure of that routine
      ## carries an environment whose destructor, if any, is the compiler's
      ## and runs no user code (`dsl_parser.envBenignExpr`): it holds strings,
      ## seqs and objects of plain values. Missing: it does not.
    envPut*: seq[EnvPut]
      ## RFC-0016 W3-z R11. Per slot of `envBenign`: the writer of the values
      ## the environment holds, or nil (`envWhy` says why). W3-z R12: values
      ## of one type have one (the order of an environment's fields is the
      ## compiler's, and only values of one type need none).
    envWhy*: seq[string]
      ## RFC-0016 W3-z R12. Per slot of `envPut`: why it is nil.
    scratch*: bool
      ## RFC-0016 W3-z R11. The settle's check that every proc value names a
      ## routine of the table (`symex.emitProcValueLift`): nothing is handed
      ## to a child, so an `envBenign` environment is not written.
    depth: int
      ## RFC-0016 INT-30. How many `wirePut` calls deep the value being
      ## written is (`wireDepthLimit`).
  WireReader* = object
    data*: string
    pos: int
    cells: seq[pointer]
    envCells: seq[bool]
      ## RFC-0016 0.10.0 review H1. Per id of `cells`, as the writer's.
    ptrCells: seq[bool]
      ## RFC-0016 WIN-I4. Per id of `cells`, as the writer's.
    cellSz: seq[int]
      ## RFC-0016 WIN-I5. Per id of `cells`: the bytes of the cell (0 for a
      ## closure environment).
    globals: seq[tuple[p: pointer, n: int]]
      ## RFC-0016 WIN-I5. The child's own variables, in the writer's order.
    fixes: seq[tuple[at: pointer, kind, idx, off: int]]
      ## RFC-0016 WIN-I5. The `ptr`s into another value's memory, resolved by
      ## `wireResolve` once every variable and cell exists.
    procs*: seq[pointer]
    envGet*: seq[EnvGet]
      ## RFC-0016 W3-z R11. Per slot of `procs`, `WireWriter.envPut`'s reader.
    depth: int
      ## RFC-0016 INT-30. As `WireWriter.depth`, for the value being read.

const
  wireDepthLimit* = 1000
    ## RFC-0016 INT-30. The most `wirePut` (or `wireGet`) calls one inside
    ## another a value may take to be written (or read): one per level of
    ## nesting, so a `ref` chain takes two per cell (the cell, its object).
    ## Past it the value is refused with `WireError` (the replay declines)
    ## instead of overflowing the stack: the host's on the way out, the
    ## child's on the way in. 1000 frames stay well inside a 1 MiB Windows
    ## thread stack, and inside a debug build's `nimCallDepthLimit` (2000)
    ## with room for the caller's.
  wirePad = '\xA5'
    ## RFC-0016 INT-30. The byte written for each element of a seq whose
    ## elements otherwise take none (`wireEmpty`), so that every element of
    ## every seq is backed by at least one byte of the witness.

proc initWireReader*(data: string; procs: seq[pointer] = @[]): WireReader =
  WireReader(data: data, procs: procs)

proc putRaw(w: var WireWriter; p: pointer; n: int) =
  if n > 0:
    let at = w.data.len
    w.data.setLen(at + n)
    copyMem(addr w.data[at], p, n)

proc getRaw(r: var WireReader; p: pointer; n: int) =
  if n > 0:
    if n > r.data.len - r.pos:
      raise newException(WireError, "the replay's witness is truncated")
    copyMem(p, addr r.data[r.pos], n)
    r.pos += n

proc wireableRef(t: NimNode; seen: var seq[NimNode]): bool
proc wireableCase(c: NimNode; seen: var seq[NimNode]): bool

proc wireableImpl(t: NimNode; seen: var seq[NimNode]): bool =
  case t.kind
  of nnkSym:
    for s in seen:
      if s == t: return true
    let k = t.typeKind
    case k
    of ntyBool, ntyChar, ntyEnum, ntyInt, ntyInt8, ntyInt16, ntyInt32, ntyInt64,
       ntyUInt, ntyUInt8, ntyUInt16, ntyUInt32, ntyUInt64, ntyFloat, ntyFloat32,
       ntyFloat64, ntyString, ntyCstring, ntyPointer:
      return true
    else:
      discard
    # A type imported from C (`SysLockObj` is `pthread_mutex_t`): its Nim
    # fields are a stand-in for the C layout, not the C layout.
    let def = t.getImpl
    if def.kind == nnkTypeDef and def[0].kind == nnkPragmaExpr:
      for p in def[0][1]:
        let name = (if p.kind in {nnkExprColonExpr, nnkCall}: p[0] else: p)
        if name.kind in {nnkIdent, nnkSym} and
           name.strVal in ["importc", "importcpp", "importjs", "importobjc",
                           "incompleteStruct"]:
          return false
    seen.add t
    # An alias (`Lock = SysLock = SysLockObj`): the named type, so its pragmas
    # are read, not the object it ends at.
    if def.kind == nnkTypeDef and def[2].kind == nnkSym and def[2] != t:
      return wireableImpl(def[2], seen)
    wireableImpl(t.getTypeImpl, seen)
  of nnkBracketExpr:
    case t[0].strVal
    of "seq", "array", "set", "range", "sink", "lent", "typeDesc":
      for i in 1 ..< t.len:
        if t[i].kind in {nnkSym, nnkBracketExpr, nnkTupleTy, nnkTupleConstr,
                         nnkRefTy, nnkPtrTy, nnkObjectTy} and
           not wireableImpl(t[i], seen):
          return false
      true
    of "ref":
      wireableRef(t[1], seen)
    of "ptr":
      true
    else:
      # An instance of a generic object: its fields, with its arguments bound.
      # A recursive instance (`next: Node[T]`) is met again on the way down;
      # an instance whose implementation is itself again makes no progress.
      for s in seen:
        if s.kind == nnkBracketExpr and s.repr == t.repr: return true
      let impl = t.getTypeImpl
      if impl.kind == nnkBracketExpr and impl.repr == t.repr: return false
      seen.add t
      wireableImpl(impl, seen)
  of nnkRefTy:
    wireableRef(t[0], seen)
  of nnkPtrTy, nnkProcTy, nnkEnumTy, nnkDistinctTy:
    if t.kind == nnkDistinctTy: wireableImpl(t[0], seen) else: true
  of nnkTupleTy, nnkTupleConstr:
    for d in t:
      var ty = d
      if d.kind == nnkIdentDefs: ty = d[^2]
      elif d.kind == nnkExprColonExpr: ty = d[1]
      if not wireableImpl(ty, seen): return false
    true
  of nnkObjectTy:
    if t.len > 0 and t[0].kind == nnkPragma: return false
    if t.len > 1 and t[1].kind == nnkOfInherit: return false
    if t.len > 2 and t[2].kind == nnkRecList:
      for d in t[2]:
        case d.kind
        of nnkIdentDefs:
          if not wireableImpl(d[^2], seen): return false
        of nnkEmpty, nnkNilLit:
          discard
        of nnkRecCase:
          if not wireableCase(d, seen): return false
        else:  # k2: fail-closed: false: not wireable, no wire replay
          return false    # a `when` in it
    true
  else:  # k2: fail-closed: false: not wireable, no wire replay
    false

proc wireableRecList(l: NimNode; seen: var seq[NimNode]): bool =
  case l.kind
  of nnkRecList:
    for d in l:
      if not wireableRecList(d, seen): return false
    true
  of nnkIdentDefs:
    wireableImpl(l[^2], seen)
  of nnkRecCase:
    wireableCase(l, seen)
  of nnkEmpty, nnkNilLit:
    true
  else:  # k2: fail-closed: false: not wireable, no wire replay
    false     # a `when` in it

proc wireableCase(c: NimNode; seen: var seq[NimNode]): bool =
  ## RFC-0016 PRC-01. A case object's discriminator, then every branch.
  if not wireableImpl(c[0][^2], seen): return false
  for i in 1 ..< c.len:
    let b = c[i]
    if not wireableRecList(b[^1], seen): return false
  true

proc wireableRef(t: NimNode; seen: var seq[NimNode]): bool =
  ## A `ref`'s pointee: not inheritable, as its dynamic type would be lost.
  wireableImpl(t, seen)

proc isWireableType*(t: NimNode): bool =
  ## RFC-0005 S8ct. `t` (a `getTypeInst`) can be marshalled, values permitting.
  var seen: seq[NimNode]
  wireableImpl(t, seen)

proc wirePtrWhy(t: NimNode): string =
  ## RFC-0016 WIN-I4. Empty when the pointee `t` of a `ptr` is data the wire
  ## carries by value; else what it is, for the decline. A proc, a `pointer`,
  ## an unchecked array (a C buffer of no known length) and a type imported
  ## from C are not data a child can be given a copy of.
  case t.typeKind
  of ntyProc: return "a proc"
  of ntyPointer: return "an untyped pointer"
  of ntyUncheckedArray: return "an unchecked array, a buffer of no known length"
  of ntyOpenArray, ntyVarargs: return "an open array"
  of ntyVoid: return "an untyped pointer"
  else: discard
  if not isWireableType(t):
    return "a type the wire cannot carry (an imported C struct, a ref to an " &
           "inheritable object)"
  ""

macro ptrPointeeWhy*(U: typedesc): string =
  newLit(wirePtrWhy(U.getTypeInst[1]))

proc wirePut*[T](w: var WireWriter; x: T)
proc wireGet*[T](r: var WireReader; x: var T)


proc putLen(w: var WireWriter; n: int) =
  var v = int64(n)
  w.putRaw(addr v, 8)

proc getLen(r: var WireReader): int =
  var v: int64
  r.getRaw(addr v, 8)
  # RFC-0016 INT-28 (R1-32, the wire length overflow): on a 32-bit target an
  # `int64` past `int` is a witness the host did not write, not a defect.
  when sizeof(int) < 8:
    if v < int64(low(int)) or v > int64(high(int)):
      raise newException(WireError, "the replay's witness is malformed")
  int(v)

template deeper(x: var (WireWriter | WireReader); body: untyped) =
  ## RFC-0016 INT-30. `body` one call deeper, refused past `wireDepthLimit`.
  if x.depth >= wireDepthLimit:
    raise newException(WireError, "a value nested more than " &
                       $wireDepthLimit & " levels deep (a long chain of " &
                       "references), which the child cannot be given")
  inc x.depth
  body
  dec x.depth

proc wireEmpty[T](t: typedesc[T]): bool =
  ## RFC-0016 INT-30. A value of `T` takes no bytes on the wire: an object,
  ## tuple or array of nothing but such values, or a nil `pointer` or `cstring`
  ## (the only ones written). Evaluated at compile time.
  when T is distinct:
    wireEmpty(distinctBase(T))
  elif T is (pointer | cstring):
    true
  elif T is array:
    when high(T) < low(T):
      true
    else:
      var a: T
      wireEmpty(typeof(a[low(a)]))
  elif T is (tuple | object):
    var v: T
    var empty = true
    for _, f in fieldPairs(v):
      if not wireEmpty(typeof(f)): empty = false
    empty
  else:
    false

proc getCount(r: var WireReader): int =
  ## A string's or seq's length (RFC-0005 0.9.1, review R1-20): never
  ## negative, and never more than the bytes left, which each element takes
  ## at least one of but for an empty one. A witness that says otherwise is
  ## not one the host wrote.
  result = r.getLen()
  if result < 0 or result > r.data.len - r.pos:
    raise newException(WireError, "the replay's witness is malformed")

proc overlaps(a, b: Span): bool =
  a.lo < b.hi and b.lo < a.hi

proc wireHold*(w: var WireWriter; p: pointer; n: int) =
  ## RFC-0016 WIN-I4. The `n` bytes at `p` are carried by value (a variable
  ## handed over, a buffer): a later `ptr` into them is refused. The variables
  ## are registered before any is written, so the order they are written in
  ## does not matter.
  let lo = cast[uint](p)
  w.globals.add (lo, lo + uint(max(n, 0)), w.globals.len)
  if n > 0 and p != nil:
    w.holds.add (lo, lo + uint(n), -1)

proc wireFinish*(w: var WireWriter) =
  ## RFC-0016 WIN-I5. Every `ptr` written ahead of its `ref` cell found it.
  if w.patches.len > 0:
    raise newException(WireError, "a non-nil `ptr` into a `ref` cell the " &
                       "wire never writes, which the child cannot be given")

proc wireNoteGlobal*(r: var WireReader; p: pointer; n: int) =
  ## RFC-0016 WIN-I5. The child's variable, noted in the order the host's
  ## `wireHold` noted its own.
  r.globals.add (p, n)

proc wireResolve*(r: var WireReader) =
  ## RFC-0016 WIN-I5. Points each `ptr` into another value's memory at the
  ## child's own copy of it, at the offset the host's pointer had.
  for f in r.fixes:
    var base: pointer
    var size = 0
    if f.kind == 0:
      if f.idx < 0 or f.idx >= r.globals.len:
        raise newException(WireError, "the replay's witness is malformed")
      base = r.globals[f.idx].p
      size = r.globals[f.idx].n
    else:
      if f.idx < 0 or f.idx >= r.cells.len or r.envCells[f.idx] or
         r.ptrCells[f.idx]:
        raise newException(WireError, "the replay's witness is malformed")
      base = r.cells[f.idx]
      size = r.cellSz[f.idx]
    if f.off < 0 or f.off >= size:
      raise newException(WireError, "the replay's witness is malformed")
    cast[ptr pointer](f.at)[] = cast[pointer](cast[uint](base) + uint(f.off))
  r.fixes.setLen(0)

proc holdSpan(w: var WireWriter; p: pointer; n: int) =
  ## A buffer or cell the wire is about to write, noted as `wireHold` notes a
  ## variable, and refused if a `ptr` already written lies in it.
  if n > 0 and p != nil:
    let lo = cast[uint](p)
    let s: Span = (lo, lo + uint(n), -1)
    for q in w.ptrSpans:
      if not w.scout and overlaps(s, q):
        raise newException(WireError, "a non-nil `ptr` into memory another " &
                           "value the child is handed also holds (a copy " &
                           "would drop the aliasing)")
    w.holds.add s

proc envRefusal*(env: pointer): string =
  ## RFC-0016 W3-z R10. Empty when a closure environment `env` can be copied
  ## by its bytes: its type runs no destructor, so it holds no reference, no
  ## string or seq buffer and no lifetime hook (ARC/ORC: the environment's
  ## first field is its type's `TNimTypeV2`, whose first field is the
  ## destructor and second the size). What the bytes hold beyond that was
  ## checked when the slot was allowed an environment (`WireWriter.envOk`).
  when defined(gcArc) or defined(gcOrc) or defined(gcAtomicArc):
    let rti = cast[ptr pointer](env)[]
    if rti == nil:
      return "a closure whose environment has no type header"
    let f = cast[ptr UncheckedArray[int]](rti)
    if f[0] != 0:
      return "a closure whose captured environment runs a destructor"
    if f[1] < sizeof(pointer):
      return "a closure whose environment's type gives no size"
    ""
  else:
    "a closure with a captured environment, whose type this memory manager " &
      "does not describe"

proc envTypedRefusal*(env: pointer): string =
  ## RFC-0016 W3-z R11. Empty when a closure environment `env` names its type
  ## (ARC/ORC's `TNimTypeV2`, with a size), whatever its destructor.
  when defined(gcArc) or defined(gcOrc) or defined(gcAtomicArc):
    let rti = cast[ptr pointer](env)[]
    if rti == nil:
      return "a closure whose environment has no type header"
    if cast[ptr UncheckedArray[int]](rti)[1] < sizeof(pointer):
      return "a closure whose environment's type gives no size"
    ""
  else:
    "a closure with a captured environment, whose type this memory manager " &
      "does not describe"

proc envField*(env: pointer; offset, size: int): pointer =
  ## RFC-0016 W3-z R11. The address of the one value an environment holds, at
  ## `offset` of an object of `size` bytes: its type header, then the value
  ## (the mirror the generated codec lays out). An environment whose type
  ## gives another size is not the one the codec was made for.
  let rti = cast[ptr pointer](env)[]
  if rti == nil or cast[ptr UncheckedArray[int]](rti)[1] != size:
    raise newException(WireError, "a closure environment whose type is not " &
                       "the one its routine's capture describes")
  cast[pointer](cast[uint](env) + uint(offset))

proc putEnv(w: var WireWriter; code, env: pointer; put: EnvPut = nil) =
  ## RFC-0016 W3-z R10. A closure's environment, by its bytes (`envRefusal`),
  ## with the host's addresses of its routine, of its type and of the type's
  ## destructor, from which the child finds its own type (`getEnv`).
  ## RFC-0016 W3-z R11: an environment with a destructor is written by `put`,
  ## the codec of the one value it holds, never by its bytes (a buffer is an
  ## address in the host).
  ## RFC-0016 0.10.0 review H1: an environment is written once. One met again
  ## (another closure sharing it) is written as `-2 - id`, its id in `cells`,
  ## which the child reads as the environment it built for that id, so a
  ## closure that writes a captured value and one that reads it still meet.
  if env in w.cells:
    let id = w.cells[env]
    if not w.envCells[id]:
      raise newException(WireError, "a closure environment at the address " &
                         "of a `ref` cell, which the child cannot be given")
    w.putLen(-2 - id)
    return
  w.cells[env] = w.envCells.len
  w.envCells.add true
  w.ptrCells.add false
  let rti = cast[ptr pointer](env)[]
  let f = cast[ptr UncheckedArray[int]](rti)
  let size = f[1]
  w.putLen(size)
  var c = cast[int64](code)
  var t = cast[int64](rti)
  var d = cast[int64](f[0])
  w.putRaw(addr c, 8)
  w.putRaw(addr t, 8)
  w.putRaw(addr d, 8)
  if d == 0:
    w.putRaw(cast[pointer](cast[uint](env) + uint(sizeof(pointer))),
             size - sizeof(pointer))
  else:
    put(w, env)

proc getEnv(r: var WireReader; code: pointer; at: int): pointer =
  ## RFC-0016 W3-z R10. The child's copy of a closure environment `putEnv`
  ## wrote, or nil. The child is the same binary, loaded elsewhere: the
  ## environment's type lies where the host's did, moved as the routine
  ## moved (one image, one load offset), and must say what the host's said
  ## (the same size, and a destructor moved the same way, or none), or the
  ## witness is not the host's. RFC-0016 W3-z R11: an environment with a
  ## destructor is filled by the slot's codec (`envGet`) in a zeroed object
  ## of the child's type.
  ## RFC-0016 0.10.0 review H1: `-2 - id` names the environment already built
  ## for that id of `cells` (`putEnv`).
  let size = r.getLen()
  if size == -1: return nil
  if size < -1:
    let id = -2 - size
    if id >= r.cells.len or not r.envCells[id]:
      raise newException(WireError, "the replay's witness is malformed")
    let p = r.cells[id]
    # One more closure holds it (`wireGet` copies a closure in without
    # counting a reference): one more reference the child keeps.
    GC_ref(cast[ref RootObj](p))
    return p
  if size < sizeof(pointer) or size - sizeof(pointer) > r.data.len - r.pos:
    raise newException(WireError, "the replay's witness is malformed")
  var hc, ht, hd: int64
  r.getRaw(addr hc, 8)
  r.getRaw(addr ht, 8)
  r.getRaw(addr hd, 8)
  let delta = cast[uint](code) - cast[uint](hc)
  let rti = cast[pointer](cast[uint](ht) + delta)
  let f = cast[ptr UncheckedArray[int]](rti)
  let dtor = if hd == 0: 0 else: cast[int](cast[uint](hd) + delta)
  if f[0] != dtor or f[1] != size:
    raise newException(WireError, "a closure environment whose type the " &
                       "child does not find where the host's was")
  if dtor != 0 and (at >= r.envGet.len or r.envGet[at] == nil):
    raise newException(WireError, "the replay's witness is malformed")
  var e: ref RootObj
  unsafeNew(e, size)
  let p = cast[pointer](e)
  cast[ptr pointer](p)[] = rti
  # Numbered before it is filled, as the writer numbered it before writing.
  r.cells.add p
  r.envCells.add true
  r.ptrCells.add false
  r.cellSz.add 0
  if dtor == 0:
    r.getRaw(cast[pointer](cast[uint](p) + uint(sizeof(pointer))),
             size - sizeof(pointer))
  else:
    r.envGet[at](r, p)
  GC_ref(e)
  p

proc patchCell(w: var WireWriter; key: pointer; id: int) =
  ## RFC-0016 WIN-I5. A `ptr` written ahead of this cell names it now.
  var i = 0
  while i < w.patches.len:
    if w.patches[i].key == key:
      var v = int64(id)
      copyMem(addr w.data[w.patches[i].pos], addr v, 8)
      w.patches.del i
    else:
      inc i

proc wirePut*[T](w: var WireWriter; x: T) =
  w.deeper:
    when T is distinct:
      w.wirePut(distinctBase(T)(x))
    elif T is (SomeNumber | bool | char | enum | set | range):
      var v = x
      w.putRaw(addr v, sizeof(T))
    elif T is string:
      w.putLen(x.len)
      if x.len > 0:
        w.holdSpan(unsafeAddr x[0], x.len)
        w.putRaw(unsafeAddr x[0], x.len)
    elif T is seq:
      # RFC-0016 INT-30: an element that takes no bytes takes `wirePad`'s one.
      const pad = wireEmpty(typeof(x[0]))
      w.putLen(x.len)
      if x.len > 0: w.holdSpan(unsafeAddr x[0], x.len * sizeof(typeof(x[0])))
      let wasUnstable = w.unstable
      w.unstable = true
      for e in x:
        when pad: w.data.add wirePad
        w.wirePut(e)
      w.unstable = wasUnstable
    elif T is array:
      for e in x: w.wirePut(e)
    elif T is ref:
      if x == nil:
        w.putLen(-1)
      else:
        let key = cast[pointer](x)
        if key in w.cells:
          let id = w.cells[key]
          if w.scout:
            # A `ptr` met the cell first: it is a `ref` cell all the same.
            let lo = cast[uint](key)
            var seen = false
            for c in w.known:
              if c.lo == lo: seen = true
            if not seen:
              w.known.add (lo, lo + uint(max(1, sizeof(typeof(x[])))), -1)
          else:
            if w.envCells[id]:
              raise newException(WireError, "a `ref` at the address of a " &
                                 "closure environment, which the child cannot be given")
            if w.ptrCells[id]:
              raise newException(WireError, "a `ref` at the address of a " &
                                 "`ptr`'s cell, which the child cannot be given")
          w.putLen(id)
        else:
          let id = w.envCells.len
          w.holdSpan(key, sizeof(typeof(x[])))
          if w.scout:
            let lo = cast[uint](key)
            w.known.add (lo, lo + uint(max(1, sizeof(typeof(x[])))), -1)
          w.cells[key] = id
          w.envCells.add false
          w.ptrCells.add false
          w.patchCell(key, id)
          w.putLen(id)
          let wasUnstable = w.unstable
          w.unstable = false
          w.wirePut(x[])
          w.unstable = wasUnstable
    elif T is (tuple | object):
      for _, v in fieldPairs(x):
        w.wirePut(v)
    elif T is ptr:
      # RFC-0016 WIN-I4. A non-nil `ptr` to data crosses by value, with its
      # identity kept as a `ref`'s is (two pointers to one cell are one cell in
      # the child, and a cycle closes). Not carried, and declined by name: a
      # pointee that is not data (`ptrPointeeWhy`), and memory the wire holds
      # in another variable, `ref` cell or buffer, whose aliasing a copy would
      # drop. A `ptr` the solver's model puts in a witness is rebuilt by the
      # child from the model (`ChildWitness`), not carried here.
      if x.isNil:
        w.putLen(-1)
      else:
        when compiles(typeof(x[])):
          const why = ptrPointeeWhy(typeof(x[]))
        else:
          const why = "an untyped pointer"
        when why.len > 0:
          raise newException(WireError, "a non-nil `ptr` to " & why &
                             ", whose target the child cannot be given")
        else:
          let key = cast[pointer](x)
          let lo = cast[uint](key)
          let sp: Span = (lo, lo + uint(max(1, sizeof(typeof(x[])))), 0)
          # RFC-0016 WIN-I5. Into a variable handed over, or a `ref` cell the
          # wire carries: the child points at its own copy of that, at the same
          # offset. Across the edge of one, it cannot be told.
          var kind = -1
          var base = 0'u
          var which = 0
          if not w.scout:
            for g in w.globals:
              if g.hi > g.lo and overlaps(sp, g):
                if sp.lo >= g.lo and sp.hi <= g.hi:
                  kind = 0; base = g.lo; which = g.id
                  break
                raise newException(WireError, "a non-nil `ptr` into memory " &
                                   "another value the child is handed also " &
                                   "holds, across the edge of it")
            if kind < 0:
              for c in w.known:
                if overlaps(sp, c):
                  if sp.lo >= c.lo and sp.hi <= c.hi:
                    kind = 1; base = c.lo
                    break
                  raise newException(WireError, "a non-nil `ptr` into memory " &
                                     "another value the child is handed also " &
                                     "holds, across the edge of it")
          if kind >= 0:
            if w.unstable:
              raise newException(WireError, "a non-nil `ptr` into memory " &
                                 "another value the child is handed also " &
                                 "holds, from inside a seq element, whose " &
                                 "place in the child moves")
            w.putLen(-2)
            w.putLen(kind)
            if kind == 0:
              w.putLen(which)
            else:
              let ckey = cast[pointer](base)
              if ckey in w.cells:
                let cid = w.cells[ckey]
                if w.envCells[cid] or w.ptrCells[cid]:
                  raise newException(WireError, "a non-nil `ptr` into memory " &
                                     "another value the child is handed " &
                                     "also holds, at the address of a " &
                                     "closure environment or `ptr`'s cell")
                w.putLen(cid)
              else:
                w.patches.add (w.data.len, ckey)
                w.putLen(0)
            w.putLen(int(sp.lo - base))
          elif w.scout:
            if key in w.cells:
              w.putLen(w.cells[key])
            else:
              let id = w.envCells.len
              w.cells[key] = id
              w.envCells.add false
              w.ptrCells.add true
              w.putLen(id)
              let wasUnstable = w.unstable
              w.unstable = false
              w.wirePut(x[])
              w.unstable = wasUnstable
          elif key in w.cells:
            let id = w.cells[key]
            if not w.ptrCells[id]:
              raise newException(WireError, "a non-nil `ptr` at the " &
                                 "address of a `ref` cell or closure " &
                                 "environment, which the child cannot be given")
            for q in w.ptrSpans:
              if q.id == id and q.hi != sp.hi:
                raise newException(WireError, "a non-nil `ptr` into memory " &
                                   "another `ptr` of another type addresses")
            w.putLen(id)
          else:
            for h in w.holds:
              if overlaps(sp, h):
                raise newException(WireError, "a non-nil `ptr` into memory " &
                                   "another value the child is handed also " &
                                   "holds (a copy would drop the aliasing)")
            for q in w.ptrSpans:
              if overlaps(sp, q):
                raise newException(WireError, "a non-nil `ptr` into memory " &
                                   "another `ptr` addresses (a copy would " &
                                   "drop the aliasing)")
            let id = w.envCells.len
            w.cells[key] = id
            w.envCells.add false
            w.ptrCells.add true
            w.ptrSpans.add (sp.lo, sp.hi, id)
            w.putLen(id)
            let wasUnstable = w.unstable
            w.unstable = false
            w.wirePut(x[])
            w.unstable = wasUnstable
    elif T is (pointer | cstring):
      if not x.isNil:
        raise newException(WireError, "a non-nil `" & (when T is pointer: "pointer" else: "cstring") & "`, whose target the child cannot be given")
    elif (T is proc):
      # RFC-0016 PRC-02. By identity: the index of the routine in `procs`. A
      # closure type is a code pointer and an environment; one with an
      # environment holds the host's heap, which has no routine to name.
      # RFC-0016 W3-z R10: one with an environment crosses when its routine is
      # a slot allowed one (`envOk`) and the environment is its bytes alone
      # (`envRefusal`); the child rebuilds it (`getEnv`).
      if x.isNil:
        w.putLen(-1)
      else:
        when sizeof(T) > sizeof(pointer):
          let env = rawEnv(x)
          let code = rawProc(x)
        else:
          let env: pointer = nil
          let code = cast[pointer](x)
        var at = -1
        for i, p in w.procs:
          if p == code:
            at = i
            break
        # RFC-0016 W3-z R11: an environment whose destructor runs no user code
        # (`envBenign`) is named by the settle's scratch wire (a forked child
        # copies it) and written by its one value's codec (`envPut`) to a
        # re-executed child.
        var put: EnvPut = nil
        var skip = false
        if env != nil:
          if at < 0:
            raise newException(WireError, "a closure with a captured environment, whose routine the replayed code does not name (or names only inside a routine, where its address cannot be taken), which the child cannot be given")
          let plain = at < w.envOk.len and w.envOk[at]
          let benign = at < w.envBenign.len and w.envBenign[at]
          let why = envRefusal(env)
          if plain and why.len == 0:
            discard
          elif benign:
            let typed = envTypedRefusal(env)
            if typed.len > 0:
              raise newException(WireError, typed & ", which the child cannot be given")
            if w.scratch:
              skip = true
            elif at < w.envPut.len and w.envPut[at] != nil:
              put = w.envPut[at]
            elif at < w.envWhy.len and w.envWhy[at].len > 0:
              raise newException(WireError, w.envWhy[at])
            else:
              raise newException(WireError, "a closure whose captured environment has no codec, which the child cannot be given")
          elif not plain:
            raise newException(WireError, "a closure with a captured environment holding a value that is not its bytes alone (an address, a buffer or a type header), which the child cannot be given")
          else:
            raise newException(WireError, why & ", which the child cannot be given")
        if at < 0:
          raise newException(WireError, "a proc value naming no routine the replayed code names, so the child could not run it")
        w.putLen(at)
        when sizeof(T) > sizeof(pointer):
          if env == nil or skip: w.putLen(-1)
          else: w.putEnv(code, env, put)
    else:
      raise newException(WireError, "a value of an unmarshallable type")

proc wireGet*[T](r: var WireReader; x: var T) =
  r.deeper:
    when T is distinct:
      var b: distinctBase(T)
      r.wireGet(b)
      x = T(b)
    elif T is (SomeNumber | bool | char | enum | set | range):
      r.getRaw(addr x, sizeof(T))
    elif T is string:
      let n = r.getCount()
      x = newString(n)
      if n > 0: r.getRaw(addr x[0], n)
    elif T is seq:
      # RFC-0016 INT-30. Each element is backed by at least one byte (`wirePad`
      # for one that takes none), so `getCount` bounds the count by the bytes
      # left. The elements are added as they are read, never allocated ahead
      # of the bytes that back them: a count of 4 KiB elements backed by a byte
      # each must not allocate 4 KiB per byte before the witness runs out.
      const pad = wireEmpty(typeof(x[0]))
      let n = r.getCount()
      x.setLen(0)
      for i in 0 ..< n:
        when pad:
          var b: char
          r.getRaw(addr b, 1)
          if b != wirePad:
            raise newException(WireError, "the replay's witness is malformed")
        var e: typeof(x[0])
        r.wireGet(e)
        x.add move(e)
    elif T is array:
      for i in low(x) .. high(x): r.wireGet(x[i])
    elif T is ref:
      let id = r.getLen()
      if id < 0:
        x = nil
      elif id < r.cells.len:
        if r.envCells[id] or r.ptrCells[id]:
          raise newException(WireError, "the replay's witness is malformed")
        x = cast[T](r.cells[id])
      elif id == r.cells.len:
        new(x)
        GC_ref(x)       # the graph may hold it only through a later cycle
        r.cells.add cast[pointer](x)
        r.envCells.add false
        r.ptrCells.add false
        r.cellSz.add sizeof(typeof(x[]))
        r.wireGet(x[])
      else:
        raise newException(WireError, "the replay's witness is malformed")
    elif T is object:
      # RFC-0016 PRC-01. A case object: `fieldPairs` yields the discriminator and
      # then the fields of the branch it selects, so the writer's order (the
      # discriminator first, then the active branch) is read back by assigning
      # the discriminator before the branch is visited. `reset` first: the target
      # may hold another branch (a global), whose fields the assignment would
      # otherwise leave unreleased.
      reset(x)
      {.cast(uncheckedAssign).}:
        for _, v in fieldPairs(x):
          r.wireGet(v)
    elif T is tuple:
      for _, v in fieldPairs(x):
        r.wireGet(v)
    elif T is ptr:
      # RFC-0016 WIN-I4. A cell of the child's own, holding the pointee's
      # value, which every pointer to it shares.
      let id = r.getLen()
      if id == -2:
        # RFC-0016 WIN-I5. Into another value's memory: resolved by
        # `wireResolve`, once every variable and cell is there.
        let kind = r.getLen()
        let idx = r.getLen()
        let off = r.getLen()
        if kind < 0 or kind > 1:
          raise newException(WireError, "the replay's witness is malformed")
        x = nil
        r.fixes.add (cast[pointer](addr x), kind, idx, off)
      elif id < 0:
        x = nil
      elif id < r.cells.len:
        if r.envCells[id] or not r.ptrCells[id]:
          raise newException(WireError, "the replay's witness is malformed")
        x = cast[T](r.cells[id])
      elif id == r.cells.len:
        when compiles(typeof(x[])):
          const why = ptrPointeeWhy(typeof(x[]))
        else:
          const why = "an untyped pointer"
        when why.len > 0:
          raise newException(WireError, "the replay's witness is malformed")
        else:
          # Never freed: the child is a process that ends with its replay.
          x = cast[T](alloc0(max(1, sizeof(typeof(x[])))))
          r.cells.add cast[pointer](x)
          r.envCells.add false
          r.ptrCells.add true
          r.cellSz.add max(1, sizeof(typeof(x[])))
          r.wireGet(x[])
      else:
        raise newException(WireError, "the replay's witness is malformed")
    elif T is (pointer | cstring):
      x = nil
    elif (T is proc):
      let at = r.getLen()
      if at < 0:
        x = nil
      elif at < r.procs.len:
        when sizeof(T) > sizeof(pointer):
          # A code pointer and its environment (RFC-0016 W3-z R10), or none.
          var c: array[2, pointer]
          c[0] = r.procs[at]
          if c[0] == nil:
            raise newException(WireError, "the replay's witness is malformed")
          c[1] = r.getEnv(c[0], at)
          copyMem(addr x, addr c[0], sizeof(T))
        else:
          x = cast[T](r.procs[at])
      else:
        raise newException(WireError, "the replay's witness is malformed")
    else:
      raise newException(WireError, "a value of an unmarshallable type")

proc wireGetGlobal*[T](r: var WireReader; x: var T) =
  ## RFC-0016 WIN-I4. The child's variable `x` as the host wrote it. A value
  ## of nothing but plain data (no `ref`, `ptr` or closure: no cell of the
  ## wire) that the child's own start-up already holds, byte for byte, is not
  ## written again: a read-only global (a `let` array or tuple of a constant,
  ## which the C backend places in read-only memory) cannot be, and an equal
  ## value needs no write. What the host held that the child does not is
  ## written as before (`wireGet`).
  var own: WireWriter
  var same = false
  try:
    own.wirePut(x)
    let n = own.data.len
    same = own.envCells.len == 0 and n <= r.data.len - r.pos and
           (n == 0 or equalMem(addr own.data[0], addr r.data[r.pos], n))
  except WireError:
    same = false
  if same: r.pos += own.data.len
  else: r.wireGet(x)

proc wireGetLet*[T](r: var WireReader; x: var T) =
  ## RFC-0016 WIN-E. As `wireGet`, for a module-level `let` the re-executed
  ## child holds: the host's value is applied to `x` only where it differs
  ## from the one the child's own initialiser made. A `let` of a by-value type
  ## with a constant initialiser (an array, a tuple, a plain object) is emitted
  ## as read-only data, and a write through its address ends the process
  ## (SIGSEGV, access violation): the child died before the target and the
  ## replay never confirmed. A fork inherits the value and writes nothing, so
  ## this is what the re-exec child does to match it. A `let` the
  ## initialiser made differently from the host (read-only data cannot
  ## differ: its value is the compiler's) is written as before. Only a type
  ## with no pointer in it is compared: a `ref` or closure it holds has an
  ## identity the wire gives the child's other globals (`cells`), which
  ## keeping the child's own cell would split.
  ## The comparison is WIN-I4's (`wireGetGlobal`), made in place against the
  ## host's bytes: no value is read into a temporary, so a by-value `ptr` the
  ## let holds is fixed up (`wireResolve`) at the child's own variable, and the
  ## pointer-free test is the wire's own (no cell written), which a `ptr`
  ## fails as a `ref` or closure does.
  r.wireGetGlobal(x)
