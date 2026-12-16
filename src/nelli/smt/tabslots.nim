## RFC-0016 W-19i. The slot layout of a `Table` / `OrderedTable` with integer
## keys, as `tables.nim` (Nim 2.2.10) lays it out, and the walk its `pairs` /
## `keys` iterators take over it while a loop body changes the table.
##
## Pure and VM-safe: the parser runs it at macro time over a table it can see
## whole (a local built by unconditional inserts on literal keys, a body whose
## table changes are unconditional or decided by the concrete loop key), to
## learn the keys Nim's walk visits and whether that walk ends.
##
## Followed exactly (`hashcommon.nim`, `tableimpl.nim`, `tables.nim`):
## - a key's hash code is `hashWangYi1(uint64(ord(key)))`, 0 replaced by
##   314159265 (`genHashImpl`); the probe starts at `hc and (slots - 1)` and
##   steps by one (`nextTry`);
## - an insert of a new key first initialises a storage-less table to 64
##   slots (`checkIfInitialized`), then doubles it when `mustRehash` holds
##   (`slots < counter + counter div 2 or slots - counter < 4`);
## - `enlarge` reinserts in entry order (an OrderedTable, following `next`)
##   or in slot order (a plain Table);
## - an OrderedTable's `del` rebuilds every slot in entry order (an emptied
##   slot's `next` is 0, which the iterator follows); a plain Table's `del`
##   empties the slot and backshifts the cluster (`delImplIdx`);
## - an OrderedTable's walk reads `next` before it yields (`forAllOrderedPairs`);
##   a plain Table's walk counts `0 .. high(t.data)` fixed at the start.
import std/hashes

const
  tabDefaultSlots* = 64   ## `initTable()`: `slotsNeeded(defaultInitialSize)`

type
  SlotCell* = object
    filled*: bool
    key*: int64
    hc*: int64
    next*: int             ## an OrderedTable's link; 0 in an empty cell

  SlotTable* = object
    ordered*: bool
    data*: seq[SlotCell]
    counter*, first*, last*: int

  SimCmp* = enum
    scEq, scLt, scLe

  SimCondKind* = enum
    sckKeyCmp,             ## the loop key against a literal
    sckLenCmp,             ## the table's current length against a literal
    sckAnd, sckOr, sckNot

  SimCond* = ref object
    case kind*: SimCondKind
    of sckKeyCmp, sckLenCmp:
      cmp*: SimCmp
      lit*: int64
      litLeft*: bool       ## `lit <op> x` rather than `x <op> lit`
    of sckAnd, sckOr:
      a*, b*: SimCond
    of sckNot:
      x*: SimCond

  SimStmtKind* = enum
    sskPut,                ## `t[key] = ...`
    sskDel,                ## `t.del(key)`
    sskClear,              ## `t.clear()` (RFC-0016 PRC-05n step 4c)
    sskCall,               ## a call's changes (`simCall`, RFC-0016 PRC-05n
                           ## step 4d): one statement of its caller
    sskIf,                 ## `if c1: ... elif c2: ... else: ...`
    sskBreak               ## RFC-0016 PRC-05n-b: the loop's `break`, which
                           ## only `viewTrace` with `breaks` follows

  SimArm* = object
    cond*: SimCond         ## nil: the `else` (unless `open`)
    body*: seq[SimStmt]
    open*: bool            ## RFC-0016 PRC-05n-b: the arm's condition is one
                           ## the simulation does not decide (`cond` nil):
                           ## both its outcomes are simulated
    sub*: bool             ## RFC-0016 PRC-05n-d: the arm's statements have
                           ## positions of their own: statement `j` of its
                           ## `subLen` is `subBase + j` (`SimStmt.at` of its
                           ## changes), numbered past the loop body's
                           ## top-level statements, as the parsed arm marks
                           ## them
    subBase*, subLen*: int

  SimStmt* = ref object
    at*: int               ## RFC-0016 PRC-05n step 4g: on a loop body's
                           ## top-level statement, its index in the body's
                           ## `stmtListItems` (the numbering the parsed body's
                           ## position marks share, `simPosMark`); 0 below.
                           ## RFC-0016 PRC-05n-d: on a statement of an arm
                           ## with positions (`SimArm.sub`), its own id
    case kind*: SimStmtKind
    of sskPut, sskDel:
      onLoopKey*: bool     ## the key is the loop's key, else `key`
      key*: int64
      hc*: int64           ## `key`'s hash code; 0: `genHash(key)` (an
                           ## integer key). RFC-0016 PRC-05n: a string key
                           ## is an id with its `genHashStr`.
    of sskClear:
      discard
    of sskCall:
      inner*: seq[SimStmt]
    of sskBreak:
      discard
    of sskIf:
      arms*: seq[SimArm]
      guarded*: bool       ## RFC-0016 PRC-05n-b: an arm is `open`; only
                           ## `viewTrace` runs it (one path per outcome),
                           ## never `run` / `walk`

  WalkEnd* = enum
    weEnds,                ## the walk ends: `visits` is every key Nim yields
    weHangs,               ## the walk never ends without yielding again
    weBounded,             ## more than the visit bound
    weOutOfRange           ## the walk reads past the slots (IndexDefect)

  SlotWalk* = object
    visits*: seq[int64]
    fin*: WalkEnd

  ViewState* = object
    ## RFC-0016 PRC-05n. What the slot an `mpairs` view is on holds at one
    ## point of an iteration: the table's keys there, and the slot's entry.
    iter*: int             ## the iteration (0-based)
    present*: seq[int64]   ## the keys present, ascending
    holds*: bool           ## the slot holds an entry
    held*: int64           ## its key, when it does
    reset*: bool           ## RFC-0016 PRC-05n step 4d: the slot was empty
                           ## when the loop body's statement making this
                           ## point began, and a change since reset it
                           ## (`clearImpl`; `delImplIdx` emptying it after a
                           ## key filled it): a value written through the
                           ## view on the dead slot is gone
    resetCall*: bool       ## the same from the start of the statement of
                           ## the routine the body calls (`sskCall`)
    at*: int               ## RFC-0016 PRC-05n step 4g: the loop body's
                           ## top-level statement this point is under
                           ## (`SimStmt.at`); -1 at the yield. PRC-05n-d: the
                           ## statement of an arm with positions
                           ## (`SimArm.sub`) when it is under one
    top*: int              ## RFC-0016 PRC-05n-d: the top-level statement
                           ## it is under (`at` when no arm statement is)
    code*: int64           ## RFC-0016 PRC-05n-b: the path code here: one
                           ## base-`pathRadix` digit (the outcome's index
                           ## plus one) per `guarded` `if` run so far in the
                           ## walk, as the parsed loop records it at run
                           ## time; 0 on a path through none

const
  pathRadix* = 16'i64
    ## RFC-0016 PRC-05n-b. The base of a path code (`ViewState.code`): a
    ## `guarded` `if` has at most `pathRadix - 1` outcomes (its arms and the
    ## fall-through), each a nonzero digit, so distinct outcome sequences
    ## have distinct codes.
  pathMaxDepth* = 15
    ## The most digits a path code holds: `pathRadix ^ 15` fits an `int64`.

type PathChooser* = object
  ## RFC-0016 PRC-05n-b. `viewTrace`'s enumeration of the outcomes of the
  ## `guarded` `if`s: the outcome taken at each one run so far (`picks`, an
  ## index into its reachable outcomes, `outs` of them), the position of the
  ## next (`pos`), and the code of the path so far.
  picks, outs: seq[int]
  pos, depth: int
  code: int64
  breaks: bool           ## a `break` ends the walk on its path
  broke: bool            ## this path's walk has ended so

func genHash*(key: int64): int64 =
  ## `genHash(key)` for an integer key (`hash[T: Ordinal]`).
  result = int64(hashWangYi1(cast[uint64](key)))
  if result == 0: result = 314159265

# RFC-0016 PRC-05n. `hash(x: string)` on Nim 2.2.10 (`pure/hashes.nim`,
# `hashFarm` without `-d:nimStringHash2`): FarmHash's `Fingerprint64`, ported
# line for line over the string's bytes (little-endian loads, as `load8e`),
# so the parser computes it at macro time. Validated against the native
# `hash` in `tsymex_0016_prc05n_farmhash`.
const
  fk0 = 0xc3a5c85c97cb3127'u64
  fk1 = 0xb492b66fbe98f273'u64
  fk2 = 0x9ae16a3b2f90404f'u64

func fLoad4(s: string; o = 0): uint64 =
  uint64(ord(s[o + 3])) shl 24 or uint64(ord(s[o + 2])) shl 16 or
  uint64(ord(s[o + 1])) shl 8 or uint64(ord(s[o]))

func fLoad8(s: string; o = 0): uint64 =
  fLoad4(s, o + 4) shl 32 or fLoad4(s, o)

func fShiftMix(v: uint64): uint64 = v xor (v shr 47)

func fRotR(v: uint64; bits: int): uint64 = (v shr bits) or (v shl (64 - bits))

func fLen16(u, v, mul: uint64): uint64 =
  var a = (u xor v) * mul
  a = a xor (a shr 47)
  var b = (v xor a) * mul
  b = b xor (b shr 47)
  b * mul

func fLen0to16(s: string): uint64 =
  let n = uint64(s.len)
  if s.len >= 8:
    let mul = fk2 + 2 * n
    let a = fLoad8(s) + fk2
    let b = fLoad8(s, s.len - 8)
    let c = fRotR(b, 37) * mul + a
    let d = (fRotR(a, 25) + b) * mul
    fLen16(c, d, mul)
  elif s.len >= 4:
    let mul = fk2 + 2 * n
    let a = fLoad4(s)
    fLen16(n + (a shl 3), fLoad4(s, s.len - 4), mul)
  elif s.len > 0:
    let a = uint64(ord(s[0]))
    let b = uint64(ord(s[s.len shr 1]))
    let c = uint64(ord(s[s.len - 1]))
    let y = (a + (b shl 8)) and 0xFFFF_FFFF'u64     # uint32 in `len0_16`
    let z = (n + (c shl 2))
    fShiftMix(y * fk2 xor z * fk0) * fk2
  else: fk2

func fLen17to32(s: string): uint64 =
  let mul = fk2 + 2 * uint64(s.len)
  let a = fLoad8(s) * fk1
  let b = fLoad8(s, 8)
  let c = fLoad8(s, s.len - 8) * mul
  let d = fLoad8(s, s.len - 16) * fk2
  fLen16(fRotR(a + b, 43) + fRotR(c, 30) + d, a + fRotR(b + fk2, 18) + c, mul)

func fLen33to64(s: string): uint64 =
  let mul = fk2 + 2 * uint64(s.len)
  let a = fLoad8(s) * fk2
  let b = fLoad8(s, 8)
  let c = fLoad8(s, s.len - 8) * mul
  let d = fLoad8(s, s.len - 16) * fk2
  let y = fRotR(a + b, 43) + fRotR(c, 30) + d
  let z = fLen16(y, a + fRotR(b + fk2, 18) + c, mul)
  let e = fLoad8(s, 16) * mul
  let f = fLoad8(s, 24)
  let g = (y + fLoad8(s, s.len - 32)) * mul
  let h = (z + fLoad8(s, s.len - 24)) * mul
  fLen16(fRotR(e + f, 43) + fRotR(g, 30) + h, e + fRotR(f + a, 18) + g, mul)

func fWeak32(s: string; o: int; a0, b0: uint64): (uint64, uint64) =
  let w = fLoad8(s, o)
  let x = fLoad8(s, o + 8)
  let y = fLoad8(s, o + 16)
  let z = fLoad8(s, o + 24)
  var a = a0 + w
  var b = fRotR(b0 + a + z, 21)
  let c = a
  a += x
  a += y
  b += fRotR(a, 44)
  (a + z, b + c)

func farmHash*(s: string): uint64 =
  ## `hashFarm(toOpenArrayByte(s, 0, s.high))`.
  if s.len <= 16: return fLen0to16(s)
  if s.len <= 32: return fLen17to32(s)
  if s.len <= 64: return fLen33to64(s)
  const seed = 81'u64
  var
    o = 0
    x = seed
    y = seed * fk1 + 113
    z = fShiftMix(y * fk2 + 113) * fk2
    v, w: (uint64, uint64)
  x = x * fk2 + fLoad8(s)
  let eos = ((s.len - 1) div 64) * 64
  let last64 = eos + ((s.len - 1) and 63) - 63
  while true:
    x = fRotR(x + y + v[0] + fLoad8(s, o + 8), 37) * fk1
    y = fRotR(y + v[1] + fLoad8(s, o + 48), 42) * fk1
    x = x xor w[1]
    y += v[0] + fLoad8(s, o + 40)
    z = fRotR(z + w[0], 33) * fk1
    v = fWeak32(s, o, v[1] * fk1, x + w[0])
    w = fWeak32(s, o + 32, z + w[1], y + fLoad8(s, o + 16))
    swap z, x
    inc o, 64
    if o == eos: break
  let mul = fk1 + ((z and 0xff) shl 1)
  o = last64
  w[0] += (uint64(s.len) - 1) and 63
  v[0] += w[0]
  w[0] += v[0]
  x = fRotR(x + y + v[0] + fLoad8(s, o + 8), 37) * mul
  y = fRotR(y + v[1] + fLoad8(s, o + 48), 42) * mul
  x = x xor w[1] * 9
  y += v[0] * 9 + fLoad8(s, o + 40)
  z = fRotR(z + w[0], 33) * mul
  v = fWeak32(s, o, v[1] * mul, x + w[0])
  w = fWeak32(s, o + 32, z + w[1], y + fLoad8(s, o + 16))
  swap z, x
  fLen16(fLen16(v[0], w[0], mul) + fShiftMix(y) * fk0 + z,
         fLen16(v[1], w[1], mul) + x, mul)

func genHashStr*(key: string): int64 =
  ## `genHash(key)` for a string key (`hash(x: string)`).
  result = cast[int64](farmHash(key))
  if result == 0: result = 314159265

func initSlotTable*(ordered: bool; slots: int): SlotTable =
  ## An empty table of `slots` slots (0: no storage yet, `var t: Table`).
  SlotTable(ordered: ordered, data: newSeq[SlotCell](slots), first: -1,
            last: -1)

func mustRehash(t: SlotTable): bool =
  t.data.len < t.counter + t.counter div 2 or t.data.len - t.counter < 4

func rawGet(t: SlotTable; key, hc: int64): int =
  ## The key's slot, or `-1 - slot` of the empty slot its probe ends at.
  if t.data.len == 0: return -1
  let msk = t.data.len - 1
  var h = int(hc and int64(msk))
  while t.data[h].filled:
    if t.data[h].hc == hc and t.data[h].key == key: return h
    h = (h + 1) and msk
  -1 - h

func rawInsert(t: var SlotTable; key, hc: int64; h: int) =
  t.data[h] = SlotCell(filled: true, key: key, hc: hc, next: -1)
  if t.ordered:
    if t.first < 0: t.first = h
    if t.last >= 0: t.data[t.last].next = h
    t.last = h

func probeEmpty(t: SlotTable; hc: int64): int =
  let msk = t.data.len - 1
  result = int(hc and int64(msk))
  while t.data[result].filled: result = (result + 1) and msk

func entryOrder(old: seq[SlotCell]; first: int): seq[int] =
  ## An OrderedTable's slots in entry order (`next` from `first`).
  var h = first
  while h >= 0:
    result.add h
    h = old[h].next

func relay(t: var SlotTable; slots: int; dropKey: int64; drop: bool) =
  ## `enlarge` (`drop` false, `slots` doubled) or an OrderedTable's `del`
  ## (`drop` true, the same `slots`): the cells reinserted in entry order
  ## (an OrderedTable) or slot order (a plain Table).
  var old = t.data
  let order =
    if t.ordered: entryOrder(old, t.first)
    else:
      var s: seq[int]
      for i in 0 ..< old.len: s.add i
      s
  t.data = newSeq[SlotCell](slots)
  t.first = -1
  t.last = -1
  for h in order:
    if not old[h].filled: continue
    if drop and old[h].key == dropKey:
      dec t.counter
      continue
    t.rawInsert(old[h].key, old[h].hc, t.probeEmpty(old[h].hc))

func hcOf(key, hc: int64): int64 =
  if hc != 0: hc else: genHash(key)

func put*(t: var SlotTable; key: int64; hc0 = 0'i64) =
  ## `t[key] = v` (`putImpl`): a held key keeps its slot. `hc0`: the key's
  ## hash code, 0 for `genHash(key)`.
  if t.data.len == 0: t.data = newSeq[SlotCell](tabDefaultSlots)
  let hc = hcOf(key, hc0)
  var index = t.rawGet(key, hc)
  if index >= 0: return
  if t.mustRehash:
    t.relay(t.data.len * 2, 0, false)
    index = t.rawGet(key, hc)
  t.rawInsert(key, hc, -1 - index)
  inc t.counter

func del*(t: var SlotTable; key: int64; hc0 = 0'i64) =
  ## `t.del(key)`.
  if t.ordered:
    if t.counter == 0: return
    t.relay(t.data.len, key, true)
    return
  var i = t.rawGet(key, hcOf(key, hc0))
  if i < 0: return
  let msk = t.data.len - 1
  dec t.counter
  while true:                     # `delImplIdx`, Knuth 6.4R
    let j = i
    t.data[i] = SlotCell()
    while true:
      i = (i + 1) and msk
      if not t.data[i].filled: return
      let r = int(t.data[i].hc and int64(msk))
      if not ((i >= r and r > j) or (r > j and j > i) or (j > i and i >= r)):
        break
    t.data[j] = t.data[i]

func clear*(t: var SlotTable) =
  ## `t.clear()` (`clearImpl`): every cell emptied, the slot count kept. An
  ## OrderedTable's `first` / `last` reset; its cells keep `next`, which
  ## `clearImpl` does not touch (a walk past it follows the old links).
  for c in t.data.mitems:
    c.filled = false
    c.key = 0
    c.hc = 0
  t.counter = 0
  if t.ordered:
    t.first = -1
    t.last = -1

func cmpHolds(c: SimCmp; x, lit: int64; litLeft: bool): bool =
  let (a, b) = if litLeft: (lit, x) else: (x, lit)
  case c
  of scEq: a == b
  of scLt: a < b
  of scLe: a <= b

func holds*(c: SimCond; t: SlotTable; loopKey: int64): bool =
  case c.kind
  of sckKeyCmp: cmpHolds(c.cmp, loopKey, c.lit, c.litLeft)
  of sckLenCmp: cmpHolds(c.cmp, int64(t.counter), c.lit, c.litLeft)
  of sckAnd: c.a.holds(t, loopKey) and c.b.holds(t, loopKey)
  of sckOr: c.a.holds(t, loopKey) or c.b.holds(t, loopKey)
  of sckNot: not c.x.holds(t, loopKey)

func run*(t: var SlotTable; body: seq[SimStmt]; loopKey: int64;
          loopHc = 0'i64) =
  ## The body's table changes for one loop key, in order.
  for s in body:
    case s.kind
    of sskPut:
      if s.onLoopKey: t.put(loopKey, loopHc) else: t.put(s.key, s.hc)
    of sskDel:
      if s.onLoopKey: t.del(loopKey, loopHc) else: t.del(s.key, s.hc)
    of sskClear:
      t.clear()
    of sskCall:
      t.run(s.inner, loopKey, loopHc)
    of sskBreak:
      discard
    of sskIf:
      for arm in s.arms:
        if arm.cond == nil or arm.cond.holds(t, loopKey):
          t.run(arm.body, loopKey, loopHc)
          break

func viewState(t: SlotTable; iter, slot: int): ViewState =
  ## RFC-0016 PRC-05n. The table's keys and the slot `slot`'s entry now.
  result.iter = iter
  for c in t.data:
    if c.filled: result.present.add c.key
  for i in 1 ..< result.present.len:       # insertion sort: VM-safe, small
    var j = i
    while j > 0 and result.present[j - 1] > result.present[j]:
      swap result.present[j - 1], result.present[j]
      dec j
  if slot < t.data.len and t.data[slot].filled:
    result.holds = true
    result.held = t.data[slot].key

type TraceAcc = object
  ## RFC-0016 PRC-05n step 4d. At the loop body's statement (0) and the
  ## called routine's (1) now being run: whether the view's slot was empty
  ## when it began, and whether a change since reset the slot.
  empty0, empty1, rs0, rs1: bool

func slotFilled(t: SlotTable; slot: int): bool =
  slot < t.data.len and t.data[slot].filled

func runTrace(t: var SlotTable; body: seq[SimStmt]; loopKey, loopHc: int64;
              iter, slot: int; states: var seq[ViewState];
              resized: var bool; depth: int; acc: var TraceAcc;
              ch: var PathChooser; subs: var seq[ViewState]; at = -1;
              top = -1) =
  ## RFC-0016 PRC-05n. `run`, recording the view's slot after each change.
  ## Step 4d: and whether the slot was reset (`ViewState.reset`), at the
  ## loop body's statement (`depth` 0) and at a called routine's (1); the
  ## changes of a call (`sskCall`) are one statement of its caller.
  ## Step 4g: each point under the body's top-level statement `at` (-1: the
  ## top level itself, each statement's own `SimStmt.at`).
  ## RFC-0016 PRC-05n-d: and `top` (`ViewState.top`, -1 likewise). An arm
  ## with positions (`SimArm.sub`) runs statement by statement, each its own
  ## `at`, and adds to `subs` the points a reload at each of its two
  ## positions can be at (`viewTrace`'s `byPos`): at `2 id`, the point it
  ## began at and its own; at `2 id + 1`, the last at or before its end. A
  ## statement of an arm the path does not take adds none.
  template runArm(arm: SimArm; a, tp: int) =
    if not arm.sub:
      t.runTrace(arm.body, loopKey, loopHc, iter, slot, states, resized,
                 depth, acc, ch, subs, a, tp)
    else:
      var q = 0
      for j in 0 ..< arm.subLen:
        if ch.broke: break
        let id = arm.subBase + j
        var began = states[^1]
        began.at = 2 * id
        began.top = tp
        began.reset = false
        began.resetCall = false
        subs.add began
        var ops: seq[SimStmt]
        while q < arm.body.len and arm.body[q].at == id:
          ops.add arm.body[q]
          inc q
        var first = states.len
        t.runTrace(ops, loopKey, loopHc, iter, slot, states, resized, depth,
                   acc, ch, subs, -1, tp)
        var after = began
        for x in first ..< states.len:
          if states[x].at == id:
            var own = states[x]
            own.at = 2 * id
            subs.add own
        if states.len > first: after = states[^1]
        after.at = 2 * id + 1
        subs.add after
  for s in body:
    if ch.broke: return
    let a = if at < 0: s.at else: at
    let tp = if top < 0: s.at else: top
    case s.kind
    of sskBreak:
      if ch.breaks: ch.broke = true
    of sskPut, sskDel, sskClear:
      let was = t.slotFilled(slot)
      if depth == 0:
        acc.empty0 = not was
        acc.rs0 = false
      if depth <= 1:
        acc.empty1 = not was
        acc.rs1 = false
      let slots = t.data.len
      t.run(@[s], loopKey, loopHc)
      if t.data.len != slots: resized = true
      if s.kind == sskClear or was and not t.slotFilled(slot):
        acc.rs0 = true
        acc.rs1 = true
      var st = t.viewState(iter, slot)
      st.reset = acc.empty0 and acc.rs0
      st.resetCall = acc.empty1 and acc.rs1
      st.at = a
      st.top = tp
      st.code = ch.code
      states.add st
    of sskCall:
      let e = not t.slotFilled(slot)
      if depth == 0:
        acc.empty0 = e
        acc.rs0 = false
      elif depth == 1:
        acc.empty1 = e
        acc.rs1 = false
      t.runTrace(s.inner, loopKey, loopHc, iter, slot, states, resized,
                 depth + 1, acc, ch, subs, a, tp)
    of sskIf:
      if s.guarded:
        # RFC-0016 PRC-05n-b: the outcomes the `if` can take here (an `open`
        # arm, or one whose condition holds, ending the scan; else the
        # fall-through, `arms.len`), one per path: `ch` names this path's.
        var outs: seq[int]
        var ends = false
        for i, arm in s.arms:
          if arm.open: outs.add i
          elif arm.cond == nil or arm.cond.holds(t, loopKey):
            outs.add i
            ends = true
            break
        if not ends: outs.add s.arms.len
        if ch.pos >= ch.picks.len:
          ch.picks.add 0
          ch.outs.add outs.len
        let o = outs[ch.picks[ch.pos]]
        inc ch.pos
        inc ch.depth
        ch.code = ch.code * pathRadix + int64(o + 1)
        # The arm's entry (or the fall-through's): the slot as it stands,
        # under the code the loop now holds; a reload there reads it.
        var st = states[^1]
        if st.at != a:
          st.reset = false
          st.resetCall = false
        st.at = a
        st.top = tp
        st.code = ch.code
        states.add st
        if o < s.arms.len:
          runArm(s.arms[o], a, tp)
        continue
      for arm in s.arms:
        if arm.cond == nil or arm.cond.holds(t, loopKey):
          runArm(arm, a, tp)
          break

func walk*(t: var SlotTable; body: seq[SimStmt]; maxVisits: int): SlotWalk =
  ## The keys Nim's `pairs` / `keys` yields over `t` while `body` runs after
  ## each yield, and how the walk ends. An OrderedTable: `next` read before
  ## the yield; more steps without a yield than there are slots is a cycle
  ## over an unchanged table, which never ends (`weHangs`). A plain Table:
  ## `0 .. high(t.data)` fixed at the start, read in the current slots.
  if t.ordered:
    if t.counter == 0: return SlotWalk(fin: weEnds)
    var h = t.first
    var idle = 0
    while h >= 0:
      if h >= t.data.len: return SlotWalk(visits: result.visits,
                                          fin: weOutOfRange)
      let nxt = t.data[h].next
      if t.data[h].filled:
        if result.visits.len >= maxVisits:
          return SlotWalk(visits: result.visits, fin: weBounded)
        let k = t.data[h].key
        result.visits.add k
        idle = 0
        t.run(body, k)
      else:
        inc idle
        if idle > t.data.len:
          return SlotWalk(visits: result.visits, fin: weHangs)
      h = nxt
  else:
    let hi = t.data.high
    for h in 0 .. hi:
      if h >= t.data.len: return SlotWalk(visits: result.visits,
                                          fin: weOutOfRange)
      if t.data[h].filled:
        if result.visits.len >= maxVisits:
          return SlotWalk(visits: result.visits, fin: weBounded)
        let k = t.data[h].key
        result.visits.add k
        t.run(body, k, t.data[h].hc)
  result.fin = weEnds

func viewTrace*(t: var SlotTable; body: seq[SimStmt]; maxVisits: int;
                stmts = 0; breaks = false; ids = 0):
    tuple[walk: SlotWalk, states, byPos: seq[ViewState]; clean: seq[bool];
          exact, exactAll: bool] =
  ## RFC-0016 PRC-05n. A plain Table's `walk` under an `mpairs` view: at the
  ## yield and after each change of each iteration, what the slot the view
  ## is on holds (`delImplIdx`'s backshift may move another entry into it or
  ## leave it empty). `exact` when no change resized the table (the view
  ## would be on the freed store) and, within an iteration, the keys present
  ## decide the slot: two points with the same keys and different entries
  ## there are told apart by nothing a read of the table sees.
  ## RFC-0016 PRC-05n step 4d: `clearImpl` resets every slot, the view's
  ## dead one included, and a `del` the slots it empties: a state says
  ## whether its statement reset the slot (`reset`, `resetCall`), and two
  ## empty states with the same keys and a different answer are not told
  ## apart either.
  ## RFC-0016 PRC-05n step 4g: `byPos`, for each iteration and each of the
  ## body's `stmts` top-level statements, the points a reload under that
  ## statement can be at: the statement's own (`ViewState.at`), and the one
  ## it began at (the last before it, the yield's at the first, carried with
  ## its `at` and no reset: the statement has reset nothing yet). `exact`
  ## compares the points of one statement only, as the loop's reload after a
  ## statement selects among them; `exactAll` compares every two points of
  ## an iteration (a reader that does not know the statement: a callee given
  ## the view).
  ## RFC-0016 PRC-05n step 4h: two positions per statement `k`, `2k` while it
  ## runs and `2k + 1` after it (the parsed body's marks before and after
  ## `items[k]`). `byPos` at `2k`: the point it began at and each of its own
  ## (a reload inside the statement may follow any of its changes); at
  ## `2k + 1`: the last point at or before it alone, the statement's last
  ## own point, else the one it began at (no reset: it reset nothing).
  ## `clean[p]`: no two points at position `p` of one iteration conflict and
  ## the trace is exact otherwise (no resize, every point at a statement), so
  ## a reload at `p` alone is exact; `exact`: every position clean.
  ## RFC-0016 PRC-05n-d: the statements of an arm with positions
  ## (`SimArm.sub`, ids `stmts ..< ids`) have two each too, their points
  ## gathered as the arm runs (`runTrace`'s `subs`); the top-level
  ## statement holding them keeps at `2k` only the points no such statement
  ## is under (`ViewState.top`), and at `2k + 1` the last point of all.
  result.exact = not t.ordered
  if t.ordered:
    result.walk = t.walk(body, maxVisits)
    return
  var resized = false
  # RFC-0016 PRC-05n-b: one walk per path through the `guarded` `if`s'
  # outcomes (depth first, `ch`), each from the table as the loop starts.
  # Every path must yield the same keys (the loop's walk is one), and the
  # paths' visits together stay within `maxVisits` (`tabSimMaxVisits`, the
  # one walk's bound): past it, or past `pathMaxDepth` digits, no trace.
  # With `breaks` (a body that splits so) a loop-level `break` ends its
  # path's walk: paths that break at different iterations are not one walk
  # otherwise.
  var t0 = t
  var ch = PathChooser(breaks: breaks)
  var subs: seq[ViewState]
  var visits = 0
  var firstPath = true
  template fail(e: WalkEnd) =
    result.walk.fin = e
    result.exact = false
    result.exactAll = false
    return
  while true:
    t = t0
    ch.pos = 0
    ch.depth = 0
    ch.code = 0
    ch.broke = false
    var keys: seq[int64]
    let hi = t.data.high
    for h in 0 .. hi:
      if h >= t.data.len: fail(weOutOfRange)
      if t.data[h].filled:
        if keys.len >= maxVisits: fail(weBounded)
        let k = t.data[h].key
        let it = keys.len
        keys.add k
        result.states.add t.viewState(it, h)
        result.states[^1].at = -1
        result.states[^1].top = -1
        result.states[^1].code = ch.code
        var acc: TraceAcc
        t.runTrace(body, k, t.data[h].hc, it, h, result.states, resized, 0,
                   acc, ch, subs)
        if ch.broke: break
    if ch.depth > pathMaxDepth: fail(weBounded)
    if firstPath: result.walk.visits = keys
    elif keys != result.walk.visits: fail(weBounded)
    firstPath = false
    visits += keys.len
    if visits > maxVisits: fail(weBounded)
    while ch.picks.len > 0 and ch.picks[^1] + 1 >= ch.outs[^1]:
      ch.picks.setLen ch.picks.len - 1
      ch.outs.setLen ch.outs.len - 1
    if ch.picks.len == 0: break
    inc ch.picks[^1]
  result.walk.fin = weEnds
  if resized: result.exact = false
  result.exactAll = result.exact
  # RFC-0016 PRC-05n-b: two points of one position on different paths are
  # told apart by the path code (the reload selects by it); a reader that
  # does not know it (`exactAll`: a callee given the view) compares every
  # two.
  func apart(a, b: ViewState): bool =
    a.iter == b.iter and a.present == b.present and
      (a.holds != b.holds or a.holds and a.held != b.held or
       not a.holds and (a.reset != b.reset or a.resetCall != b.resetCall))
  for i in 0 ..< result.states.len:
    for j in i + 1 ..< result.states.len:
      if apart(result.states[i], result.states[j]):
        result.exactAll = false
  result.clean = newSeq[bool](2 * max(stmts, ids))
  for p in 0 ..< result.clean.len: result.clean[p] = result.exact
  var i = 0
  while i < result.states.len:
    var j = i + 1      # the iteration's points: `i ..< j`, the yield first
    while j < result.states.len and result.states[j].at >= 0: inc j
    var last = result.states[i]
    var q = i + 1
    for k in 0 ..< stmts:
      var began = last
      began.at = 2 * k
      began.reset = false
      began.resetCall = false
      let first = result.byPos.len
      result.byPos.add began
      var after = began
      while q < j and result.states[q].top == k:
        last = result.states[q]
        after = last
        if last.at == k:
          var own = last
          own.at = 2 * k
          result.byPos.add own
        inc q
      for x in first ..< result.byPos.len:
        for y in x + 1 ..< result.byPos.len:
          if result.byPos[x].code == result.byPos[y].code and
             apart(result.byPos[x], result.byPos[y]):
            result.clean[2 * k] = false
      after.at = 2 * k + 1
      result.byPos.add after
    if q < j:          # a point past the statements: unread
      for p in 0 ..< result.clean.len: result.clean[p] = false
    i = j
  # RFC-0016 PRC-05n-d: an arm statement's positions, across iterations and
  # paths (told apart by the iteration, `apart`, and the code).
  for x in 0 ..< subs.len:
    if subs[x].at >= result.clean.len:
      for p in 0 ..< result.clean.len: result.clean[p] = false
      break
    for y in x + 1 ..< subs.len:
      if subs[x].at == subs[y].at and subs[x].code == subs[y].code and
         apart(subs[x], subs[y]):
        result.clean[subs[x].at] = false
  result.byPos.add subs
  for c in result.clean:
    if not c: result.exact = false
  if stmts == 0: result.exact = result.exactAll
