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
    sskIf                  ## `if c1: ... elif c2: ... else: ...`

  SimArm* = object
    cond*: SimCond         ## nil: the `else`
    body*: seq[SimStmt]

  SimStmt* = ref object
    case kind*: SimStmtKind
    of sskPut, sskDel:
      onLoopKey*: bool     ## the key is the loop's key, else `key`
      key*: int64
    of sskIf:
      arms*: seq[SimArm]

  WalkEnd* = enum
    weEnds,                ## the walk ends: `visits` is every key Nim yields
    weHangs,               ## the walk never ends without yielding again
    weBounded,             ## more than the visit bound
    weOutOfRange           ## the walk reads past the slots (IndexDefect)

  SlotWalk* = object
    visits*: seq[int64]
    fin*: WalkEnd

func genHash*(key: int64): int64 =
  ## `genHash(key)` for an integer key (`hash[T: Ordinal]`).
  result = int64(hashWangYi1(cast[uint64](key)))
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
  let old = t.data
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

func put*(t: var SlotTable; key: int64) =
  ## `t[key] = v` (`putImpl`): a held key keeps its slot.
  if t.data.len == 0: t.data = newSeq[SlotCell](tabDefaultSlots)
  let hc = genHash(key)
  var index = t.rawGet(key, hc)
  if index >= 0: return
  if t.mustRehash:
    t.relay(t.data.len * 2, 0, false)
    index = t.rawGet(key, hc)
  t.rawInsert(key, hc, -1 - index)
  inc t.counter

func del*(t: var SlotTable; key: int64) =
  ## `t.del(key)`.
  if t.ordered:
    if t.counter == 0: return
    t.relay(t.data.len, key, true)
    return
  var i = t.rawGet(key, genHash(key))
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

func run*(t: var SlotTable; body: seq[SimStmt]; loopKey: int64) =
  ## The body's table changes for one loop key, in order.
  for s in body:
    case s.kind
    of sskPut: t.put(if s.onLoopKey: loopKey else: s.key)
    of sskDel: t.del(if s.onLoopKey: loopKey else: s.key)
    of sskIf:
      for arm in s.arms:
        if arm.cond == nil or arm.cond.holds(t, loopKey):
          t.run(arm.body, loopKey)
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
        t.run(body, k)
  result.fin = weEnds
