## RFC-0016 WIN-F3a. The observer behind `{.symexOpaque.}`: Z3-free, so a SUT
## that calls an opaque routine keeps `import nelli` free of the solver.
##
## `symexOpaque` (`symex.nim`) wraps the routine it marks: its own body moves
## into a nested proc, and the wrapper brackets the call of that proc with
## `opaqueObserveBegin` / `opaqueObserveArg` / `opaqueObserveEnd`. Those
## record one `OpaqueSample` per call -- the integer and boolean values of the
## arguments, and for a `ref object` argument the same for each of its fields
## by name, before the call and after it -- but ONLY while `opaqueObserving`
## is set. The replay child sets it (`replayproc.nim`, in `runChildBody` and
## `replayChildEntry`) and nothing else ever does, so the host's own runs and
## a user's native runs record nothing and pay one boolean test per call.
##
## The samples are hypotheses about an opaque function (Godefroid, "Higher-
## order test generation", PLDI 2011), never facts: the walk re-solves a
## refuted candidate under them and the replay confirms the new model.
##
## The state is process-global, not thread-local: the child is a single-
## threaded fork or re-exec, and a `threadvar` would hide a sample recorded
## on a thread the report is not written from.

import std/strutils

type
  OpaqueCell* = tuple[arg: int, field: string, val: int64]
    ## One observed value: argument index (0-based), the field name ("" for
    ## the argument itself), and the value as an `int64` (an unsigned 64-bit
    ## value keeps its bits).
  OpaqueSample* = object
    callee*: string          ## the routine's name, as the walk names it
    ins*: seq[OpaqueCell]    ## values before the call
    outs*: seq[OpaqueCell]   ## values after it (empty when it raised)
    raised*: string          ## the exception type's name; "" for a return

var opaqueObserving* = false
  ## Set by the replay child alone. Read by every wrapper call.
var opaqueByteBudget* = 0
  ## The report bytes the samples may take, set by the replay child alongside
  ## `opaqueObserving` from the report's own cap (`replayObservationBudget`,
  ## `replayproc.nim`). A sample is kept whole or not at all, so the child
  ## holds no more than it can write.
var opaqueBytes: int
var opaqueSamples*: seq[OpaqueSample]
var opaqueOpen: seq[OpaqueSample]
  ## The calls in flight, innermost last: an opaque routine may call another.

# ---- the wire: one line per sample -------------------------------------------
#
#   callee TAB raised TAB cells TAB cells LF      cells: i:field=v,i:field=v

proc cellsText(cs: seq[OpaqueCell]): string =
  for k, c in cs:
    if k > 0: result.add ','
    result.add $c.arg & ":" & c.field & "=" & $c.val

proc opaqueLine*(s: OpaqueSample): string =
  s.callee & "\t" & s.raised & "\t" & cellsText(s.ins) & "\t" &
    cellsText(s.outs) & "\n"

proc opaquePayload*(): string =
  ## The samples the child kept, as the report's `O` record carries them.
  {.cast(gcsafe).}:
    for s in opaqueSamples: result.add opaqueLine(s)

proc parseCells(t: string; into: var seq[OpaqueCell]): bool =
  if t.len == 0: return true
  for part in t.split(','):
    let colon = part.find(':')
    let eq = part.rfind('=')
    if colon < 1 or eq < colon: return false
    var arg: int
    try: arg = parseInt(part[0 ..< colon])
    except ValueError: return false
    var v: BiggestInt
    try: v = parseBiggestInt(part[eq + 1 .. ^1])
    except ValueError: return false
    into.add (arg: arg, field: part[colon + 1 ..< eq], val: int64(v))
  true

proc opaqueDecode*(payload: string): seq[OpaqueSample] =
  ## The host's half. A line that does not parse drops that sample, never the
  ## result: the samples are hypotheses, and a lost one costs a round.
  for line in payload.splitLines:
    if line.len == 0: continue
    let f = line.split('\t')
    if f.len != 4 or f[0].len == 0: continue
    var s = OpaqueSample(callee: f[0], raised: f[1])
    if parseCells(f[2], s.ins) and parseCells(f[3], s.outs):
      result.add s

proc opaqueObserveBegin*(callee: string) =
  if not opaqueObserving: return
  {.cast(gcsafe).}:
    opaqueOpen.add OpaqueSample(callee: callee)

proc opaqueObserveCell*(post: bool; arg: int; field: string; val: int64) =
  if not opaqueObserving: return
  {.cast(gcsafe).}:
    if opaqueOpen.len == 0: return
    if post: opaqueOpen[^1].outs.add (arg: arg, field: field, val: val)
    else: opaqueOpen[^1].ins.add (arg: arg, field: field, val: val)

proc opaqueObserveEnd*(raised: string) =
  if not opaqueObserving: return
  {.cast(gcsafe).}:
    if opaqueOpen.len == 0: return
    var s = opaqueOpen.pop()
    s.raised = raised
    if raised.len > 0: s.outs.setLen 0
    let size = opaqueLine(s).len
    if opaqueBytes + size <= opaqueByteBudget:
      opaqueBytes += size
      opaqueSamples.add s

func opaqueBits[T: SomeInteger | bool](x: T): int64 =
  when T is bool: (if x: 1'i64 else: 0'i64)
  elif T is SomeUnsignedInt: cast[int64](uint64(x))
  else: int64(x)

template opaqueObserveArg*(post: bool; i: int; x: typed) =
  ## Record argument `x` (index `i`) when its type is observable: an integer
  ## or a bool by value; a `ref object` by each integer or bool field. Any
  ## other type records nothing. `x` is read, never written.
  when typeof(x) is SomeInteger or typeof(x) is bool:
    if opaqueObserving: opaqueObserveCell(post, i, "", opaqueBits(x))
  elif typeof(x) is ref object:
    when compiles(block:
        for n, v in fieldPairs(x[]): discard):
      if opaqueObserving and not x.isNil:
        for n, v in fieldPairs(x[]):
          when v is SomeInteger or v is bool:
            opaqueObserveCell(post, i, n, opaqueBits(v))
