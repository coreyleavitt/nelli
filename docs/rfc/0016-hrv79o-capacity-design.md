# RFC-0016 HRV-79o: a symbolic capacity on seq values (design)

Status: design, no source change. Base `fa2f10bf` on `wip/w7-hrv79o`
(walker 1029 placeholder). Category: native-parity-hardening.

## 1. Problem

A store `s[i] = rhs()` whose `rhs` shrinks or replaces the captured seq `s`
lands, natively, in the buffer `s` holds AFTER the call (generated C at the
pinned proc-local shape: `T5_ = g(); if (*nimErr_) goto ...; s.p->data[ix] =
T5_;`; generated C++: the single statement `s.p->data[ix] = g();`, whose
right operand C++17 sequences before the left). The bounds check reads the
ENTRY length in both. So an index below the new length is an ordinary store;
an index at or past the new length but below the buffer's CAPACITY is a write
into spare capacity (defined; ASan clean; invisible; a later regrow zeroes
it); an index at or past the capacity is a heap-buffer-overflow (UB).

`fa2f10bf` halts every index at or past the new length as
`ubArrayOutOfBounds`. That is a FALSE UB verdict on the in-capacity side,
and section 6 shows it is the common side at the pinned shapes: under Nim's
copy rules the pins x1, d3, d7, j9d all keep a capacity that covers the
stored index. The walker has no capacity (symval.nim:262-315: `seqLen`,
`seqDataRaw`, `seqDataMore`, nothing else), so it cannot tell the two sides
apart today.

Item 3 (a grow past the entry length after a shift) is exact on c when the
store address is read after the call; a store whose address is read BEFORE a
reallocating grow goes to the freed buffer (use-after-free). Whether a grow
reallocates is a capacity question too.

## 2. Nim 2.2.10 capacity rules (ORC)

Paths: `L` = `/opt/nim/2.2.10-patched/lib` in `localhost/nelli-dev`
(`seqs_v2.nim`, `strs_v2.nim`, `sequtils.nim` are byte-identical to upstream
v2.2.10; `system.nim` is patched at 1150, image lines cited); `C` = upstream
`compiler/` at tag v2.2.10 (the image ships no compiler sources; the patched
compiler is assumed to match in `ccg*`/`liftdestructors`; the nimcache in
`scratchpad/w7p/pin/nc_*` confirms the codegen claims used below).

Layout: `NimSeqPayload[T] = object cap: int; data: UncheckedArray[T]`,
`NimSeqV2[T] = object len: int; p: ptr NimSeqPayload[T]`
(L/system/seqs_v2.nim:24-31). `strlitFlag = 1 shl (sizeof(int)*8 - 2)`
(L/system.nim:1076) marks a static literal payload; `capacity()` masks it
(seqs_v2.nim:210). A nil payload is the only cap-0 state (`newSeqPayload(0)`
returns nil, seqs_v2.nim:44-49), so `cap == 0 <=> p == nil`.

Growth: `resize(old)` (L/system/strs_v2.nim:63-66, shared by seqs):
`if old <= 0: 4 elif old <= high(int16): old * 2 else: old div 2 + old`.
`prepareSeqAddUninit` (seqs_v2.nim:97-116): nil payload -> allocated at
EXACTLY `len+addlen` (99-100, so the `<= 0 -> 4` arm is unreachable);
otherwise `newCap = max(resize(oldCap), len+addlen)` (106); a literal payload
is copied into fresh memory (107-111), any other `alignedRealloc`s (113-115),
which under Nim's allocator is always alloc+copy+dealloc, never in place
(L/system/alloc.nim:1313-1319); only `-d:useMalloc` may extend in place.
Define for the model

    grow(cap, need) = ite(need <= cap, cap,
                      ite(cap == 0, need, max(resize(cap), need)))
    realloc(cap, need) = need > cap

| Op | Capacity after | Cite |
|---|---|---|
| `newSeq[T](n)` | exactly n (0 -> nil) | L/system.nim:633-651; mNewSeq -> seqs_v2 `newSeq` (C/ccgexprs.nim:2554-2557) = `shrink(s,0); setLen(s,n)` (seqs_v2.nim:183-185), nil path exact |
| `newSeq(s, n)` on existing `s` | keeps payload if cap >= n else `grow(cap, n)` | seqs_v2.nim:184, 174-175 |
| `newSeqOfCap(c)` | len 0, exactly c | C/ccgexprs.nim:1490-1495; seqs_v2.nim:51-58 |
| `newSeqUninit(n)` | exactly n | L/system.nim:1671-1677, 1693-1697, 1715 (`newSeqOfCap` + len) |
| `@[a,b,c]` non-constant | exactly 3 | `genArrToSeq` -> `genSeqConstr` `newSeqPayload(n.len)` (C/ccgexprs.nim:1633-1638, 1658-1660) |
| `@[1,2,3]` constant | static payload cap 3 with strlitFlag; reaches a variable only through `=copy` (below) | C/semfold.nim:322-324; C/ccgexprs.nim:3439-3456; C/injectdestructors.nim:1221-1228 (`isDangerousSeq` 510-512 forces `genCopy`) |
| `@[]` | nil, 0 | seqs_v2.nim:44-49 |
| `add(x)` | `grow(cap, len+1)`; reallocs iff `len+1 > cap` (cap 4 + one add -> 8) | seqs_v2.nim:147-164 (`(cap and not strlitFlag) < oldLen+1`), C/ccgexprs.nim:2520-2523 |
| `add(openArray)` | `setLen(len + y.len)` policy | L/system.nim:1205-1207 |
| `setLen` up | `grow(cap, newLen)`; new slots `default(T)` | seqs_v2.nim:170-181; C/ccgexprs.nim:1945-1948 |
| `setLen` down, `setLen(0)` | `shrink`, cap kept | seqs_v2.nim:168-169, 119-130 |
| `shrink`, `setLenUninit`, `grow` | cap kept / `setLen` policy | seqs_v2.nim:119-130, 212-235, 132-139 |
| `pop` | `move s[L]; shrink`, cap kept | L/system.nim:1961-1963 |
| `del(i)` | swap with last, `setLen`, cap kept | L/system.nim:1250-1252 |
| `delete(i)` | shift, `setLen(xl-1)`, cap kept | L/system.nim:2142-2145 |
| `delete(slice)` | shift, `setLen`, cap kept | L/pure/collections/sequtils.nim:636-648, 669-677 |
| `insert(item, i)` | `setLen(xl+1)` -> `grow(cap, len+1)` | L/system.nim:1259-1265; sequtils.nim:695-698 |
| `=copy` (dst = src) | `if sameSeqPayload: return; setLen(dst, src.len); copy` -> dst KEEPS its payload when cap >= src.len, else `grow(capDst, lenSrc)`; nil dst -> exactly lenSrc | C/liftdestructors.nim:625-662 (`fillSeqOp`, asgn arm 633-647, `setLenSeqCall` 577-582, `nimCopySeqPayload` 605-623 / seqs_v2.nim:190-199) |
| `=dup` (`var t = s` as a real copy) | exactly lenSrc | C/liftdestructors.nim:627-632 |
| `=sink`, move | dst takes src payload: cap = capSrc; src `wasMoved` (len 0, nil, cap 0) | C/liftdestructors.nim:648-653; C/ccgexprs.nim:2371-2375, 2357-2364 |
| `&` (all three) | fresh `newSeq(result, total)`: exactly lenL + lenR | L/system.nim:1519, 1534, 1548 |
| `reset`, `wasMoved` | nil, 0 | L/system.nim:931-940 |
| `=destroy` | frees unless strlitFlag | C/liftdestructors.nim:654-657; C/ccgexprs.nim:2427-2432 |

Whether `dst = src` is a copy or a sink, and whether `var t = s` is a real
copy or a cursor alias, is decided by the compiler's move analysis, not the
source text. Nimcache evidence at the pinned shapes (`scratchpad/w7p/pin/
nc_c_dbg/@mq.nim.c`): x1 (`var t = s; t.delete(0); s = t`): `eqcopy(&t, s)`
then `eqsink(&s, t)` (lines 254, 257); x2 (`s.delete(0); var t = s; s = t`):
no copy at `var t = s` and `eqcopy(&s, t)` (line 474), i.e. `t` was inferred
a cursor (never mutated) and the assignment back is a copy. Hence x1 leaves
`s` with cap 4 (sunk from a cap-4 copy) and x2 leaves `s` with cap 4 (its own
payload kept), which is why both probes are ASan clean at index 3.

Evaluation order of `s[i] = g()` (C/ccgstmts.nim:1682-1702 `genAsgn`,
C/ccgcalls.nim:96-167 `fixupCall`): the LHS is a text snippet `s.p->data[i]`
(C/ccgexprs.nim:1133-1134), never a precomputed pointer. On c with goto
exceptions (default, C/commands.nim:548-559) a call that can raise (every
closure call) goes through a temp: `tmp = g(); check; s.p->data[i] = tmp;`
so `s.p` is read AFTER the call. On cpp (`excCpp`) the single statement
`s.p->data[i] = g();` is emitted; C++17 sequences `g()` first. Element types
with a destructor go through `=sink(s[i], g())` with `g()` in a temp
statement first on both backends (C/injectdestructors.nim:290-311;
C/cgen.nim:769-780). The only order-unspecified case is c with a `g` that
cannot raise (not a closure). Agent 1's module-level cpp use-after-free
(`scratchpad/w7p/p2.nim`) is therefore NOT explained by the codegen rules
above and its nimcache was not kept; section 8 makes re-probing it a
prerequisite of the cpp item-3 rule.

## 3. Where the capacity lives

Follow the table precedent exactly (symval.nim:339-351 `tabCapKnown`,
`tabCap`, `tabCapFor`; `tabCapacityKnown` 870; `withTabCap` 876; joined at
walk_expr.nim:3267-3268):

    of svSeq:
      ...
      seqCap*: SeqCap          # new

    type SeqCapKind = enum scUnknown, scKnown, scFree
    SeqCap = object
      kind: SeqCapKind
      term: Z3Int              # scKnown: ground or derived; scFree: the var once made
      forLen: Z3AnyAst         # the seqLen.raw the term describes

- `scUnknown` is the zero value, so every one of the ~35 `mkSeqSV` sites
  (section 2 of the walker map: symval, heap_model, lower_expr, runtime,
  runtime_strings, walk_expr, walk_solve, 8 modules) fails CLOSED for free.
  `withSeqArrsOf` (heap_model.nim:3657) copies the object, so an array-only
  rebuild inherits the cap; that is correct, element stores keep the cap.
- `forLen` guards the way `tabCapFor` does: `seqCapacityKnown(sv)` answers
  true only when `sv.seqCap.kind != scUnknown` and `forLen` is the same AST
  as `sv.seqLen.raw`. A site that rebuilt the length without carrying the
  cap (a new `mkSeqSV`) is caught by the guard, not by a review.
- `scFree` is the lazily materialised case: a seq allocated by `allocateSym`
  (heap_model.nim:5221-5232, a parameter or a fresh local) gets
  `kind = scFree, term = nil`. No Z3 term exists until an addressing rule
  reads it; then `seqCapTerm(sv, p)` creates `mkIntVar(base & ".cap")`,
  asserts `cap >= len` on the reading path's pc, stores it in a per-walk
  table keyed by `astId(seqLen.raw)` so that every later read of the same
  length term gets the same var (SymVals are copied by value, so the table,
  not the field, is the identity), and upgrades the SymVal in hand to
  `scKnown`. Nothing is asserted when nothing reads it: zero cost.
- `sameSymVal` (symval.nim:916-927) and `sameSV` (walk_expr.nim:2949) do NOT
  compare the cap: two values with the same len and arrays are the same
  buffer, and `classifyCapture` must keep answering as today. `flatFreshAny`
  (walk_solve.nim:8216-8219) leaves the cap unknown (it is a fresh value).
  No codec or cache work: no SymVal is serialised (symex_codec/cache never
  touch SymVal).

Update rules (section 2 of the walker map gives the sites; each derives the
new cap in the same expression that derives the new len):

| Site | cap' |
|---|---|
| `lowerSeqLit` (lower_expr.nim:5093, 5186, 5196) | `n`, ground |
| `lowerSeqNew` (5218; ofCap 5251, uninit 5268, zeroed 5269) | `n` (ofCap: `c`, len 0; today `n` is dropped at 5248-5253) |
| slice (6525), `&` (6635), split/chars (runtime_strings), HOF results, `keys` | exactly the new len (fresh `newSeq`) |
| `add` (6768) | `grow(cap, len+1)` |
| `del`/`delete` (6945, 6968), `pop` (runtime.nim:2189), `setLen` shrink (2467) | cap kept |
| `insert` (7016, 7054) | `grow(cap, len+1)` / kept |
| `setLen` grow (2488) | `grow(cap, newLen)` |
| index store (runtime.nim:2092), `conformSV` (317, 334) | kept (arrays only) |
| `defaultZero`, placeholder, `reset`/`wasMoved` (`parseZeroWrite`) | 0, ground |
| whole assignment `dst = src` | section 4 |
| join: `joinSV` (walk_expr.nim:3189-3204) and `iteSV` (heap_model.nim:4118-4198) | both known: `ite(sel, t.cap, e.cap)`; either unknown: unknown; either free and the other known: materialise the free one first, then `ite` |
| heap cell leaf | deferred, see fork F3; a seq loaded from a cell (`svWithLeaves`, heap_model.nim:1663-1668) is `scUnknown` |

`grow`, `resize` and `realloc` are three small pure helpers next to
`mkSeqSV`; `resize` uses the exact 32767 threshold.

## 4. Whole assignment: copy, sink, cursor

Today `dst = src` rebinds the name to the same SymVal (no term is rebuilt),
which silently gives `dst` the SOURCE's capacity: that is the sink rule, and
it is wrong for a copy. The walker cannot see the compiler's move analysis,
so the model is a candidate set:

    capCopy = grow(capDst, lenSrc)     # =copy: dst keeps its payload when it fits
    capSink = capSrc                   # =sink / cursor alias

- `src` is an rvalue call result, `&`, slice, `newSeq*`, `pop`: sunk,
  `cap' = capSink` (exact).
- `src` is a non-empty literal: COPIED (`isDangerousSeq`), `cap' = capCopy`
  with `lenSrc = n` (exact). This is the d3/j9d case: `s = @[7]` into a cap-3
  `s` leaves cap 3.
- `src` is a named local or field: copy or sink depending on last-use and
  cursor inference. Rule: when `capCopy` and `capSink` fold to the same
  value, `cap' = ` that value (x1: both 4; d7: both 3); otherwise `cap'` is
  `scUnknown` with the reason recorded, and the first addressing rule that
  needs it declines by name (`ceCaptureByRefUnmodelled`, needle "capacity
  depends on move analysis"). Soundness first: a free cap here would admit
  a UB witness Nim never produces (x2's `s = t` is a copy, cap 4, but a sink
  reading gives 3).
- `var t = src` (a definition): `=dup` gives exactly `lenSrc`; a cursor
  alias gives `capSrc`. Same agreement rule. (x1's `var t = s` with `s` at
  cap 4 = len 4: agree. d8's `var t = s` after `setLen(1)`: 1 vs 3,
  disagree; `s = t` then disagrees too: d8 declines.)
- `wasMoved` on the source of a sink (len 0, cap 0) only matters if the
  source is read again; it is read again only on a copy, so leave the source
  unchanged (the agreement rule already covers the ambiguous case).

Fork F1 (section 8) is whether to go beyond the agreement rule and mirror
the compiler's two analyses (a local never mutated after `var t = s` is a
cursor; a last use of a non-cursor local on the right of `=` is a sink).
That would make x2 and d8 exact (both cap 4 / 3 at the pins, matching the
nimcache), at the cost of modelling an optimiser.

## 5. Verdict rules at the element store

`walkIndexAssignArm` (runtime.nim:1812-2106), at the point `recvNow` and
`replaced` are known (2028-2051). `idx` is the stored index (bounds-checked
against the ENTRY length at 1959-1963, the native check), `lenNew =
recvNow.seqLen`, `capNew = seqCapTerm(recvNow)`:

Item 1, `cmReplaced` and `cmShrunk` (the same code, one rule; today
`cmShrunk` stores at any index the entry admitted, which is right only
because a shrink keeps the cap and `idx < lenEntry <= capEntry`):

    inNew   = idx < lenNew                 -> ordinary store into recvNow's arrays
    spare   = lenNew <= idx and idx < capNew -> defined; the store is DROPPED
              (invisible: no array change, no len change; a later regrow's
              zero-fill (walkSetLenArm 2474-2488) and `add`'s store at
              `oldLen` already model what native code reads back)
    past    = capNew <= idx                -> decideUndefined(ubArrayOutOfBounds)
              on both backends (the write is outside the allocation; the
              kind's doc, errorkind.nim:785, "writes memory outside the
              container", fits; no new kind)

`capNew` unknown: decline by name (the needle above). `capNew` free (a
parameter seq replaced by a shorter copy of itself): the var is materialised
and `past` is a GENUINE witness (a caller may pass a seq whose capacity
equals its length), so the halt is right.

Item 3, growth (`classifyCapture` answers `cmReject` for a longer `after`,
runtime.nim:1747-1748, 2012; d1, d6, m13-like shapes). Let `lenEntry =
recvSV.seqLen`, `capEntry = seqCapTerm(recvSV)`, and `realloc = lenNew >
capEntry` computed from the recorded exits (an exit that grew the seq is not
recorded today, 8960-8989; slice 3 records it with its `lens`):

- c (`buildSemantics.backend == beC`, buildprofile.nim:120, 188-192): the
  address is read after the call (section 2), so the store lands in the
  post-call buffer: `idx < lenEntry <= lenNew`, always in range, exact on
  both the realloc and the no-realloc path. The capacity is NOT needed on c.
- cpp (`beCpp`): at the pinned proc-local shapes the generated statement is
  `s.p->data[i] = g()` and C++17 sequencing plus the 36 agreeing probes say
  the address is read after the call, the same as c. The module-level
  divergence (agent 1: use-after-free iff the grow reallocated) is not
  explained by the codegen rules and must be re-probed with its nimcache
  kept before cpp is declared exact (fork F2). Until then the cpp rule is
  the conservative one: `not realloc` -> exact as c; `realloc` -> a named
  decline (`ceCaptureByRefUnmodelled`, needle "store address before a
  reallocation"), never a UB verdict, because a halt would be a wrong
  verdict if the proc-local reading is the true one.
- If F2 resolves to "cpp reads the address before the call on some shape
  the walker reaches", that path is a use-after-free. No UbKind fits
  (errorkind.nim:757-811; `ubArrayOutOfBounds` says "outside the container",
  a freed buffer is a different defect class). Proposed kind
  `ubFreedSeqBuffer` ("an element store into a seq buffer a reallocation
  freed; cpp reads the element address before the value call"), appended
  after `ubInactiveVariantField` (811) ahead of `feHostUnadmitted` (812),
  with the `UbKind` range (844) widened, the ordinal pin chain (848-862)
  extended, a `KindInfo` row (1241-1250, `dcOmitted`/`sevError`), and a
  `soundnessMetaVersion` bump (the ordinals are persisted in codec v4).
  That is a slice of its own and only if F2 needs it.

The hoisted-call pins d1/d2 in `hrv79o_stringshift` (`s[3] = 1 + g()`):
stay `pinDecline` ("operator operand"); converting them needs the capture
record the preamble-hoisted call does not leave (agent 2), out of scope.

## 6. Pins that must change back

(Superseded in part by section 9: S0 probed d3 and j9d as true UB, so only
x1, x2, c1, d7, d8 change back.)

fa2f10bf converted these to `ubArrayOutOfBounds`. Under section 2 the
native capacity at each is (entry literal cap = len; all proc-local):

| Pin | Shape | cap at the store | idx | Verdict under the model | fa2f10bf |
|---|---|---|---|---|---|
| hrv79k x1 | copy, delete(0), `s = t` (sink of a cap-4 copy) | 4 | 3 | exact, spare: `s.len == 3` sat, tUndefined unsat | UB halt (false) |
| hrv79k x2 | delete(0), `var t = s` (cursor), `s = t` (copy) | 4 natively; model: {3,4} disagree | 3 | agreement rule: decline by name; F1 mirror: exact spare | UB halt (false) |
| hrv79l c1 | = x1 with `s.len == 3` target | 4 | 3 | exact sat | UB halt (false); c1 also carries the run-after-a-decline regression, which then needs x2 (still declined under the agreement rule) or the cpp realloc decline |
| hrv79j d3 | `s = @[7]` into cap 3 (literal copied) | 3 | 2 | exact spare, `s.len == 1` sat, tUndefined unsat | UB halt (false) |
| hrv79j j9d | `s = @[7,8]` into cap 4, `s[a]`, a in 0..3 | 4 | a | exact: a < 2 stores, 2 <= a < 4 spare; tUndefined unsat | UB halt (false) |
| hrv79j d7 | copy, setLen(1), `s = t` | 3 (copy: 3 kept; sink: t's 3) | 2 | exact spare | UB halt (false) |
| hrv79j d8 | setLen(1), `var t = s`, `s = t` | 3 natively (cursor + copy); model {1,3} | 2 | agreement rule: decline; F1: exact spare | UB halt (false) |
| hrv79j j8, j11; hrv79k x1i, x2i (in-length twins) | | | | unchanged, exact | exact |

Every one of these needs a NATIVE re-probe at exactly the pin shape (c and
cpp, debug, release, ASan) with the nimcache kept, before its RED pin is
written: agent 3 probed only x1/x2. A true-UB witness for the `past` arm
needs a shape whose capacity is forced: `newSeqOfCap`/`setLen`-derived or a
sunk rvalue, e.g. `s = s[1..^1]` (slice: fresh buffer, cap == len 3) then
`s[3] = ...`, or `s = newSeq[int](1)` then `s[2]`; both are
heap-buffer-overflows natively (to be probed) and give the model's
`ubArrayOutOfBounds` a native-faithful witness.

## 7. Slices (TDD, at most 3 modules each, producer first)

Every slice: RED pin = native-faithful witness (`pinFind` sat) plus a
refuting twin (unsat), probed natively first; GREEN; the pins fa2f10bf
converted that the slice changes back are listed. Walker stays 1029; the
lineage bullet text is amended per slice. New test file
`tests/tsymex_0016_hrv79o_capacity.nim` (registered next to
`hrv79o_stringshift`), floor `>= 1029`.

S0 (probe only, no source): re-probe x1, x2, c1, d3, j9d, d7, d8 and the
two forced-capacity true-UB shapes natively, nimcache kept (`--nimcache`,
read the `eqcopy`/`eqsink`/`prepareSeqAdd` lines); re-probe agent 1's
module-level p2.nim shape E/D on cpp with its nimcache kept and read the
store statement. Output: a probe table in the handoff entry. Resolves F2's
evidence question.

S1 (symval.nim, lower_expr.nim): the `SeqCap` field, `grow`/`resize`
helpers, `seqCapacityKnown`, `withSeqCap`; ground caps at `lowerSeqLit`,
`lowerSeqNew` (including `newSeqOfCap`'s `c`), `&`, slice, `add`, `del`,
`delete`, `insert`. RED pin: none observable yet through a verdict, so pin
through the store (S2) or a debug accessor; prefer landing S1 with S2.

S2 (runtime.nim, walk_expr.nim): `seqCapTerm` with the lazy `scFree`
materialisation and the per-walk table; `pop`/`setLen` cap rules; the
three-way store rule (inNew / spare / past) replacing the `replaced and not
fitsEveryExit` halt at 2041-2051; `joinSV`/`iteSV` cap join. RED pins:
d3-shape (`s = @[7]`, store at 2) sat with `s.len == 1`, twin unsat,
tUndefined unsat; the forced true-UB shape (`s = s[1..^1]`, store at 3)
`pinDecline(.., ubArrayOutOfBounds)` and tUndefined sat; a parameter seq
(`proc f(s: var seq[int])`: free cap) replaced by a shorter copy and stored
past the new length: tUndefined sat (genuine). Changes back: d3, d7, j9d,
x1, c1 to exact (tUndefined unsat, label sat); x2, d8 to the named decline
(k9c census: the decline names its kind and needle).

S3 (runtime.nim only, the write-back record 8960-8989 and `classifyCapture`):
record growing exits with their `lens`; the c growth rule (exact), the cpp
`not realloc` exact / `realloc` decline split on `buildSemantics.backend`.
RED pins: d6-shape (`s.add 8` from cap 2: realloc) exact on c (`s[0] == 5`
sat, twin unsat), cpp `pinDecline` by needle; m13-shape (delete then add
back to cap: no realloc) exact on BOTH; HRV-79i d1 (`setLen(40)`) likewise.
Changes: hrv79i d1, hrv79j d1/d2/d6 from `ceCaptureByRefUnmodelled` to
exact on c (d2: `s = @[7,8,9,10]` into cap 2 is a copy, `grow(2, 4) = 4`,
realloc; on cpp decline).

S4 (optional, gated on F1): mirror cursor inference and last-use sink for a
local defined in the same closure body; makes x2 and d8 exact. One module
(runtime.nim or dsl_parser.nim depending on where the body's mutation set is
cheapest to read).

S5 (optional, gated on F2 and F3): `ubFreedSeqBuffer` (errorkind.nim +
codec version) if a reached shape reads the address before the call; the
`"__@cap"` heap leaf (heap_model.nim:1307, 1437, 1663 and the sort list at
597) if a pin needs a seq through a ref field.

Modules touched by the mandatory slices: symval, lower_expr, runtime,
walk_expr (4). Optional: dsl_parser, errorkind, heap_model.

## 8. Forks for the operator

F1. Whole-assignment capacity: the agreement rule (exact only when copy and
sink readings coincide, else a named decline; sound, cheap, leaves x2/d8
declined) versus mirroring the compiler's cursor inference and last-use sink
(exact at every pin, but models an optimiser whose rules are not pinned
anywhere and may change across Nim versions). Recommend: ship the agreement
rule in S2, open a remainder row for S4 with the x2/d8 decline pins as its
evidence.

F2. The cpp item-3 rule depends on an unexplained fact: C++17 sequencing and
all 36 proc-local probes say the address is read after the call (cpp exact
like c), while agent 1's module-level probe showed a use-after-free. The
proc-local shapes are the walker's universe (targets are procs), but a
walker that is exact on cpp must either explain the module-level result
(a different codegen path, a GCC sequencing bug, or a probe artefact) or
stay conservative. Recommend: S0 re-probes with the nimcache; if the
divergence is module-level codegen only, cpp item 3 is exact in S3 and S5's
new UbKind is not needed; if it reaches a proc-local shape, the `realloc`
path becomes `ubFreedSeqBuffer` (S5), not `ubArrayOutOfBounds`.

F3. Capacity through heap cells: a `"__@cap"` leaf costs one Z3 array per
seq-typed field in every cell whether or not read, against the brief's
"costs nothing when no query reads it". Recommend: leave cells `scUnknown`
(decline by name at the read point) until a pin needs it; the closure
capture cells that items 1 and 3 use are env entries, not heap cells, so
nothing in this row needs the leaf.

F4. The `spare` arm drops the store. Natively the value sits in memory the
program can observe only through UB-free means after a regrow (zero-filled
by `setLen`, overwritten by `add`), so dropping it is faithful; but a
`setLenUninit`/`newSeqUninit` regrow would expose it (indeterminate read,
`ubIndeterminateRead` already exists). Recommend: drop, and pin a
`setLenUninit` regrow as a named decline if the walker lowers it at all.

## 9. S0 results and operator decisions (2026-12-25)

Probe sources and logs: `scratchpad/w7p/s0/` (`q2.nim` the pinned proc-local
shapes, `p2.nim` agent 1's module-level shape, `q3.nim` named nested procs,
`cxx/t.cpp` the GCC order experiment, `run.sh`, `out_q2.log`, `out_p2.log`,
`out_q3.log`, nimcaches `nc_*` kept). Every pin shape was built on c and cpp,
debug, release and ASan (`-d:useMalloc`), seed `a = 1`, each admitted index,
then a regrow by `setLen(5)` and by `setLenUninit(5)`, printing `len`,
`capacity` and the seq. Native cpp equals native c at every pinned shape in
every configuration (no divergence at all; ASan fires at the same shapes on
both).

| Pin | Native shape (c nimcache) | cap at the store | idx | Native result | Verdict |
|---|---|---|---|---|---|
| x1 (= c1) | `eqcopy(&t, s)`, `delete`, `eqsink(&s, t)` | 4 (len 3) | 0, 2 | stored, visible | in-length, exact |
| | | | 3 | ASan clean; `setLen` regrow reads 0; `setLenUninit` regrow reads the stored 5 | spare: defined |
| x2 | `delete(&s)`, `t` a cursor, `eqcopy(&s, t)` | 4 (len 3) | 3 | same as x1 | spare: defined |
| d7 | `eqcopy(&t, s)`, `setLen(&t,1)`, `eqsink(&s, t)` | 3 (len 1) | 1, 2 | ASan clean; zero after `setLen`, stored value after `setLenUninit` | spare: defined |
| d8 | `setLen(&s,1)`, `t` a cursor, `eqcopy(&s, t)` | 3 (len 1) | 1, 2 | same as d7 | spare: defined |
| d3 | `newSeqPayload(1)` fresh, `eqsink(&s, T1_)` | 1 | 1, 2 | ASan heap-buffer-overflow WRITE (both backends) | TRUE UB |
| j9d | `newSeqPayload(2)` fresh, `eqsink` | 2 | 2, 3 | ASan heap-buffer-overflow WRITE (both backends) | TRUE UB; idx 0, 1 in-length |
| u1 `s = s[1..^1]` | fresh slice, `eqsink` | 3 | 3 | heap-buffer-overflow WRITE | TRUE UB |
| u2 `s = newSeq[int](1)` | fresh, `eqsink` | 1 | 1, 2, 3 | heap-buffer-overflow WRITE | TRUE UB |

Corrections to sections 2, 4 and 6:

- `s = @[7]` and `s = @[7, 8]` in the closure body are NOT copies. The
  constant sequence literal is built as `newSeqPayload(n)` and handed to
  `eqsink` (generated c: `T1_.p = newSeqPayload(1, ...); T1_.p->data[0] = 7;
  eqsink(&s, T1_)`; the same in cpp). The `isDangerousSeq` copy claim does
  not apply at an assignment from a literal in this position. Capacity after
  is exactly `n`, and a store at or past `n` is a heap overflow. fa2f10bf's
  `ubArrayOutOfBounds` halts at d3 and j9d were therefore RIGHT; they stay.
- Only x1, x2, c1, d7, d8 are false halts today (capacity above the length
  through `eqcopy`/`setLen` keeping the payload).
- Ownership of the "copy or sink" decision: x2 and d8 read `t` as a cursor
  (`var t = s` emits no copy) and copy it back with `eqcopy(&s, t)`; x1 and
  d7 copy at the `var` and sink at the assignment. This is the F1 decision
  the walker must mirror (slice S4).

F2 (settled): cpp is exact at every closure shape. Agent 1's module-level
use-after-free is reproduced (p2.nim on cpp, ASan heap-use-after-free WRITE
for A, B, D, E, F, G, H at every index; c is clean). The generated cpp at
the module-level shape is `s.p->data[i] = g();` with `g` a plain function
(the module variable is a global, nothing is captured, the call is direct);
at the closure shape it is `(*env).s0.p->data[ix] = g.ClE_0 ? g.ClP_0(g.ClE_0)
: ((T)(g.ClP_0))();` (a conditional over a closure call; a nested NAMED proc
compiles to the same closure form, q3.nim: c and cpp agree). The difference
is g++'s (16.1, `-std=gnu++17`) evaluation order, shown by assembly
(`cxx/t.cpp`): for `gs.p->data[i] = g_direct()` the load of `gs.p` precedes
the call at -O0 and -O2; with the conditional closure call on the right the
call is evaluated first and `s0.p` is loaded after it. So the use-after-free
needs a bare direct call on the right of the store, which a by-reference
capture of a local never is (a capturing proc is always a closure). The
walker's capture records only arise from closures, so cpp equals c there
and `ubFreedSeqBuffer` is not needed. Scope note for S3: a module-level
global written by a plain called proc is a different mechanism, not a
capture, and is not modelled by this row.

Operator decisions (final):

- F1: use the agreement rule now; S4 (mirror the compiler's cursor and sink
  decisions: a local never mutated after `var t = s` is a cursor; the last
  use of a non-cursor local on the right of `=` is a sink) is a scheduled
  slice of this row, done after S3, making x2 and d8 exact.
- F2: settled above; cpp exact.
- F3: no heap-cell capacity leaf unless a pin in this row needs one. No
  dormant substrate.
- F4 (overrides the recommendation of section 8): the spare-capacity store is
  NOT dropped. It is written into the seq's element array at `idx`, beyond
  `len`, without changing `len`. A `setLen` regrow writes zeros over
  [old, new) (probed: reads 0). `setLenUninit` (present in 2.2.10, `system`,
  `{.magic: "SetLengthSeqUninit".}`) leaves the stored value visible
  (probed: x1 idx 3 and d7/d8 idx 1, 2 read the stored 5 after
  `setLenUninit`). Both are exact by construction in the array model. ASan
  fills the fresh slots past it with its malloc pattern, which is
  indeterminate, not a value to model.

## 10. S2 close-out: lazy parameter capacity (`scFree`) is not built (2026-12-25)

Evidence. Nim refuses to capture a `var` parameter in a closure ("cannot be
captured as it would violate memory safety"), so a capturing closure reaches a
parameter's buffer only through a local copy (`var s = p`). That copy's
capacity is a function of the copy (`=dup`: exactly `len(p)`) or of a sink, and
the agreement rule in `seqCapNamed` already declines the disagreeing readings;
no path reads a free capacity term. The one reachable shape, a by-value
parameter copied into a local and regrown in the closure (`pq` in the capacity
suite), declines for a different cause: the entry length is symbolic, so `2 <=
p.len` does not fold under the path in the write-back record. That is a length
precision gap, not a capacity one, and a free cap would not close it. In-place
shrinks of a captured name need no capacity at all (the store index is below
the entry length, which is at most the capacity). So `scFree` and the
per-walk table would be dormant substrate; they are not built. `pq` is pinned
as a named decline.

S2 root causes fixed in this slice: `parseSetLen`'s synthetic `setLenOld` read
was taken for a `=dup` (copy capacity `len`, sink capacity the buffer's), which
disagree after a shrink and dropped the capacity; and `setLenUninit` forked a
tainted reallocation side even when the capacity folded the growth inside the
buffer, which made the refuting twin `sxUnknown`.
