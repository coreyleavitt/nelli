## Canonical structural encoding for the symex IR.
##
## The output of every `canonicalize` proc here is a deterministic
## string that depends only on the witness-relevant structure of
## its input. Source locations, local-variable name spellings, and
## map-iteration order are all encoded out — the canonical string
## of two structurally-equivalent inputs is byte-identical.
##
## Used by Phase 10's content-addressed DB cache key
## (`symexCacheKey`). See `docs/symex/determinism.md`.
##
## Reserved sigils:
##   `<` `>`  — open/close one constructor's payload
##   `;`      — field separator within a constructor
##   `:`      — kind/payload separator
## No constructor's payload may contain an unescaped sigil; primitives
## are wrapped to enforce that.

import std/[strutils, tables, algorithm, options]
import ./types
import ./replayproc   ## RFC-0005 0.9.1 (WA-8): how this build replays
import ./buildprofile ## RFC-0016 W1-c1a: the build reads live there
import ./sha256       ## review R3 (E10): the one hash the cache keys with
import ./toolchain_id ## RFC-0016 INT-31: the `|tc=` segment

func symexCacheKeyPrefixFor*(walkerVersion: string): string =
  ## RFC-0016 INT-34 (0005 review R4-08). What a content-addressed key written
  ## by walker `walkerVersion` starts with, before the 64-hex-digit SHA-256 of
  ## its canon (`symexCacheKey`): `w<version>:`. It was a fixed `"sx2:"`
  ## (`"sx:"` over a SHA-1 before review R3, E10), redundant with the walker
  ## version the canon already holds: any change to the key's form bumps the
  ## walker. The version in clear is what lets `walkerVersionOfKey` tell one
  ## version's records from another's (R8-04's opt-in prune).
  "w" & walkerVersion & ":"

func walkerVersionOfKey*(key: string): Option[string] =
  ## RFC-0016 INT-38 (0005 review R8-04). The walker version a symex cache
  ## record's DB key was written under, or `none` for a key that is not a
  ## symex record (an ordinary test id). A key of the forms before INT-34
  ## (`sx:` over a 40-digit SHA-1, `sx2:` over a 64-digit SHA-256) names no
  ## version and reads as `some("")`, a version no build has. Only the key's
  ## shape is read: a prefix, a lowercase hex digest of the length that
  ## prefix's form has, then nothing or a `:` suffix.
  func digestThen(key: string; at, n: int): bool =
    if key.len < at + n: return false
    for i in at ..< at + n:
      if key[i] notin {'0' .. '9', 'a' .. 'f'}: return false
    key.len == at + n or key[at + n] == ':'
  if key.startsWith("sx:"):
    return (if digestThen(key, 3, 40): some("") else: none(string))
  if key.startsWith("sx2:"):
    return (if digestThen(key, 4, 64): some("") else: none(string))
  if key.len < 3 or key[0] != 'w': return none(string)
  let colon = key.find(':')
  if colon < 2: return none(string)
  for i in 1 ..< colon:
    if key[i] notin {'0' .. '9'}: return none(string)
  if digestThen(key, colon + 1, 64): some(key[1 ..< colon])
  else: none(string)

const
  cacheKeySat*     = ":sat"
    ## Phase 13 cycle 2; renamed Phase 15 Z3e. Suffix appended to a
    ## content-addressed key for SAT witness entries. Sibling suffixes
    ## (`:sat`/`:unsat`/`:unknown` + per-type `:raised:<typeId>` via
    ## `cacheKeyRaised`) coexist under one `symexCacheKeyPrefix & H` hash so verdicts
    ## have distinct DB slots.
  cacheKeyUnsat*   = ":unsat"
    ## UNSAT verdict sentinel slot. Value is `@[]` (empty seq).
  cacheKeyUnknown* = ":unknown"
    ## UNKNOWN verdict sentinel slot. Value is `@[]` (empty seq).
    ## Phase 15 Z3e: renamed from `cacheKeyUnkSuffix` / `:unk` to standardize
    ## suffixes on full English words (supersedes the Z0 deferral note).
    ## Entries written under the old `:unk` suffix are orphaned — harmless:
    ## a cache miss recomputes, and there are no external consumers.
  verdictCacheMaxEntries* = 1
    ## Mandatory `maxEntries` for `saveSymexVerdictImpl` calls.
    ## The default `maxEntries = 16` allows accumulation; with the
    ## positional sentinel invariant `result[0] == @[]`, a stray
    ## non-sentinel write under the same key would push the sentinel
    ## to position 1 and silently break load detection. Pinning
    ## to 1 makes the structural invariant impossible to violate.

proc cacheKeyRaised*(typeId: string): string =
  ## Phase 15 Z3e. Per-type cache-key suffix for an `sxRaised` finding, e.g.
  ## `cacheKeyRaised("ValueError") == ":raised:ValueError"`. Each raised
  ## exception type gets its own DB slot so multi-raise SUTs (cluster E) can
  ## accumulate one entry per `(exnType, pathCond)` finding.
  ":raised:" & typeId

const renderAsChoicesVersion* = "12"
  ## Phase 12 cycle 3 introduced the constant; cycle 6 bumped it
  ## "1" → "2" to invalidate stale collection witnesses cached
  ## under the old length-prefix `renderAsChoices` encoding for
  ## seq/Table/HashSet. The current "2" encoding emits per-element
  ## `booleanChoice(true, 0.9)` continue-bools terminated by one
  ## `booleanChoice(false, 0.9)`, matching `lists`/`tables`/`sets`
  ## strategies' replay shape. Non-collection witnesses' choice
  ## sequences are unaffected by the bump but invalidate via the
  ## same key — acceptable cost for one-off cache rotation.
  ##
  ## Distinct from `symexWalkerVersion` (walker semantics — how the
  ## walker reasons about the SUT). `renderAsChoicesVersion` covers
  ## *how a sat witness is serialised into the choice-IR*, not what
  ## the walker computes.
  ##
  ## - "1" — Phase 7 / 11 baseline: length-prefix encoding for
  ##   seq/Table/HashSet (broken round-trip through `lists`/`tables`/
  ##   `sets` strategies).
  ## - "2" — Phase 12 cycle 6: continue-boolean encoding matching
  ##   the strategy draw protocol; sorted iteration for Table/HashSet
  ##   to ensure deterministic encoding of the same logical witness.
  ## - "3" — Phase 15 Cluster R close-out (cycle R12): the heap-snapshot
  ##   witness FORMAT extension. An `sxSat`/`sxRaised` result for a SUT with
  ##   ref/ptr-typed params now carries a `heapSnapshot` (one
  ##   `HeapSnapshotEntry` per ref/ptr param: abstract address `value`,
  ##   modelled `pointsTo` pointee value, and alias-group `aliasRef` — the
  ##   lexicographically-first param of an address group is the primary that
  ##   holds `pointsTo`; nil refs render `value == "nil"`). A non-heap SUT's
  ##   witness is UNCHANGED (the `heapSnapshot` key is absent), but the bump
  ##   rotates the key so any "2"-era ref/ptr witness re-serialises under the
  ##   new format. See docs/symex/witness-format-v3.md.
  ## - "4" — Phase 15 CR-2 consolidated model-change cache rotation (cycle
  ##   CR-2). CR-1 (closure heap write-back), CR-3 (float→int domain bounds),
  ##   CR-4 (int32→svBV32 internal witness shape), CR-5 (closure liveRefs
  ##   seeding), and CR-6 (mixed-float compare) changed symex model semantics
  ##   and witness shapes. Note: CR-4 changes svBV32 INTERNALLY; the
  ##   `renderAsChoices` path (which operates on the extracted Nim int32 value
  ##   via `SomeSignedInt → integerChoice`) is UNCHANGED. Nevertheless, because
  ##   CR-3/CR-6 alter which float witnesses are accepted and CR-1/CR-5 alter
  ##   heap/closure witnesses, the rendering version bumps here in lockstep with
  ##   the walker bump (10→11) so the cache rotation covers all affected
  ##   serialised witness shapes in a single cycle.
  ## - "5" — RFC-chapulin-hardening M1: `seq[byte]`/fixed-width-int witness
  ##   readers. A `seq[T]` where `T` is `byte`/`uint8..uint64`/`int8..int32`
  ##   now renders as a real Nim `seq[T]` witness (previously these element
  ##   types demoted the WHOLE param to `sxUnknown` via CR-2c's
  ##   `isRenderableSeqElemTy` gate, so no witness of this shape was ever
  ##   serialised before). New shape → bump in lockstep with the walker bump
  ##   (46→47) per the CR-2/CR-2c precedent (a new witness shape is always a
  ##   cache-safe rotation).
  ## - "6" — Cluster H Step C (ADR-0022): a bare named-ref-object PARAMETER
  ##   now classifies `itRef` (heap identity) instead of value-modelling as
  ##   `itTuple` — such a param is now `svRef` at witness-extraction time,
  ##   making it eligible for `buildHeapSnapshot`/alias-group witness
  ##   rendering (`runtime.nim:3788`, gated purely on the runtime `svRef`
  ##   kind — no new code there, but a genuinely NEW witness SHAPE reaches it:
  ##   a `heapSnapshot` entry for a param class that never produced one
  ##   before). Bump in lockstep with the walker bump (55→56).
  ## - "7" — Cluster H H_witness (ADR-0022, ADR-0010 invariant #4): the
  ##   RECURSIVE heap-snapshot witness. `buildHeapSnapshot`/`pointeeRendering`
  ##   now descend recursively into ref-typed OBJECT FIELDS and CONTAINER
  ##   (seq/array/tuple) elements — bounded by the effective heap-depth
  ##   budget, cycle-safe via a `visited` address set — replacing the flat
  ##   `"<object>"` placeholder a composite (`ref object`) pointee used to
  ##   render. `pointsTo`/`aliasRef` now populate for the WHOLE reachable
  ##   graph (one `HeapSnapshotEntry` per reachable cell, named by access
  ##   path — `p.next`, `s[0]` — not just top-level params). This is a
  ##   WITNESS-SHAPE-ONLY change (post-solve rendering of an already-decided
  ##   model): no verdict changes, so `symexWalkerVersion` does NOT bump this
  ##   cycle — contrast "6", which bumped in lockstep because a NEW SVal
  ##   kind reached the snapshot for the first time; here the same
  ##   `svRef`/`svPtr` params/cells were already eligible, only the rendered
  ##   STRING shape of a composite pointee's `pointsTo` changes.
  ## - "8" — Round-6 B4: `readSeqUInt8`'s string-backed-param fix
  ##   (`runtime.nim`). A `seq[byte]` param B1 marked `isStringBacked` models
  ##   as `svString`, so its solved value previously landed in
  ##   `RawWitness.strVals` while the generated reader glue (picked off the
  ##   DECLARED `seq[byte]` type) called `readSeqUInt8`, which only ever
  ##   read `seqLens`/`uintVals` — a representation mismatch that silently
  ##   degraded every such param's witness to an empty seq regardless of the
  ##   solved model. `readSeqUInt8` now reads `strVals` first (byte-per-char)
  ##   when present. This is a genuinely NEW/CHANGED witness CONTENT for the
  ##   affected param class (previously-empty seq -> real bytes) reaching
  ##   `renderAsChoices` via the same generated-reader path "5"'s M1 bullet
  ##   established — bump in lockstep with the walker bump (81->82) per that
  ##   precedent: no new `iek*`/`sv*` kind is introduced, but a pre-existing
  ##   reader's CONTENT for an already-reachable shape changes, the same
  ##   class of cache-unsafety "5" itself was written to close.
  ## - "9" — Round-6 B4-rider (embedded-NUL witness fix, `runtime.nim`).
  ##   `extractLeaf`'s `svString` arm switched from nim-z3's `evalStr`
  ##   (`Z3_get_lstring`-backed) to a new `evalStrBytes` helper built on
  ##   `getStringLength`/`getStringContents` (`Z3_get_string_length`/
  ##   `Z3_get_string_contents`, a separate already-bound Z3 API returning
  ##   raw codepoints). Isolated repro proved `Z3_get_lstring` itself
  ##   mis-renders any string containing a byte it treats as needing
  ##   SMT-LIB escaping (embedded NUL confirmed; also backslash, quote,
  ##   and bytes < 0x20 / >= 0x7f) — it returns the LITERAL TEXT of the
  ##   escape spelling (`\u{0}`, 5 chars) in place of the 1 real byte,
  ##   with the reported length growing to match. This is a genuinely NEW
  ##   witness CONTENT for every affected string (previously-corrupted
  ##   escape text -> real bytes) reaching `renderAsChoices` through the
  ##   same string-witness path "8"'s bullet already established as
  ##   cache-relevant — bump per that precedent. Verdicts (sxSat/sxUnsat/
  ##   sxUnknown/sxRaised) are UNCHANGED for every affected SUT — only
  ##   already-SAT witness CONTENT differs — so `symexWalkerVersion` does
  ##   NOT bump this rider.
  ## - "10" — Round-6 A6-rider (implicit-result-fallthrough call-boundary
  ##   soundness fix, `runtime.nim`'s `isCall` arm). Unlike the "8"/"9"
  ##   riders above, THIS bump is NOT extraction-only: `symexWalkerVersion`
  ##   bumps in lockstep (85→86, see below) because the fix corrects a
  ##   verdict-affecting soundness gap, not just witness rendering — the
  ##   root cause left `retSym` unconstrained at certain call sites, so a
  ##   previously-reported `sxSat` could be a FALSE POSITIVE (see the "86"
  ##   walker-version note). Bumped here anyway, per the established
  ##   lockstep-bump precedent ("4"/"6"/"8": a walker bump that changes
  ##   witness-relevant content always rotates the render version too), so a
  ##   stale cache entry keyed under "9" is never replayed as if it still
  ##   reflects the corrected extraction path.
  ## - "11" — Round-6 B7-rider (LEG 2, char-widening witness-corruption
  ##   companion bug). Same lockstep-bump precedent as "10" above:
  ##   `normalizeIntTyName` (`dsl_parser.nim`) now maps `char` to `"uint8"`
  ##   (see that proc's own doc comment for the full root-cause writeup) —
  ##   a `uint16(<charExpr>)`/similar widening conversion off a STRING
  ##   receiver's char read now genuinely zero-extends via `iekConvIntWidth`
  ##   instead of silently dropping the conversion, so an already-`sxSat`
  ##   witness for a SUT combining two such widened values (chapulin's own
  ##   opcode-dispatch shape, `uint16(s[0]) shl 8 or uint16(s[1])`) reports
  ##   the value the property ACTUALLY depends on instead of Z3's free
  ##   (don't-care) choice for the now-correctly-constrained high byte.
  ##   Bumped in lockstep with `symexWalkerVersion` (86→87, see below) — the
  ##   fix is not extraction-only, it corrects an under-constrained property
  ##   at PARSE time, a genuine verdict-class gap, not merely a rendering
  ##   change.
  ## - "12" — RFC-0005 S8am, S8z's remainder. Two witness-rendering-only
  ##   fixes (see `symexWalkerVersion`'s own S8am bullet for this same
  ##   slice's verdict-affecting siblings, which are NOT here because an
  ##   already-SAT verdict never changes for either fix below — only the
  ##   rendered witness's declared Nim TYPE does). A `char` parameter (or
  ##   `char` Table value / HashSet element, now that those are reachable
  ##   at all per the S8am bullet's item 5) renders a Nim `char` literal
  ##   (`primTyAndReader` picks `("char", "readChar")`) instead of
  ##   `uint8` — `char`/`byte`/`uint8` share one structural `IRType`
  ##   (`itInt`, width 8, unsigned), so the ONLY thing that told them apart
  ##   was always going to be a NEW provenance field (`IRType.isChar`,
  ##   excluded from `IRType.==` and `isChar`-silent when false, so a
  ##   stale cache entry for a `byte`/`uint8` witness is unaffected — only
  ##   a `char` one differs, from `uint8` to `char`-typed). A non-zero-based
  ##   array (`array[1..3, int]`) renders its DECLARED index range
  ##   (`array[1..3, int]`, via `IRType.lo`), not `array[0..2, int]` — the
  ##   element VALUES were already positionally correct (S8z); only the
  ##   witness's own declared array type's index origin was wrong.
  ## - RFC-0005 batch 10 (245->252): S8cf, S8cb, S8cd, S8cl and S8cr stacked on
  ##   batch 9 (their bullets above give provisional numbers: S8cf 242, S8cb 243,
  ##   S8cd 249, S8cl 248; S8cr bumps nothing). The stack takes S8cb's `ensureMove`
  ##   model over S8cl's decline, and the empty-magic helpers are one (`stubBody`).
  ##   A statement `procCall f(x)` declines without reading its untyped actual.
  ## - RFC-0005 batch 11 (252->264): S8cs (260), S8ct (261), S8cu (260),
  ##   S8bv (253), S8bz (249), S8cp items 1 and 2 (253) and S8cq with S8cn (263)
  ##   on batch 10. S8cp's item 1 code is dropped for S8ct's replay child (nothing
  ##   is abandoned). A `var` formal over a global keeps S8cs's route check
  ##   under S8bz's copy-in (`glVarGlobal`). 262 while S8cq was out; 264 with it.
  ## - RFC-0005 W3 (264->267, 0.9.1 wiring): `items` / `pairs` over a seq bound
  ##   the loop by the length at entry and raise `AssertionDefect` where the
  ##   body changed it (`seqIterLenChanged`, `mitems`'s model); an inert opaque
  ##   callee compiled with `nanChecks` / `infChecks` on forks
  ##   `FloatInvalidOpDefect` / `FloatOverflowDefect` (`routineChecks` in
  ##   `opaqueDefectTypes`); a statement-position opaque or foreign call, and
  ##   the `{.symexTransparent.}` fallback, read their arguments through
  ##   `parseOrderedArgs` (`nimArgTemps`), and a deleted inert
  ##   `{.symexTransparent.}` call binds each computed argument to a sink `let`.
  ## - RFC-0005 code review round 2 (SD1, SD2; 269->270): `walk` sets aside the
  ##   lowering taint queued when its statement begins (the enclosing
  ##   statement's), stamps it on the statement's starting paths and puts it
  ##   back on return; its own stray taint reaches every exit channel
  ##   (`returnedPaths`, `breakPaths`, `continuePaths`, the frame's raise and
  ##   `finally` channels) as well as its result.
  ## - RFC-0005 code review round 3 (T1, E4; 270->271): every exit-channel
  ##   entry carries the serial it was parked at (`park`, `exits.nim`). A
  ##   statement stamps its stray taint on the entries parked after it
  ##   began, wherever a claim moved them (length marks missed one an inner try had shifted
  ##   below the mark), and a `try` claims only what was parked while it ran:
  ##   an inner `try` in an `except` arm no longer re-walks an earlier catch's
  ##   continuation through the rest of the arm (a false `sxSat`).
  ## - RFC-0005 code review round 4 (271->272): the exit channels are their
  ##   own module (`exits.nim`), whose only way on is `park`; the serial
  ##   lives on the channel entry, not on the shared `Path`, and a `try`'s
  ##   claim filters a channel in place. The walk's initial path is built in
  ##   one place (`initialWalkPath`). No verdict moves; the bump keeps cache
  ##   entries of the two claim identities apart.
  ## - RFC-0016 W1-d1b (279->280): an unsigned `div`/`mod` by zero is
  ##   undefined (the C division traps; Nim has no check for it) and halts
  ##   through `haltUndefined` as `ubUnsignedDivZero`, not a
  ##   `DivByZeroDefect` raise; the opaque-call defect scan no longer lists
  ##   `DivByZeroDefect` for the unsigned division magics.
  ## - RFC-0016 W1-d3 (280->281): the `{.noinit.}` read of an unwritten slot
  ##   puts `ubIndeterminateRead` on the reading path (`Path.undefined`), and
  ##   the verdict carries it (`Soundness.witnessUndefined`, soundness codec
  ##   version 4): a replay-confirmed witness is not `trusted()` and is not
  ##   run in the host.
  ## - RFC-0016 W1-d2 (281->282): signed `+`, `-` and `*` with the build's
  ##   overflow checks off are undefined on overflow in C, not a wrap: the
  ##   overflow side is an `ubSignedOverflow` trap (pruned if unreachable,
  ##   else the path halts), `{.push overflowChecks: off.}` routines always
  ##   decline, `arithChecks` derives from the build, and a setting that
  ##   disagrees with the build taints `feCheckOption`.
  ## - RFC-0016 W1-d2c (282->283): checked-ness is per routine. In a build
  ##   whose overflow checks are off, a routine under `{.push overflowChecks:
  ##   on.}` is modelled as a checked build models it (signed overflow and
  ##   division by zero raise, settings aside) where W1-d2 answered the
  ##   `ubSignedOverflow` halt; each routine body carries its `ArithScope`.
  ## - RFC-0016 W1-m (283->284): a re-executed replay no longer refuses a SUT
  ##   naming its own routine `{.global.}`.
  ## - RFC-0016 WA-A (284->285): in a checks-off build a `for` over a closure
  ##   iterator is inlined (it was dropped, an empty block); an ordinal
  ##   `inc`/`dec`/`succ`/`pred`/`+=` past its bounds declines where unchecked
  ##   (it raised `OverflowDefect`); a magic-backed callee (`abs`) takes its
  ##   caller's arithmetic scope, and a closure iterator of another scope
  ##   declines.
  ## - RFC-0016 WA-B (285->286): with the overflow checks off a signed `div` or
  ##   `mod` by zero halts as `ubSignedDivZero` (it was a definite trap);
  ##   signed 8 and 16 bit `+`, `-`, `*` and negation wrap (`(NI8)(a op b)`)
  ##   instead of halting `ubSignedOverflow`; a crash claim's `witnessUnsafe`
  ##   survives the replay settle (and so the cache).
  ## - RFC-0016 K4a-dispatch (294->295; taken from base 291, renumbered at
  ##   landing): the magic call sites read `magicAxis`. A stub-bodied
  ##   `{.magic.}` with no row declines `feUnadmitted` (was `feUnsupportedOp`)
  ##   and its message carries the row's note; the `var`-parameter table is
  ##   the magic axis. Every magic in `lib/` keeps its verdict and kind.
  ## - RFC-0016 K4b (stays 295; the control loop renumbers at landing): a
  ##   `{.magic.}` routine with a real body is walked through it only where
  ##   its row is admitted at `msBodyWalk` (the `mmBody` rows); any other
  ##   row declines with its kind (was: the body inlined as the semantics),
  ##   a magic with no row `feUnadmitted`.
  ## - RFC-0016 K4c (296->297): the
  ##   stdlib-body axis. A stdlib routine walked by body under a module push
  ##   that turns checks off (`math.nim`) reads its `stdlibAxis` row: an
  ##   option the body cannot trip is no deviation, and `overflowChecks` that
  ##   it trips is modelled (`asUnchecked`: signed overflow and a zero
  ##   divisor are `ArithTrap`s, as in a checks-off build) instead of
  ##   declining `feCheckOption` (`math.floorDiv`, `isPowerOfTwo`, `floorMod`,
  ##   `euclDiv`). A routine with no row declines as before.
  ##   Extended in the same slice: absent is a decline for every stdlib body
  ##   (a routine of `lib/` outside `stdlibAxis` and the corpus ledger
  ##   declines `feUnadmitted`); `math.nextPowerOfTwo`, `euclMod`, `sgn` are
  ##   walked with their delta, `ceilDiv` and `divmod` decline by their rows;
  ##   a float-first `std/math` call reads its row (`math.round` is C `round`,
  ##   ties away from zero, no longer banker's; `round(x, places)` and float
  ##   `mod` decline, the latter was an internal walker fault);
  ##   `unicode.toLower` and `typedthreads.createThread` calls decline by their
  ##   `never` rows.
  ## - RFC-0016 K10d (301->302): `SymexSettings.arithChecks` is removed. The
  ##   build alone decides which arithmetic checks the walker forks
  ##   (the build's checks), so the `arithChecks=` key leaves the canonical
  ##   settings string and no run taints `feCheckOption` for a setting that
  ##   disagrees with the build. Walker semantics are unchanged for a default
  ##   settings value; the number moves because the key's shape did.
  ## - RFC-0016 ADM-IR (302->303): a float-first `std/math` call whose row is
  ##   declined or absent is declined by the parser, at the call, with a
  ##   marker carrying the row's kind and reason (`feUnsupportedOpAborted` for
  ##   a libm routine), where the walker used to abort the whole walk at the
  ##   lowering. The canonical IR of such a program carries the marker and not
  ##   an `iekMathCall`; rows were added for the modelled names that had none.
  ## - RFC-0016 PRC-02m (extends 310): the global route scan of an entry that
  ##   dispatches a method. Under the toolchain's dispatch table
  ##   (`hasMethodTable`) the scan reads the methods registered at the entry
  ##   as the dispatcher's targets instead of opening every global
  ##   (`feGlobalRouteUnproved`). That set is a HYPOTHESIS at macro time (the
  ##   table exists only in the running binary): the entry's route list is
  ##   wrapped in `methodRouteGuard`, which at run time asks the table whether
  ##   a body outside the scanned set can run, and if so adds a `!` route, so
  ##   every variable read declines (the precise decline, a verdict demoted
  ##   to `sxUnknown`). Stock and lib builds keep the open scan. This is the
  ##   replay's check (`methodDispatchRefusal`) lifted to the verdict.
  ##   Without the table nothing can confirm the override set, so the parser
  ##   declines at every method dispatch it builds (`methodDispatchStmt`,
  ##   `feGlobalRouteUnproved`, "whose overrides cannot be listed"), with or
  ##   without a global read: a verdict over the visible overrides alone is
  ##   never trusted.
  ##   Subtype hooks (also 310): under the toolchain's subtype-hook table
  ##   (`hasSubtypeTable`, patch 0009) a `ref` of an object hierarchy no
  ##   longer opens every global (`routeType`): the hooks of the subtypes the
  ##   scan reads are the hypothesis, and `subtypeRouteGuard` asks the table at
  ##   run time whether a subtype of the hierarchy in the binary has a user
  ##   lifetime hook outside them (or holds a closure); if so it adds the `!`
  ##   route. A generic-instance base, and a build without the table, keep the
  ##   open route ("may hold a subtype").
  ## - RFC-0016 PRC-07 float half (310->311): a routine whose position has
  ##   `nanChecks` or `infChecks` on at every reading (`RoutineChecks.nanOn`/
  ##   `infOn`) no longer declines `feCheckOption`. Each float `+ - * /` it
  ##   compiles is stamped with those checks (`IRExpr.bFloatChecks`, in the
  ##   canonical form as `@fc`; a compound assignment takes the build's, as
  ##   system's generic `+=` does) and forks, after the operation, a
  ##   `FloatInvalidOpDefect` on a NaN result, then a `FloatOverflowDefect` on
  ##   `+inf` (`FloatUnderflowDefect` on `-inf`, as `raiseFloatOverflow`
  ##   does): the generated C's order, ordinary catchable raises
  ##   (`depositFloatChecks`, drained in order through `arithTrapConds`).
  ##   Unary minus and conversions stay unchecked, as in the C.
  ##   Same version, the PRC-07/08 remainder: a float `x /= y` is lowered as
  ##   `x = x / y` (it declined `feUnsupportedStmtKind`), with the build's
  ##   float checks as the other compound assignments. `math.ceilDiv` is
  ##   lowered by name (`parseCeilDiv`, row at `ssNameCall`; it declined
  ##   `feCheckOption`): exact inside its precondition, a path outside it
  ##   declines `feCheckOption`: its asserts follow `assertions` at the site
  ##   that first instantiates the generic (probed natively), which the
  ##   walker cannot see.
  ## - RFC-0016 W3-z R1 (311->312; lane `rfc-0016-w3z-runtime`): under
  ##   `tUndefined` a `{.noinit.}` read of an unwritten slot is the target's
  ##   hit. The read rides the path as `ub` on a `feGlobalHavoc` degrade and
  ##   never halts, so the only hit test (`haltUndefined`) missed it and
  ##   `tUndefined` answered a trusted `sxUnsat` over a reachable indeterminate
  ##   read. Every fork that newly puts a requested kind on a path now solves
  ##   the hit there (`noteUbAtFork`). `tUndefined`'s default no longer lists
  ##   `ubTailUnverified` (never a walk's hit), and naming it is refused.
  ## - RFC-0016 W3-z R2 (312->313; lane `rfc-0016-w3z-runtime2`): a label
  ##   candidate the replay may confirm is held to the whole-run gate. Its tail
  ##   was never walked, so a replay-confirmed `sxSat` with an undefined op
  ##   after the label was trusted. `runSymexImpl` now walks each `sxSat`
  ##   candidate's tail under its model pins (`verifyTailDefined`, `overApprox`:
  ##   an open branch forks both arms, a fresh-symbol record is not a reason)
  ##   and the kinds join the candidate's `witnessUndefined`, which
  ##   `settleCandidate` carries.
  ## - RFC-0016 W3-z P1 (313->314; lane `rfc-0016-w3z-parser`): the
  ##   opaque-call scan reads the callee's own `overflowChecks`
  ##   (`RoutineChecks.overflowOn`) and a pushed-off check (`ownerChecked`), not
  ##   the deviation set, and a `-fwrapv` build defines the signed wrap. A
  ##   checks-on callee no longer reads as unchecked; a checks-off one now
  ##   carries `ubSignedOverflow` into `witnessUndefined`.
  ## - RFC-0016 W3-z R3 (314->315; lane `rfc-0016-w3z-runtime3`): the main
  ##   walk reads `IRStmt.opaqueUndefined`. Under `tUndefined` a requested kind
  ##   is the target's hit at the opaque call; otherwise it is listed on
  ##   `SymexResult.undefined`; the path goes on carrying the kinds, so a sat
  ##   through it is never trusted.
  ## - RFC-0016 W3-z R5 (315->316; lane `rfc-0016-w3z-runtime5`): a diagnostic
  ##   raise's `witnessUndefined` and `witnessUnsafe` ride the `:notes` record
  ##   (`wu` / `wx`), so a cache hit serves them. Records written under 315 lack
  ##   them and are not read. R5b (same version) removed the dormant
  ##   per-diagnostic undefined bit and its `wu` key again; `wx` stays.
  ## - RFC-0016 W3-z R4 (316->317; lane `rfc-0016-w3z-runtime4`): the concolic
  ##   float-to-int conversion decides its out-of-domain side through
  ##   `decideUndefined`, so a replay records the defined fact and the flip
  ##   solve keeps the conversion in range; `ConcolicFlipResult.soundness`
  ##   carries the run taint and `witnessUndefined`, and `fromFlip` claims it.
  ## - RFC-0016 W3-z R6 (317->318; lane `rfc-0016-w3z-runtime6`): the winner's
  ##   tail walk over-approximates as a replay candidate's does (R2). A branch
  ##   the pins and the `pc` leave open after the label (a global havoc, say)
  ##   was read as undecided and failed the whole-run gate closed
  ##   (`ubTailUnverified`), so a winner whose tail is defined on every arm was
  ##   untrusted. Both arms are now walked, and an undefined op on one of them
  ##   carries its own kind.
  ## - RFC-0016 W3-z P8/P9 (318->319; lane `rfc-0016-w3z-magic2`):
  ##   `isMainModule` folds true only in the `projectFull` file and declines
  ##   elsewhere (it was read from its declared `false`, a false unsat);
  ##   `offsetof(T, f)` in an expression or assignment folds to its literal (it
  ##   declined `feUnsupportedStmtKind`).
  ## - RFC-0016 W3-z P10 (319->320; lane `rfc-0016-w3z-parser10`):
  ##   `isInf`/`isFinite`/`isNormal` are no longer lowered by name (std/math
  ##   here has none; a SUT routine of the name is walked as its own body), so a
  ##   stdlib float call of those names declines.
  ## - RFC-0016 W3-z P2 (320->321; lane `rfc-0016-w3z-parser2`): a closure
  ##   iterator is inlined under the check scope of its own definition (float
  ##   checks at parse time, range, bound, field and object checks as a scoped
  ##   block), its for-body under the caller's. Before, the body ran under the
  ##   caller's scope.
  ## - RFC-0016 W3-z P3 (321->322; lane `rfc-0016-w3z-parser3`): the
  ##   stdlib-body axis reaches the iterator inliner (an iterator of `lib/` is
  ##   keyed `<module>.<name>/iterator`) and a stdlib proc taken as a value
  ##   (`parseProcAsValue`); absent declines `feUnadmitted`. Before, both walked
  ##   an unadmitted stdlib body.
  ## - RFC-0016 W3-z P4 (322->323; lane `rfc-0016-w3z-parser4`): a field has a
  ##   place on the pragma axis: `bitsize` and `align` on a field decline, the
  ##   other field pragmas are pinned exact or never.
  ## - RFC-0016 W3-z P5 (323->324; lane `rfc-0016-w3z-parser5b`): the flat
  ##   form of an `and`/`or` operand applies only to a positive whitelist
  ##   (`readsOnlyDefinedValues`); any other right operand is lowered under the
  ##   left operand's guard, so a dead `{.noinit.}`, global or index read is
  ##   neither UB nor a raise.
  ## - RFC-0016 W3-z K2F-2 (324->325; lane `rfc-0016-w3z-k2f2`): the type
  ##   pragma walk (`typePragmaHit`) reaches a `var T` formal's target, an
  ##   alias, an object field list under a `when`, and any type kind it has no
  ##   arm for (their children), so a `var` parameter or `var seq` of a
  ##   `{.union.}` / `{.packed.}` type declines `feUnsupportedOp` where it was
  ##   admitted; a pragma entry of a shape `pragmaName` cannot name declines on
  ##   a type as on every other place; `layoutPragmaOf` reads every entry (a
  ##   `packed` type with an `align` field is not the packed layout).
  ## - RFC-0016 W3-z K2F-1 (325->326; lane `rfc-0016-w3z-k2f1`): the "may"
  ##   analyses answer "may" for what they did not read (RFC section 8.1).
  ##   `mayWriteRoot` reads a writing magic (`inc`, `+=`, `swap`, `setLen`: the
  ##   whole `FakeVarParams` set, which `mayWriteMagics` now holds), so a `lent`
  ##   `for` whose body writes the container that way declines where it gave
  ##   sxSat on the dead label; `mayResizeSeq`/`mayRearm` take a call through a
  ##   proc field as a call through a proc value; `scanShapeReceiverMutated`
  ##   reads any write rooted at the param; each scan lists its inert leaves,
  ##   recurses through the structural kinds and answers "may" for any other
  ##   kind.
  ## - RFC-0016 W3-z K2F-4 (326->327; lane `rfc-0016-w3z-k2f4`): sentinel
  ##   polarity. An inline iterator's formal given an array or set constructor
  ##   of direct operands (`[v, 0]`) is that expression, re-read at each use as
  ##   `transf.putArgInto` maps it, not a copy taken where the loop starts; a
  ##   "rooted at x?" question over `lvalueRoot` reads an unread shape that
  ##   names `x` as yes (`mayBeRootedAt`: `addrTakenIn`, `formalAddressTaken`,
  ##   `scanShapeReceiverMutated`); `byValueWritten` compares another `var`
  ##   actual with a path actual by root.
  ## - RFC-0016 W3-z K2F-5 (327->328; lane `rfc-0016-w3z-k2f5`): a call
  ##   returning `var T` or `lent T` passed to a by-value formal is the location
  ##   the call returns, not a fresh value: Nim passes a formal over three words
  ##   by address, so the callee reads a write it makes to that location (a
  ##   global, a table entry) through the formal. `byValueWritten` now asks
  ##   about it; a stdlib accessor over a local (`t[k]` on a local `Table`) is
  ##   still a local's own memory.
  ## - RFC-0016 W3-z K2F-3 (328->329; lane `rfc-0016-w3z-k2f3`): the footprint
  ##   and effect scanners over-approximate what they did not read (RFC section
  ##   8.1). An opaque call's write summary takes a call through a proc value (a
  ##   variable, a field, a parameter, a value a stdlib routine is given) as a
  ##   write of any variable; its Defect scan raises `ObjectConversionDefect`
  ##   for an object down-conversion; a `for (k, v)` tuple's names are each
  ##   claimed (the loop's `v` shared an outer `v`'s slot); an
  ##   `import m {.all.}` under a push leaks into `m`. Each scan lists its leaves,
  ##   recurses through the structural kinds and answers conservatively for any
  ##   other kind.
  ## - RFC-0016 W3-z P7 (329->330; lane `rfc-0016-w3z-parser7`): touchesFloat
  ##   reads inline iterator bodies.
  ## - RFC-0016 W3-z P11 (330->331; lane `rfc-0016-w3z-parser11`): an inline
  ##   iterator called from another inline iterator's body is expanded (a
  ##   `yield` under the body's nested `for` binds to the innermost iterator
  ##   being expanded); it declined.
  ## - RFC-0016 W3-z P13 (331->332; lane `rfc-0016-w3z-parser13`): a `break` /
  ##   `continue` in the body of a `for` over an inline iterator leaves the
  ##   whole expansion / resumes after the current `yield`; both declined.
  ## - RFC-0016 W3-z P6 (332->333; lane `rfc-0016-w3z-parser6`): a declined
  ##   nil placeholder in a composite slot degrades, not a walker fault.
  ## - RFC-0016 W3-z P6b (333->334; lane `rfc-0016-w3z-parser6b`): a `nil` arm
  ##   of a case-expression yields a value, so its temp is bound.
  ## - RFC-0016 W3-z P14 (334->335; lane `rfc-0016-w3z-parser14`): a
  ##   conversion of a `nil` literal builds the target's nil (`ref` and `ptr` to
  ##   object), and a block expression (`nnkBlockExpr`) lowers as a scoped
  ##   statement-list expression; a `break` out of one declines.
  ## - RFC-0016 W3-z P16 (335->336; lane `rfc-0016-w3z-parser16`):
  ##   `cast[ptr T](0)` / `cast[ptr T](nil)` is the target's nil, not an unsafe
  ##   pointer materialisation.
  ## - RFC-0016 W3-z P3b (336->337; lane `rfc-0016-w3z-parser3b`): the system
  ##   `countup`/`countdown` iterators have a declined row
  ##   (`feUnsupportedExprKind`, their body casts `T(res)`), so the decline
  ##   names its real cause instead of `feUnadmitted`. The inventory found no
  ##   iterator of the corpus's SUTs that P3 turned from exact to unknown: the
  ##   rest are walked by their own arms.
  ## - RFC-0016 W3-z P15 (337->338; lane `rfc-0016-w3z-parser15`): `for i in
  ##   countup(a, b[, step])` and `countdown` over an `int`-like counter (the
  ##   stdlib's `IntLikeForCount`, and `int64`) are modelled by the `for` arm
  ##   beside `..`: `a`, `b` and `step` are read once, a step below 1 raises
  ##   `RangeDefect`, the counter steps as an `int` (overflow checked), as the
  ##   inlined body does. Before, the generic body (`cast[T](res)`) declined
  ##   `feUnsupportedExprKind`.
  ## - RFC-0016 W3-z P17 (338->339; lane `rfc-0016-w3z-parser17`): SOUNDNESS.
  ##   The `..` / `..<` arm re-read a non-symbol bound (`0 ..< s.len`, `0 .. m +
  ##   0`) on every iteration where Nim evaluates it once (a symbol bound is
  ##   still read each iteration), so a body that moved the bound gave a trusted
  ##   false sxUnsat. Also: an `uint`, `uint32` or `uint64` counter of
  ##   `..`/`..<` (and of `countup`/`countdown` with a literal step) is held in
  ##   its own type, so `i - 1` wraps in the body and the counter wraps as `inc`
  ##   does; an `int32` counter's `inc` overflows at int32; `uint`/`uint64`
  ##   `countdown` stops at `b` before stepping; an `uint8`/`uint16` loop
  ##   variable is its own type in the body.
  ## - RFC-0016 W3-z P18 (339->340; lane `rfc-0016-w3z-parser18`): SOUNDNESS.
  ##   An `int8` or `int16` loop variable of `..`, `..<`, `countup` or
  ##   `countdown` was bound as a 64-bit signed int in the body, so `i + 125'i8`
  ##   never raised `OverflowDefect`: a trusted false sxUnsat for a label
  ##   reached by (or a raise at) the native overflow. It is now its own type,
  ##   as the unsigned narrow counters are.
  ## - RFC-0016 W3-z int2 fixups (340->341): an `{.exportc.}` field is inert
  ##   on the pragma axis (P4 declined it, and with it every local holding an
  ##   exception, `system.Exception.msg` carrying the pragma: W1-a's exact
  ##   `raise-let-value` cell came back sxUnknown). The whole-run gate's
  ##   tail walk reads a module-level variable as the explore walk does (its
  ##   entry value, `isConcolicFollowWalk`): it took the concolic safety net
  ##   and bound a 64-bit integer whatever the type, so a case-object global's
  ##   field read halted it and a replay-confirmed sxSat failed closed
  ##   (`ubTailUnverified`; PRC-01's `reexec/caseObjectGlobal*` cells).
  ## - RFC-0016 W3-z int2 fixups (341->342): the witness pins a string-backed
  ##   `seq[byte]` parameter (`modelPins`). It was left free (its one Z3
  ##   String fits no seq cell), so every tail-walk branch on its bytes was
  ##   open: each was asked at the scratch-check cap, and since R6 forked both
  ##   ways, so a pair-loop over the receiver multiplied capped checks past
  ##   any test bound (B7R-6, B7r2-1a), and an arm the witness does not take
  ##   was walked as if it might be.
  ## - RFC-0016 W3-z R9 (342->343): the whole-run gate's tail walk has its own
  ##   budget (`tailWalkCappedChecks`, five capped scratch checks' worth of
  ##   units by default); past it the walk stops and the tail fails closed
  ##   (`ubTailUnverified`), where only `walkRLimit` stopped it. A scratch
  ##   check that spends its whole bound undecided is not asked again for the
  ##   same branch, and every scratch check runs under at most what the walk
  ##   (and the tail) has left. A tail that spent past the budget was trusted
  ##   before and is not now; a cached verdict from before is stale.
  ## - RFC-0016 W3-z R7 (343->344; 341->342 on its branch): PRECISION. An
  ##   opaque body that calls through a module-level proc-valued variable keeps the variable
  ##   (`IRStmt.opaqueUndefinedVia`; its `ubTailUnverified` apart from the
  ##   body's fixed kinds, `opaqueUndefinedFixed`, both in the canonical
  ##   form), the walk carries the kinds only it put on a path
  ##   (`Path.undefinedViaOnly`) and the tail walk goes on past such a call.
  ##   A replay-confirmed sxSat replaces those kinds by what the routine each
  ##   variable held on the replayed run reaches (`symex.nim`'s
  ##   `emitProcValueLift`): PRC-02's `reexec/procValueGlobal` is exact again
  ##   (W3-z int2 had pinned it `ubTailUnverified`).
  ## - RFC-0016 W3-z R8 (344->345): a module-level closure variable no longer
  ##   opens every global in the route scan (`feGlobalRouteUnproved`): what it
  ##   holds when the run starts is read at run time (`closureRouteGuard`), and
  ##   only an environment whose type has a destructor (a hook dropping it
  ##   runs) opens them, naming the variable. The replay settle's answer for a
  ##   proc-valued variable is ordered (`heldAtCalls`): what it may hold AT
  ##   each call through it, so a routine stored after the last call, or a
  ##   start value replaced before every call, is not read.
  ## - RFC-0016 W3-z R10 (345->346; 343->344 on its branch): a closure WITH a captured environment
  ##   that a module-level proc-valued variable holds when the run starts is
  ##   named by the replay settle: its nested routine's address is taken in
  ##   module-level code (`nestedRoutineAddrs`), and an environment whose
  ##   captured values are their bytes alone crosses the re-exec wire
  ##   (`envRefusal`, `putEnv`/`getEnv`). One the settle cannot name leaves a
  ##   `feReplayDeclined` hint saying why on the confirmed claim.
  ## - RFC-0016 W3-z R11 (346->347; 344->345 on its branch): a start-value closure whose environment
  ##   has a destructor the compiler generated over strings, seqs and objects
  ##   of plain values (no user hook, `envBenignExpr`) keeps the route scan's
  ##   routes (`closureEnvRefusal`'s benign set), is named by the settle's
  ##   scratch wire, and crosses the re-exec wire when it holds one value
  ##   (`envCodecs`, `envField`).
  ## - RFC-0016 W3-z R12 (347->348; 345->346 on its branch): that environment may capture values of a
  ##   type declared outside the check's module, the library's included (the
  ##   type-bound hook probe, `symexEnvHooksFree`), and may be the linked one
  ##   of a routine nested in a nested one (`envBenignWhy`, the enclosing
  ##   chain's addresses in `nestedRoutineAddrs`); two or more captured values
  ##   of one type cross the re-exec wire (`envCodecs`).
  ## - RFC-0016 W3-z R8 follow-up (348->349): `heldWalk` snapshots the held set
  ##   at a call through the variable in a `var`, not a `let` (82542773). The
  ##   compile-time VM can alias a `let` copy of a `var` parameter, so the
  ##   snapshot could follow later stores and the held set differ. No
  ##   verdict change is demonstrated on the cases pinned; the bump keeps the
  ##   cache key honest for the changed walker code.
  ## - RFC-0016 W3-z int4r (349->350): the tail budget
  ##   (`tailWalkCappedChecks`) is the run's, shared by every tail walk it
  ##   makes (the winner's, or one per replay candidate since R2), where each
  ##   walk had a budget of its own; a walk that starts with none left fails
  ##   closed (`ubTailUnverified`). A candidate whose tail was walked on a
  ##   fresh budget was trusted before and is not now. Also: `buildClosure`
  ##   keeps the representatives that hold its raw parameter and range sorts
  ##   alive until the decl is made over them; a sort freed with its
  ##   representative was read and handed to `Z3_mk_func_decl`, and the
  ##   run's context faulted in `Z3_del_context` (`tsymex_r6_n40`, `n43`).
  ## - RFC-0016 W3-z int4s (350->351): the S8cn `lent`-loop decline of a
  ##   `for` over `items`/`pairs` applies only to a seq or an array. K2F-1's
  ##   magic-aware write scan reached it for a builtin set (`incl`/`excl` in
  ##   the body), whose `items` yields a computed ordinal the variable cannot
  ##   alias, and declined `tsymex_rfc0005_s8bv_iter_forms`' re-read pin:
  ##   sxUnknown there is sxSat again.
  ## - RFC-0016 W3-z int4x (351->352): a tail-walk branch's first scratch
  ##   check carries the part of the path's `pc` that defines the condition's
  ##   free symbols (`definingSlice`, the constraint-independence slice), so a
  ##   grown string's byte (`__setLenStr` = `s ++ pad`) is asked about the
  ##   run's string, not any string. The check over a free string spent its
  ##   whole bound undecided, and its capped answer kept the `pc` ask from
  ##   being made: a tail-walk fork that was undecided is decided now, and
  ##   the tail budget it spent is not spent.
  ## - RFC-0016 W3-z int6 (352->353): a tail-walk branch whose scratch asks
  ##   are both UNSAT is on a path the pins contradict (`foOffRun`), which the
  ##   walk no longer follows; it read as open and forked both ways at every
  ##   later branch. A tail that reached a decline or a spent budget only on
  ##   such a path is no longer unverified for it.
  ## - RFC-0016 W3-z int7 (353->354): a run walks the tail once per distinct
  ##   pins (`verifyTailDefinedOnce`): replay candidates with the same model
  ##   pins share one walk and its answer. A repeat walked again on what the
  ##   earlier walks left of the run's tail budget read `ubTailUnverified`
  ##   when that budget ran out; it now carries the answer of the walk under
  ##   its pins, and distinct pins keep more of the budget.
  ## - RFC-0016 0.10.0 review H2+H3 (354->355): the tail walk reads the kinds
  ##   a degrade token puts on a path the pins allow (`WalkCtx.tailUb`), so a
  ##   `{.noinit.}` read past the label is `ubIndeterminateRead` in
  ##   `witnessUndefined`, not a trusted sat; and `modelPins` pins only a
  ##   heap's initial array, not an opaque call's havoc epoch
  ##   (`heap_<k>@ep<n>`), so the tail walk no longer fixes a callee's effect
  ##   to the explore model's value.
  ## - RFC-0016 CR3 (354->356; 355 is another slice's): H7, `setLenUninit`
  ##   (`SetLengthSeqUninit`) is a may-write magic, so a `lent` loop over a
  ##   seq the body shrinks with it declines where the walk had kept the
  ##   element read. H4, a `..` / `..<` / `countup` / `countdown` bound is
  ##   read as Nim's inliner binds it (`transf.putArgInto`): a field path, a
  ##   `var` formal and a same-type conversion are re-read on every
  ##   iteration, `s[k]` through its address (declined when the body may
  ##   move that address), anything else copied once.
  ## - RFC-0016 CR-4 (354->357, the version reserved for the slice): a
  ##   routine `{.noinit.}` leaves `result` unwritten (a read before a write
  ##   is `ubIndeterminateRead`, H5); routine `nodestroy`, `codegenDecl`,
  ##   `constructor`, `asmNoStackFrame`, `emit`, `varargs` and
  ##   `importCompilerProc` decline.
  ## - RFC-0016 0.10.0 review H1 (354->358, the slice's reserved number):
  ##   closures sharing one environment share it on the re-exec replay wire
  ##   (`replaywire.putEnv`/`getEnv` intern environments with the `ref`
  ##   cells). The wire wrote a copy per closure, and a re-executed replay
  ##   confirmed a trusted `sxSat` a forked one refutes. A cached witness
  ##   carries the replay's confirmation in its soundness, so the key moves.
  ## - RFC-0016 0.10.0 review integration (int8): the four fix slices above
  ##   each bumped from 354 to a reserved number (355 to 358), so the merged
  ##   walker is 358 and every slice's version-floor pin holds against it.
  ## - RFC-0016 0.10.0 review F1 (358->359): the opaque-routine scan asks the
  ##   definedness table for an arithmetic magic's kinds under the routine's
  ##   profile. It had copied the signed-add `-fwrapv` guard onto the signed
  ##   zero divisor, so an opaque `div`/`mod` in a `-d:nelliFwrapv` build with
  ##   overflow checks off left `ubSignedDivZero` out of `witnessUndefined`
  ##   (the sat stayed untrusted only through the `low(T) div -1` kind the
  ##   scan adds for every signed division).
  ## - RFC-0016 0.10.0 review int8 (359->360): `boundRead` answers
  ##   `brUndecided` (copied only when the body cannot write the location)
  ##   for a node kind it does not list, where it had copied it; and
  ##   `boundChainHasDeref` answers "behind a pointer" (declined) for one,
  ##   where it had answered no. Both had been fail-open sentinels (K2F-4).
  ## - RFC-0016 review D1 S3 (359->361; 360 is the int8 integration's): the
  ##   opaque-routine scan classes an arithmetic magic's operand by its width.
  ##   It asked the `signedWide` and `lowByMinusOneWide` rows for every width,
  ##   so an opaque `int8`/`int16` `+ - * div mod` reported `ubSignedOverflow`
  ##   or `ubIntMinModMinusOne` where C computes in the promoted `int` (rows
  ##   `signedNarrow`, `lowByMinusOneNarrow`: defined). An over-report removed.
  ## - RFC-0016 review D1-F2 (361->362): every non-magic routine body carries
  ##   an arithmetic stamp. A body in a build that checks was unstamped, so a
  ##   callee of an `asUnchecked` body walked unchecked (it inherited) where
  ##   natively it is checked (F-2); `emits(acOverflow)` and the defined wrap
  ##   now read one regime (F-3). Key bytes: such a body's block renders
  ##   `@asBuild:` where it rendered no stamp.
  ## - RFC-0016 review R2-1 (362->363): a lambda's alias bodies are parsed as
  ##   its main body is (its own arithmetic and check scope, its declines, its
  ##   regime stamp), where they were parsed bare and walked under the applying
  ##   caller's regime. Key bytes: each alias body is a stamped block.
  ## - RFC-0016 review R3-1 (363->364): a labelled block is reconciled
  ##   after as before R2-2 (`syncedByItsParts` excludes it): its `break`
  ##   paths are survivors no inner statement synced. No key bytes change.
  ## - RFC-0016 review R4-1 (364->365): a labelled block reconciles only the
  ##   survivors that rejoined it from a parked exit (`reconciledHere`), not its
  ##   fall-through, which its statements synced: a callee that removes an
  ##   `mpairs` view's key inside a labelled block declined (sxUnknown) and now
  ##   answers. No key bytes change.
  ## - RFC-0016 review R5-1/R5-2 (365->366): reconciliation happens only where
  ##   effects are produced -- each leaf statement, each guard a compound
  ##   evaluates itself (`evalCondSynced`), and a `return`'s value before it
  ##   parks -- and no compound statement is reconciled over its span
  ##   (`reconcileCells`). A view and its Table written before a `break`, under
  ##   an `if`, or in a loop body a `continue` leaves declined (sxUnknown) and
  ##   now answer. No key bytes change.
  ## - RFC-0016 review R7-1 (366->367): a `return` value reconciles where it is
  ##   evaluated (`evalReturnSynced`), as a guard does (`evalCondSynced`) and a
  ##   leaf statement does (`walkCapSynced`): every evaluation point that can
  ##   produce an effect reconciles where it produces it. The parser hoists a
  ##   call that is an operand into a statement of its own, but leaves a bare
  ##   by-value closure call (a lambda, a proc-valued `let`, a proc field) in
  ##   a `return` value or a bare guard (`if c():`, `elif c():`,
  ##   `while c():`). The 366 walker deleted the `return` reconcile on the
  ##   premise that every call is hoisted; a closure writing an address-taken
  ##   variable through its pointer, applied in `return c()`, left the frame's
  ##   local stale for a `finally` or a `var` write-back. No key bytes change.
  ## - RFC-0016 review R7-4 (367->368): the concolic follow `while` asks each
  ##   test's outcome under the facts its lowering added (a closure call's
  ##   exit facts), as the follow `if` does. It asked under none, so a
  ##   by-value closure whose result the pins reach only through a path fact
  ##   (a write through an address-taken variable's pointer) read as
  ##   undecided, the loop stopped following at the first test, and every
  ##   branch after it recorded against the wrong loop count. No key bytes
  ##   change.
  ## - RFC-0016 review R8-1 (368->369): a closure call that is a `case`
  ##   scrutinee, or the key of a set or slice membership test under a loop
  ##   guard, is applied once. The parser embedded the inline call in every
  ##   `of` guard (each membership comparison), so the walker applied it once
  ##   per guard evaluated: a counter it bumped read two or three ahead of
  ##   Nim's. It is now bound once ahead of the chain (a loop with such a
  ##   guard takes the rotation). The follow `while` also checks `shouldStop`
  ##   per continuation, as the follow `if` does (R8-3). No key bytes change.
  ## - RFC-0016 K7c (369->370): a follow `while` cut at `maxLoopUnwind` while
  ##   the replay is still iterating marks the branch decisions recorded from
  ##   there on (`ConcolicCollectResult.soundBranches`); a flip targeting one
  ##   is `cfoUnmodelable`, not a solve against the fabricated continuation
  ##   (it answered a trusted `cfoUnsat` for a branch a real input flips). A
  ##   flip's soundness now also carries the collect pass's recorded walk
  ##   errors, so a cut run is `scIncomplete`. No key bytes change.
  ## - RFC-0016 W4 H1b (HRV-32; 370->371): a variant
  ##   constructor under a `case` EXPRESSION's `of` branch narrows its
  ##   discriminant to the branch's tag set, as the statement form does, so
  ##   a wide enum no longer forks over every declared arm (or declines past
  ##   `maxVariantConstructorForks`). Verdicts that were `sxUnknown` there
  ##   resolve. No key bytes change.
  ## - RFC-0016 CRH-07 (369->372; 370 and 371 are the integration head's):
  ##   `strutils.count`'s value is a fresh `v` with its definition in
  ##   `regexRecDefConds`, as `replace`'s is, so step 0 decides on the facts
  ##   alone; S8cf had inlined the term to avoid a crash. The crash was
  ##   `checkExact` holding an unowned `Z3_substitute` result while resolving
  ##   one definition against another (`count` over a `replace` value): the
  ##   roots built over the freed term read stale nodes (a false `sxUnsat` on
  ##   a satisfiable `count`) and were later released into them (SIGSEGV).
  ##   The query a count reaches changes shape; no key bytes change.
  ## - RFC-0016 K9c follow-up (371->373; 372 is CRH-07's): (1) an element
  ##   read, store, `pop` or `del` on a seq whose element type the model does
  ##   not back, that is not a placeholder (an empty literal, the stand-in of
  ##   a declined field read), keeps its modelled `IndexDefect` side and
  ##   drops an unreachable in-bounds side, so an empty `seq[seq[T]]`
  ##   decides exactly; a reachable one declines `seNestedSeqUnsupported`.
  ##   All four were raw raises or `seqElemAt`'s fallback, filed as
  ##   `weInternalWalkerFault`. (2) A named object the bridge declines
  ##   (`__unsupported:<name>`, a `when` member) carries the `Ref_T` key of
  ##   its placeholder (`uninterpRefKey`), so a field's `ptr T` and
  ##   `addr x` of a `T` are one sort (`c.owner == addr(a)` in
  ##   `rawDealloc`, a Z3 sort mismatch on the cpp walk of `create`). Key
  ##   bytes change for such a type (`Ty<U:...:rk=...>`).
  ## - RFC-0016 K9c-g (373->374): the rest of the unbacked-element class,
  ##   decided where the access is built rather than per caller. `seqElemAt`
  ##   of an element type the model does not back is exact when the seq's
  ##   length is the numeral 0 (no element to read) and otherwise declines
  ##   `seNestedSeqUnsupported`; a store into such a seq (`insert`, and any
  ##   `seqStoreArrs` caller) declines `seNestedSeqUnsupported` through
  ##   `seqStoreDecline`, `storeSeqElem` taints rather than raising. These
  ##   were `weInternalWalkerFault` (`insert` on an empty `seq[seq[T]]`).
  ## - RFC-0016 S8cg (PRC-29; 371->375, 372-374 held by other branches): a
  ##   `var openArray` view a later argument's call may write is read at the
  ##   call (`viewAtCall`), as Nim passes it, instead of declining
  ##   (`feEvalOrderUnmodelled`); a slice's bounds are checked where the
  ##   argument stands, and a path on which a later call moved a bound or the
  ##   storage's length declines. The view's frame condition also names the
  ##   variables a slice's bounds read (`laterLeavesView`): a later call
  ##   moving `gLo` in `fill(toOpenArray(gArr, gLo, 1), moveLo())` was a
  ##   trusted false `sxSat`. A `Table`'s keys stored as integer literals
  ##   are spelled as a choice among them (`isTabKeys`), and a product's
  ##   overflow check splits on an operand that is such a choice
  ##   (`mulOverflowSplit`): `ti_tuple`'s query, 121M units in a context of
  ##   its own, is decided under the defaults. No key bytes change.
  ## - RFC-0016 W4 S8ch (PRC-30; 371->376, 372..375 reserved by in-flight
  ##   branches): `addr g` of a module-level `var` is the global's own address
  ##   cell, one for the whole walk (`addrCellName`), which every frame keeps
  ##   equal to the global; it halted the path (`heUnsafeCast`). An address
  ##   cell's pointer is its own cell (`sel = 0`, `ptrSelOwnAtAlloc`), as
  ##   every other allocation's is. A pointer that addresses such a global
  ##   reads and writes its cell (`ptrTargets`' `inCell`), so `p[] = k` through
  ##   a callee's returned `addr g` decides. A by-value array formal whose
  ##   address the callee takes is the actual's location (`addrTakenArrayFormal`,
  ##   passed as a `var` formal): exact for a `var` actual, a part of one
  ##   with no dereference on the way (`h.a`, `m[j]`: `arrayFormalPath`,
  ##   copied in and written back to the path as a `var` actual is), and a
  ##   temporary; declined for constant data (SIGSEGV natively), a variable
  ##   another actual names, and any other actual. No key bytes change.
  ## - RFC-0016 W4 perf (371->377; 372-376 are reserved for other W4 slices):
  ##   a tail walk's branch asks (`concreteBranchAsk`) carry only the run-wide
  ##   pools that constrain a symbol the branch reaches past the pins
  ##   (`definingSlice`), not every pool of the run. A branch over a pinned
  ##   subject is decided where it spent a capped check undecided and forked,
  ##   so a tail can name fewer kinds (`ubTailUnverified` from a spent tail
  ##   budget) than it did. No key bytes change.
  ## - RFC-0016 W4 perf (377->378): the settle's replays run inside the run
  ##   (`CandidateReplay`), and only the tail of the candidate a replay
  ##   confirms is walked, with the run's whole tail budget; a candidate no
  ##   replay confirms carries `ubTailUnverified` instead of its tail's
  ##   kinds, and the per-pins memo (int7) is gone. A confirmed claim can
  ##   name fewer kinds: no `ubTailUnverified` from a budget earlier
  ##   candidates spent, and no proc-value sites from their tails in its
  ##   settle's lift. No key bytes change.
  ## - RFC-0016 S8ci (374->379; 375-378 are Wave 4 lanes in flight): a
  ##   query's own context (`ownContextSolver`) makes its terms in Z3's own
  ##   translation order of the roots, not S8by's `queryTermOrder` (roots in
  ##   order, arguments last to first). Verdicts are unchanged; Z3 units on
  ##   a query move (`lastNl`: 1,026,624 to 498,821 on Z3 5.1), so a walk
  ##   cut by its budget can cut elsewhere. No key bytes change.
  ## - RFC-0016 W4 perf (378->381; 379-380 are reserved for other W4 work):
  ##   a branch ask's `std/re` calls whose operands the pins fix to literals
  ##   take their value from the automaton (`foldPinnedRegexCalls`), and
  ##   their encodings leave the ask. Z3 4.13.4 spent a capped check on those
  ##   memberships over a ground subject; a branch it left open is decided,
  ##   so a tail or a replay can fork less and name fewer kinds. No key
  ##   bytes change.
  ## - RFC-0016 S8ci follow-up (379->384; 380-383 are Wave 4 lanes in
  ##   flight): an own-context search (`ownContextSolver`) runs Z3's
  ##   defaults under the first half of its bound; only one that half ran
  ##   out on goes on, on the same solver, with `smt.arith.propagate_eqs`
  ##   off, under what is left (`ownContextCheck`): the cheap equality
  ##   search spends wall time `rlimit` does not count. A query decided
  ##   within half its bound is searched as before; past that, verdicts are
  ##   the query's own either way, but a search cut by its bound can cut
  ##   elsewhere. No key bytes change.
  ## - RFC-0016 S8ci uneven split (384->389; 385-388 are reserved): Z3's
  ##   defaults get the first seven eighths of an own-context search's bound
  ##   (`eqsSplitShare`), not half; only a search that share ran out on goes
  ##   on without the cheap equality search. At half, two pinned UNSATs were
  ##   lost to the bound (`s8aq_rfind_before_piece`, `grow_stale_dead`), and
  ##   at three quarters the first still was. A search cut by its bound can
  ##   cut elsewhere than at 384. No key bytes change.
  ## - RFC-0016 W4 S8cp-r (381->391; 382-390 are reserved for other W4
  ##   work), PRC-34: system's `==` on two tuples or plain objects of atom
  ##   fields lowers to the conjunction of the fields' `==` (was `eqBV` on a
  ##   tuple, declined); a `type` section in a routine body is a no-op (was
  ##   `feUnsupportedStmtKind`). Verdicts that declined now decide.
  ## - RFC-0016 W4 S8cp-r (391->392), PRC-34: system's `==` on two seqs of
  ##   an atom element is equal lengths and element-wise `==` (ground when a
  ##   length is known, quantified otherwise; was `eqBV`, declined); a seq
  ##   whose element `==` may be a user's declines in the parser.
  ## - RFC-0016 W4 S8cp-r (392->394; 393 is reserved), PRC-34: whole-seq
  ##   `==` is quantifier free (the G4 hang lesson): a ground unroll over a
  ##   sound length bound of at most 64 read off the length term (a numeral,
  ##   or an `ite` of bounded arms), each element conjunct guarded by its
  ##   index being below the length; with no such bound it declines (was one
  ##   `forall` over the index). `==` on a record with a non-atom field walks
  ##   the compiler's instance of system's `==`, so each field compares with
  ##   the `==` Nim resolved for it, a user's included (was `eqBV`, declined).
  ## - RFC-0016 W4 S8cp-r (394->399; 395-398 are reserved), PRC-34: whole-seq
  ##   `==` with no length bound in the term over a non-float element is
  ##   equal lengths and equal masked data arrays (`lambda i. ite(0 <= i <
  ##   len, data[i], default)`, an array term, no quantifier); it declined.
  ##   A float element still declines there (IEEE `==` is not term equality).
  ## - RFC-0016 W4 S8cp-r (399->400), PRC-34 / PRC-23: a seq of seqs is held
  ##   leaf-split (a length array and a data array) and `s[i][j] = v` stores
  ##   through its inner seq, the outer index checked first; a seq of seqs
  ##   parameter, or a field of one, has a witness reader (`swrTree`), so its
  ##   verdicts decide (was `feUnsupportedWitnessType`, declined).
  ## - RFC-0016 F1 hotfix (381->401; 382-400 are reserved for in-flight W4
  ##   work): `searchDfa` reads its verifiers' `vok` after its state loop
  ##   too. A verifier that declined while the last state was expanded left
  ##   a built search language that is wrong (PRC-33 item 6b; an `skNoOcc`
  ##   one could be empty); the search now declines instead. No key bytes
  ##   change.
  ## - RFC-0016 W4 rv0005-lows (381->404; 382-403 are reserved for other W4
  ##   work): a replay's child ends otherwise for a few SUTs. A re-executed
  ##   child that never took its witness (a failed `execve`, a report it
  ##   could not open) is no run (`reRefused`, run-dependent) where it was a
  ##   crash; a child stopped by `SIGXCPU` or `SIGXFSZ` at the replay's new
  ##   CPU or file-size limit is undecided (`reTimedOut`) where it was a
  ##   crash; a value nested past `wireDepthLimit` declines where it was
  ##   handed over (or overflowed a stack). A cached crash or claim of those
  ##   is stale. No key bytes change.
  ## - RFC-0016 W4 rv0005-lows part 2 (404->406; 405 is reserved): a claim a
  ##   replay settled for a program reaching a body the key cannot see (a
  ##   foreign `importc` body, a proc variable's target; `implOpen`) is no
  ##   longer stored (INT-31, W-18): such a stored claim was served after
  ##   that body changed. Entries an earlier run stored for such a program
  ##   are stale. No key bytes change.
  ## - RFC-0016 W4 rv0005-lows part 3 (406->407): the key carries the
  ##   toolchain (`|tc=`, a digest of the compiler's `lib/` tree and binary;
  ##   INT-31): a toolchain republished under the same `NimVersion` was served
  ##   the verdicts its old `lib/` made. A concolic flip's solve asserts the
  ##   walker's run-wide facts under its caps (INT-33), which moves the flips
  ##   a closure condition's result decides. Every key moves.
  ## - RFC-0016 W4 rv0005-lows part 3 (406->408; 407 is reserved; INT-32): a
  ##   replay killed at `replayTimeoutMs` is no longer run-dependent (the bound
  ##   is keyed), so its verdict is stored; one ended by a signal from outside
  ##   the SUT is run-dependent and not stored; a lossy winner whose replay no
  ##   child could run is `rsRefused` (a new `ReplayStatus`, never run in the
  ##   host); a record with malformed gaps metadata is a miss; the strongest
  ##   raise per type is stored, not the first; a winner is lossy by its own
  ##   extraction only. Entries an earlier walker stored are stale. No key
  ##   bytes change.
  ## - RFC-0016 F2 hotfix (401->412; 402-411 are reserved for in-flight W4
  ##   work): a SKIP:NAME that can run without its MARK under
  ##   `(*LIMIT_RECURSION=n)` declines (`pcre_select.buildNfa`, the concrete
  ##   call too). Its re-run's depths were not modelled, and a call on a
  ##   literal or pinned subject read -21 for -1 or a match and the other
  ##   way round (SND-16); such a call is now unknown. No key bytes change.
  ## - RFC-0016 W4 rv0005-lows part 5 (408->413; 409-412 are reserved;
  ##   INT-36): a statement's stray lowering taint reaches the findings it
  ##   filed, so a hit solved mid-statement before the stray was found is a
  ##   candidate, not a clean winner. Entries an earlier walker stored are
  ##   stale. No key bytes change.
  ## - RFC-0016 PRC-35 (401->414; 402-413 are reserved for in-flight W4
  ##   work): `toInt`/`toBiggestInt`, `$` of a float on its faithful
  ##   sub-domain, `repr` of an integer, float, char and string, and `$` of an
  ##   enum hole ("") are modelled where they declined. No key bytes change.
  ## - RFC-0016 PRC-35 (414->415; 416 is rv0005-lows part 6's):
  ##   `repr` of a string is exact only where no byte is escaped and declines
  ##   elsewhere (the `str.replace_all` form was `unknown` for every escape);
  ##   a user `=dup` that is not the plain copy no longer declines every read
  ##   when no sink position runs it: an explicit call walks the hook, a copy
  ##   is the plain copy, and a sink position on its source's provable last
  ##   read is the move. Any other sink position declines (PRC-44). No key
  ##   bytes change.
  ## - RFC-0016 W4 rv0005-lows part 6 (413->416; 414-415 are reserved;
  ##   INT-34): a key starts with the walker version that wrote it
  ##   (`symexCacheKeyPrefixFor`, `w416:`), not the fixed `sx2:`, so every
  ##   key changes and every entry an earlier walker stored is a miss. Those
  ##   entries are removed only on request (`pruneForeignSymexRecords`, R8-04).
  ## - RFC-0016 INT-58 / INT-60 (381->417; 382-416 are reserved for other
  ##   W4 work): an undefined side the pruning budget leaves undecided is
  ##   asked again under `queryRLimit` before the path halts
  ##   (`decideUndefined`), so an unreachable float -> int conversion past a
  ##   rounding no longer ends the path untrusted; and `len` of an array
  ##   value folds to its element count wherever it is used (it declined
  ##   `feUnsupportedOp` as an arithmetic operand). Verdicts change from
  ##   `sxUnknown` to exact. No key bytes change.
  ## - RFC-0016 PRC-44 (416->418; 417 is reserved for in-flight W4 work): a
  ##   sink position a read of its source is surely reachable from runs the
  ##   type's user `=dup` (the parse walks the hook there, staged behind the
  ##   hook probes), where it declined. No key bytes change.
  ## - RFC-0016 S8co (PRC-33; 412->419, 413-418 are reserved for other
  ##   branches): item 3:
  ##   auto-possessification next to a character property or an extended
  ##   class is ported (`pcre_possess.compareOpcodes`), so a regex call
  ##   under a match limit whose repeat meets a `\p` or an OP_XCLASS is
  ##   decided where it declined (`match()'s call accounting is not
  ##   modelled for auto-possessification next to ...`).
  ##   Item 6: a concrete call keeps pcre_exec.c's SKIP:NAME
  ##   count and `ignore_skip_arg` as PCRE's own `int`s (no saturation at
  ##   100), and a re-run marks its whole chain ignored, so the automata
  ##   decide a count past `argCap` within an attempt.
  ## - RFC-0016 S8co item 9:
  ##   `strutils.count` of a literal `set[char]` and the overlapping
  ##   `count(s, sub, true)` lower (`iekStrCount`'s `count:set:` and
  ##   `count:over`) where they declined.
  ## - RFC-0016 S8co item 9b: `replace`'s `first` bytes are
  ##   computed in UTF mode (`pcre_select.replaceFacts`), each byte read
  ##   from the UTF-8 validator's boundary state and the verifier after it
  ##   from the state it leaves, so a `replace` that cannot match a subject
  ##   without one of them is decided where its `first` was every byte.
  ## - RFC-0016 S8co item 9c:
  ##   `replace`'s facts (`first`, `sure`, `pairs`) are computed for a
  ##   pattern with a `(*SKIP:NAME)` some path reaches without its MARK,
  ##   over every `ignore_skip_arg` an attempt can start with
  ##   (`attemptIgns`) and both CRLF start states, so a `replace` over such
  ##   a pattern is decided where its facts declined; an uncounted one is
  ##   resolved where it stands in the agenda (`pcre_select.normalize`), and
  ##   `first` in UTF mode no longer holds the continuation bytes under
  ##   `(*ANY)` on the JIT (no match starts at one).
  ## - RFC-0016 S8co item 4c:
  ##   8.37's JIT's `detect_repeat` folds are read off a token per opcode of
  ##   the code's layout (`pcre_jitrepeat.nim`), so a literal group with a
  ##   repeat's bytes (a literal OP_BRAZERO'd `(?:(?:ab)(?:ab)?)` after
  ##   `(?:ab)`, a `(?:(?:ab){2})` beside `(?:(?:ab)(?:ab))`) joins the fold
  ##   the JIT makes of it, and a limited call over it counts where the JIT
  ##   counts; a fold starting at a repeat's own wrapper is declined.
  ## - RFC-0016 S8co item 6b: the
  ##   search languages decline when a verifier declines while their last
  ##   state is expanded (an empty `skNoOcc` language stood for a pattern
  ##   whose attempt keeps a SKIP:NAME count past `argCap`: a false
  ##   `sxUnsat` for `find(...) == -1`); within an attempt a SKIP:NAME's run
  ##   is covered against the count the attempt started with (`Item.cov`),
  ##   never a re-run's saturated one; adjacent saturated SKIP:NAME
  ##   terminals alike but for their ids fold (`foldsSat`), so an attempt
  ##   that runs one per repeat iteration reaches a decision instead of
  ##   growing its agenda with the subject.
  ## - RFC-0016 S8co item 4, the automata: a search language of an attempt that starts with
  ##   `ignore_skip_arg` set under a limit builds (a DFA state holds one
  ##   world per assignment of the open SKIP:NAME guesses, `World`) where
  ##   it declined (`costStaleWhy`), or declines past `maxGuessStates`; a
  ##   `(*SKIP:NAME)` landing at the attempt's start under an event is a
  ##   bump (tag 3), not a flight past the start; the concolic scratch
  ##   solves fold a regex call on a pinned subject to its value
  ##   (`foldPinnedPoints`). A re-run's calls and depths are modelled
  ##   wherever the call counts: `capCosts` keeps an item the re-run brings
  ##   back under the match limit (`argCap` of slack), and a SKIP:NAME
  ##   terminal a decided item cut stays in the agenda (`keepsCut`), so
  ##   `rerunCosts` lifts its continuation's depth. The SND-16 decline (a
  ##   SKIP:NAME without its MARK under `(*LIMIT_RECURSION=n)`, walker 412)
  ##   is lifted: such a call is decided, concrete and in the automata.
  ##   Under `(*ANY)` in UTF mode a CR read as a final CRLF's (`symR2`) no
  ##   longer takes a non-final U+0085 / U+2028 / U+2029 lead after it: the
  ##   marked languages (`lkMark`, `skFirst`) had `$` hold before
  ##   `\r\xC2\x85\n`.
  ## - RFC-0016 PRC-45 (418->420; 419 is S8co's): a sink position whose source
  ##   is read in an `except` branch or a `finally`, a parameter that is not
  ##   `sink`, and a generic routine's site run the user `=dup` as the
  ##   compiler's graph has them; a source no read is reachable from moves;
  ##   a `sink` parameter read after the site is copied only when its type's
  ##   destructor is not trivial; a value holding the hooked type runs the
  ##   hook per hooked field and element; a copy of a local is a cursor as
  ##   the compiler's inference has it. No key bytes change.
  ## - RFC-0016 INT-59 / INT-61 / INT-62 (417->421; 418-420 are reserved for
  ##   other W4 work): a query a float interval argument refutes is asked as
  ##   `false` (`fpIntervalRefutes`), and a string length bounded by its
  ##   term's structure gets that bound beside the query
  ##   (`seqLenBoundFacts`), so a rounded division's range side and a
  ##   char-built string's overflow side are decided in a few units
  ##   instead of millions; `pointCheck` and `limitWorldRefuted` cut a solve
  ##   by their clocks only under a run clock, so under the pin settings
  ##   their answers are the step bound's; and a query that counts a
  ##   builtin set's members is asked first with each count a free variable
  ##   beside the ranges of its `int` views (`cardFreeAbstraction`,
  ##   `bvViewRangeFacts`), so a packed program's queries after a set row
  ##   no longer bit-blast the set again (six rows: past 16.5M units, now
  ##   about 6 times the rows' sum). Verdicts can change from
  ##   `sxUnknown` to exact. Key bytes change: the default
  ##   `queryTimeoutMs` is `1_200_000` (was `600_000`), which the default
  ##   settings' canonical form names.
  ## - RFC-0016 INT-64 (417->422; 418-421 are reserved for other W4 work):
  ##   `for a, b in items(c)` over a seq or an array of tuples binds each
  ##   element to a fresh name and each variable to its field, so
  ##   `tables.toTable` (`for key, val in items(pairs)`) is walked; it
  ##   declined `feUnsupportedStmtKind`. Verdicts change from `sxUnknown` to
  ##   exact. No key bytes change.
  ## - RFC-0016 INT-66 / INT-67 / INT-70 (422->423): a call of a routine the
  ##   program declares with a binary `{.magic.}` and no body is the infix of
  ##   the system routine of that magic and signature (`userMagicRewrite`);
  ##   a field read through a distinct object that borrows `.` is the base
  ##   object's field read; a type a template body in the routine declares
  ##   (no type until expanded) is skipped by the route scan, which stopped
  ##   the compile ("node has no type"). Verdicts change from `sxUnknown` to
  ##   exact; a program that did not compile does. No key bytes change.
  ## - RFC-0016 PRC-46 (420->424; 421-423 are taken): a `seq` of the hooked
  ##   type runs the hook per element (a `map`), a generic routine's `sink`
  ##   parameter read after the site is copied when its instance's type has
  ##   `tfHasAsgn`, and the cursor inference follows tied last reads, loops,
  ##   `try`, `defer` and nested routines. No key bytes change.
  ## - RFC-0016 INT-71 (421->425; 422-424 are reserved for other W4 work):
  ##   the global-route scan reads an `IdentDefs`' type slot as the type its
  ##   names' symbols carry, not as code. A template's `var x {.gensym.}:
  ##   seq[int]` keeps `seq[int]` as `[]` over the open choice of every `[]`
  ##   in scope at the template; the scan took each as a callee, walked into
  ##   an imported library's hooks and declined every read
  ##   (`feGlobalRouteUnproved`). Verdicts change from `sxUnknown` to exact.
  ##   No key bytes change.
  ## - RFC-0016 INT-72 (412->426; 413-425 are reserved for in-flight W4
  ##   work): a free `Rune` ranges over int32, its native domain, not
  ##   [0, 0x10FFFF]: `r.ord > 0x10FFFF` and `r.ord < 0` on a Rune parameter
  ##   were a false `sxUnsat`. `$r` and `toUTF8(r)` encode as std/unicode
  ##   does out of range (4/5/6 bytes up to 0x1FFFFF/0x3FFFFFF/0x7FFFFFFF, a
  ##   negative Rune ""); `size(r)` is modelled (it declined); `Rune(n)`
  ##   checks int32 (`RangeDefect`, it was a false `sxSat`); an int
  ##   conversion of a Rune (`uint32(r)`) converts its int32 value (it was
  ##   the identity). No key bytes change.
  ## - RFC-0016 PRC-47 (424->427; 425-426 are taken): a `seq` of a length the
  ##   walk does not know runs the hook per element as the compiler's loop,
  ##   a hook writing a global is folded in index order, a hook or field in
  ##   another module is bound before the main module, a `sink` tuple or
  ##   array alias has its flag where it is declared, `except E as e` and
  ##   iterators and templates are followed by the cursor inference. No key
  ##   bytes change.
  ## - RFC-0016 INT-57 (425->428; 426-427 are reserved for other W4 work):
  ##   the rendering `$v` of a bit-vector is registered, and its length and
  ##   its order or equality against another rendering lower to bit-vector
  ##   formulas over `v` (`strLenOf`, `renderCmp`; a merged `$b` compares by
  ##   cases, `litCmp`), so the sequence solver no longer decides them and
  ##   Z3's step counter no longer stalls on them. With no run clock
  ##   (`queryTimeoutMs = 0`) every step-bounded solve runs under the solver
  ##   stall backstop (`stallBackstopMs`), a wall deadline for the whole run:
  ##   a solve it ends is `beSolverUndef` naming it, the walk stops, and the
  ##   run is `rdQueryTimeout`, not cached. Verdicts change from a hang to
  ## - RFC-0016 PRC-48 (427->429; 428 is taken): a sink position in the loop
  ##   body of a `for` over an inline iterator is classified per inlined copy
  ##   (the compiler's cursor inference reads the inlined tree), and a `for`
  ##   over a closure iterator is a loop. No key bytes change.
  ## - RFC-0016 PRC-49 (429->430): a loop variable the compiler makes a
  ##   cursor (`transf.isSimpleIteratorVar`) is copied at every sink position,
  ##   a sink of a formal in the yielded expression is keyed by its `yield`,
  ##   and an iterator with a `try` or a scalar `openArray` formal is read
  ##   inlined. No key bytes change.
  ## - RFC-0016 INT-57 / INT-74 (428->431; 429-430 are reserved for other W4
  ##   work): a fixed-index byte of a rendering, and of a slice or a
  ##   concatenation over one, lowers to a bit-vector formula (`strByteAt`),
  ##   and a slice's length to SMT-LIB's definition over its base's length
  ##   (`strLenOf`), so `($t & "ab")[0 .. 1][0]` holds no string. Verdicts
  ##   change from `sxUnknown` (the stall backstop) to exact. No key bytes
  ##   change.
  ## - RFC-0016 PRC-50 (430->432; 431 is taken): a loop variable every
  ##   `yield` gives a value made there owns it, `let b = o` of an inlined
  ##   loop variable owns, and a magic call mutates no argument through a
  ##   pointer in the cursor inference. No key bytes change.
  ## - RFC-0016 INT-75 / PRC-51 (432->433): a parenthesised `for`
  ##   destructuring is read as the flat one and `items`/`pairs` destructure
  ##   their element (INT-75); the `=dup` shapes PRC-50 left declining are
  ##   modelled (PRC-51). No key bytes change.
  ## - RFC-0016 INT-65 (423->434; 424-433 are reserved for other W4 work): a
  ##   `pointer` holds the address it was converted from (`addr`, a `cast` or
  ##   conversion of a `ptr`/`ref`) or its nil (`pointerNilTy`, also an
  ##   uninitialised one), and `refEq` compares addresses of different
  ##   pointee sorts (nil against either side decides; two non-nil ones
  ##   decline `heUnresolvedRef`); a `ptr` cast from a `pointer` declines
  ##   `heUnsafeCast`. A proc value is its routine or closure or nil
  ##   (`nilClosure`, also an uninitialised proc variable): compared with nil
  ##   it is decided (`closureEq`), a call through nil declines
  ##   `ceUnsupportedHof`. Verdicts change from `sxUnknown` to exact. No key
  ##   bytes change.
  ## - RFC-0016 INT-76 (434->435): a `c_longdouble` value (a declared local,
  ##   initialised or not, or an expression of the type) declines
  ##   `feUnsupportedParamType` and halts the path (`declineLongDouble`, a
  ##   halting `isUnsupported`, `unHalt`); its reads were a
  ##   `weInternalWalkerFault` (`eqBV`/`cmpBV`, a field's `FieldDefect`), and
  ##   an initialised local was walked as an IEEE double, a trusted answer
  ##   on a type whose value is the C target's. Verdicts change from a fault or a trusted
  ##   answer to `sxUnknown`. Key bytes change for a halting marker only
  ##   (`;halt` in its `St<Un:...>`).
  ## - RFC-0016 INT-77 (426->436; 427-435 are reserved for in-flight
  ##   work): a float `range` (`range[0.0 .. 1.0]`, `range[-1.5'f32 ..
  ##   2.5'f32]`, anonymous or named) is classified (it did not compile:
  ##   `parseRangeBracket` read its bounds as integers) and modelled as the
  ##   closed IEEE interval in its width wherever the type lands, NaN
  ##   excluded, -0.0 admitted with 0.0, as Nim's range check is. Its bounds
  ##   enter a type's key (`Ty<F64:r[..]>`, by bits); a key without a float
  ##   range is unchanged.
  ## - RFC-0016 INT-78 (433->437; 434-436 are taken): an `int` part of a seq's
  ##   tuple or object element is held as the bit-vector of its width, as a
  ##   `seq[int]` element is, not as an Int. No key bytes change.
  ## - RFC-0016 INT-79 (437->438): a seq operand of a `for` that is not a
  ##   variable or a field chain over one (a seq literal) is bound to a
  ##   temporary once and the loop indexes it; an inline iterator's formal
  ##   bound as a copy is a local of the expansion to the S8cn `lent` check;
  ##   `mgetOrPut` with a computed key evaluates it once in the model. No key
  ##   bytes change.
  ## - RFC-0016 INT-80 (438->439): seq `&` (`seq & seq`, `seq & T`, `T & seq`)
  ##   and `add` of an `openArray` (`&=`) are modelled as a concatenation
  ##   (`iekSeqConcat`, an array lambda per data array) where they declined
  ##   (`feUnsupportedOp`) or faulted (`add` of a seq). It keys as
  ##   `Ex<SCC:left:right>`; no existing key bytes change.
  ## - RFC-0016 INT-82 (436->440, provisional; 437-439 are reserved for
  ##   in-flight work): an allocation (`new`, `T(...)`) is distinct from
  ##   every object of the walk's entry state -- a ref parameter, a ref
  ##   reached through one's fields or seq / table elements, a global's
  ##   entry value -- (`refProvenanceRoots`, heap_model.nim). `p == n` for a
  ##   caller's `p` and a fresh `n` was a false `sxSat`. No key bytes change.
  ## - RFC-0016 INT-80 (439->441; 440 is taken): `sequtils.concat(a, b, ...)`
  ##   over a varargs bracket is a left fold of `iekSeqConcat`, its elements
  ##   read in order, where its body was walked; `concat[T]()`, the empty
  ##   seq, was a compile-time parse error.
  ##   Self-append (`s.add(s)`, `s &= s`) is pinned as doubling. No existing
  ##   key bytes change.
  ## - RFC-0016 INT-83 (440->443, provisional; 441-442 are reserved for
  ##   in-flight work): Nim's `pointer` is modelled (a parameter, a field,
  ##   a local: it was `feUnsupportedParamType`): an address of its own sort
  ##   (`Ref_pointer`), related to each typed sort by the casts
  ##   (`iekPtrCast`: `cast[pointer](r)`, `pointer(q)`, `cast[ptr T](p)`),
  ##   which keep the address both ways; objects of two types are two
  ##   addresses; a location read at two types declines
  ##   (`heUnresolvedRef`). A `pointer` enters a type's key as `ptr` of its
  ##   placeholder pointee, and a cast as `Ex<PtrCast:..>`.
  ## - RFC-0016 INT-84 (443->444, provisional): a holey enum input (a
  ##   parameter, its fields, elements, table values, set members, a ref
  ##   cell's fields) ranges over its declared ordinals, not `[low, high]`:
  ##   a target only a hole reaches was a trusted `sxSat` whose witness no
  ##   caller can pass. A read site asserts the declared ordinals and 0 (a
  ##   zero-initialised slot) until the walk lowers a hole it does not see
  ##   made (a conversion to a holey enum, an opaque call;
  ##   `enumHolesMade`). A holey enum's ordinals enter a type's key
  ##   (`Ty<I:..:eo@[..]>`), a conversion to one `Ex<CIW:..h:..>`.
  ## - RFC-0016 INT-85 (444->445, provisional): a zero-initialised slot of
  ##   an enum or `range` whose declared values exclude 0 (`newSeq`,
  ##   `setLen` growth, `new`'s cells, a read through a container) holds 0:
  ##   a read site bounds a value to the declared domain only where it is
  ##   not a value the program made (`readRangeConds`, `madeValueCond`,
  ##   heap_model.nim), and a `range` excluding 0 has a zero
  ##   (`defaultZeroTotal`; `newSeq` of one declined). "It holds 0" was a
  ##   false `sxUnsat`; a caller's value still lies in the domain. No key
  ##   bytes change.
  ## - RFC-0016 INT-85 float (445->446, provisional): a zero-initialised
  ##   slot of a float `range` excluding 0.0 (`newSeq`, `setLen` growth,
  ##   `new`'s fields) holds +0.0: a float read site goes through
  ##   `readRangeConds` as an ordinal one does, so INT-77's interval bounds
  ##   only a caller's value. "It holds 0.0" was a false `sxUnsat`. No key
  ##   bytes change.
  ## - RFC-0016 INT-86 (444->447, provisional; 445-446 are reserved for
  ##   in-flight work): a discarded read the C compiler does not load (a
  ##   path through `.`/`[]`, a comparison, an unchecked conversion or
  ##   arithmetic: `discard p.n`, `discard p[]`) is not a dereference; a
  ##   nil `ref`/`ptr` there was a false `sxRaised(NilAccessDefect)` and the
  ##   label behind it a false refutation. A read into a dead C variable (an
  ##   unused `let`, `let _ =`, a discarded tuple or `len`) faults at `-O0`
  ##   and not at `-O2`: a nil on its path declines (`feUnsupportedOp`). A
  ##   read whose value is used or checked still faults. No key bytes change.
  ## - RFC-0016 INT-87 (444->448, provisional; 445-447 reserved for the
  ##   in-flight INT-85/INT-86 lanes): a `cstring` is held by value
  ##   (`tCString`: nil or its bytes, no NUL) instead of declining
  ##   (`feUnsupportedParamType`). `== nil`/`isNil`, `==` (content, nil
  ##   only equal to nil), `len`, `high`, `$` and `c[i]` (`c[len]` the NUL,
  ##   nil a nil dereference, past it undefined) are modelled; a write
  ##   through one, its address (`<`/`<=`/`cmp` compare addresses), a
  ##   `cstring(s)` of a held string and a content read beside a possible
  ##   alias write decline by name. A cstring literal is a value of the
  ##   tuple (it was a plain string), so a key holding one changes.
  ## - RFC-0016 INT-89 (447->449, provisional; 448 is reserved for
  ##   in-flight work): a discarded call returning `var T`/`lent T` computes
  ##   an address, not a read: its callee (registered `#viewaddr`) runs its
  ##   own reads and the address's index checks, and a nil pointer the
  ##   address is only offset from is no dereference (`discard varN(nil)`
  ##   was a false `sxRaised(NilAccessDefect)`, the label a false
  ##   refutation); a pointer the address loads declines (`-O0` faults,
  ##   `-O2` inlines it dead). A discarded or dead array element at a
  ##   variable index runs its bound check against the static length and
  ##   reads nothing through a nil `ref` (`discard p.arr[i]` was a false
  ##   nil-access claim). No key bytes change.
  ## - RFC-0016 INT-89 remnants (449->450, provisional): a view handed on
  ##   without the address wrapper. A discarded `lent` call is an address,
  ##   as a `var` one is (`discard lentN(nil)` declined); a view of a view
  ##   is the inner call's address; a view call as a `var` actual passes the
  ##   address and the call declines (`noRead(varN(nil))` was a false
  ##   `sxRaised(NilAccessDefect)`); an unused local copying a view's
  ##   location is the optimiser's (`#viewdead`: a nil on it declines; it
  ##   was a nil-access claim, `-O2` returns). No key bytes change.
  ## - RFC-0016 INT-90 (448->451; 449-450 are reserved for in-flight K9d
  ##   work; provisional): two typed views of one address agree byte-wise.
  ##   A read or a write of an exact-layout view (a fixed-width integer, a
  ##   float, a flat padding-free object of those) at an address the run
  ##   also holds at another such sort of the `pointer` space relates the two
  ##   sorts' heaps at that address (`crossSortLink`, `crossSortPropagate`,
  ##   runtime_heap.nim; the design is at `crossSortDesyncKey`,
  ##   heap_model.nim): `a[] == 5 and b[] > 1.0` over a `ptr int` and a
  ##   `ptr float` at one address is `sxUnsat` (it was an untrusted, lossy
  ##   `sxSat`), and a write at one sort is read at the other. No key bytes
  ##   change.
  ## - RFC-0016 INT-92 (450->452, provisional; 451 is reserved): INT-86's
  ##   optimiser class across a call. A call whose value nothing reads (a
  ##   discard, a dead local) registers its callee under `#resultdead`; if
  ##   the body never reads `result`, a pure read through a `ref`/`ptr` only
  ##   `result` takes is dead, and a nil on it declines (`discard rd(nil)`
  ##   was a false `sxRaised(NilAccessDefect)`: `-O0` faults, `-O2`
  ##   returns). A by-value actual whose formal the callee never names is
  ##   dead the same way (`noReadL(p.n)`). No key bytes change.
  ## - RFC-0016 INT-92 remaining shapes (452->453, provisional): a value is
  ##   dead when every place it reaches is (`onlyDeadUses`): a `discard`, a
  ##   local whose own uses are dead, a by-value formal its callee uses only
  ##   so, a part of `result` the caller does not read (the whole, or an
  ##   object's other fields: `#resultdead:<f>`), and a call forwarded into
  ##   such a result. Each was a false `sxRaised(NilAccessDefect)` (`-O0`
  ##   faults, `-O2` returns); a nil there now declines. No key bytes change.
  ## - RFC-0016 INT-90b (451->454; 452-453 reserved; provisional): a view
  ##   object is laid out at the offsets the compiler gives its fields for
  ##   the target (`IRType.cFieldOffsets`, `macros.getOffset`), so a padded
  ##   object is a view whose padding bytes are free (it declined to the
  ##   lossy verdict); an `importc` struct or a field layout pragma other
  ##   than `packed` leaves the offsets unknown and declines. The witness
  ##   writes every view's rendered leaves into the shared allocation
  ##   (`renderCrossSortViews`, `resolveRef`), so a cell held only at view
  ##   sorts with no desync is trusted, a view wider than its owner or over
  ##   its padding included (it was lossy). Every write of a path's heaps
  ##   goes through `heapPut` (heap_model.nim): a store into a shared view's
  ##   leaf heap that no splice reflects desyncs the path wherever it is
  ##   made (a `ptr`'s store into a field of a view object was a false
  ##   `sxUnsat`), and a `new`'s zero is spliced. No key bytes change.
  ## - RFC-0016 int6 integration + INT-93 (454->455): the address of a `var`
  ##   or `let` of the routine, and of a field of a plain object or tuple
  ##   one, is an address into the local's own frame slot
  ##   (`isNew.nFrame`/`nFrameOff`; `frameCellName`, heap_model.nim): no
  ##   object of the entry state (INT-82), and as a `pointer` an address of
  ##   the frame kind, its own object and its field's offset, so two locals'
  ##   addresses differ whatever their types and two addresses into one local
  ##   are equal exactly at one offset. `pointer(addr x) == pointer(addr y)`
  ##   of an `int` and a `float` local was a trusted false `sxSat` once
  ##   INT-83 met INT-65; so was a `ptr float` parameter's `pointer` equal
  ##   to a local's, and a local's equal to a `new` object's. The key adds `;frame=<off>` to such an `isNew`. Also INT-80's
  ##   `seq & T` tells a seq element from a whole seq operand (9bb7738c).
  ## - RFC-0016 INT-90d (455->456): a cross-sort view's read fact and splice
  ##   are made at the program's own alias where the path condition holds
  ##   it (`crossSortAddr`, runtime_heap.nim: the fact guarded by that
  ##   equality), and a splice into an Int-sorted cell records its
  ##   bit-vector (`bitsAsLeaf`, `intOfBV`), so a store through one view
  ##   read back through the other is ground bit-vector terms, not an array
  ##   alias under `int2bv(bv2int(..))` (a padded object's store-then-read
  ##   was 143-198 s and `sxUnknown`). No key bytes change.
  ## - RFC-0016 K9e (456->457): a scan closed form's `range` counter write
  ##   is checked as the loop's own step is (`scanCounterStore`,
  ##   dsl_parser.nim): `inc i` past the range raises `OverflowDefect` (a
  ##   signed base under overflow checks), `i = i + 1` raises `RangeDefect`
  ##   (under range checks), and unchecked the side declines. The `inc`
  ##   spelling was a trusted `sxRaised` `RangeDefect` Nim never raises,
  ##   and a false `sxUnsat` for its `OverflowDefect`. And a store into a
  ##   range target is checked by its RHS conversion alone
  ##   (`lowerConvIntRange`): `*=` on a range local is the product converted
  ##   into the range, a `char` converted into a `char` range takes the
  ##   conversion arm, and the walker's site check (`forkAssignRangeCheck`,
  ##   `isAssign.aty`) is deleted, so every assignment's key loses `;aty=`.
  ## - RFC-0016 int6 R2-08 (457->458): a
  ##   heap write through a ref drains the taint its cell and prototype
  ##   allocations queue (a pointee type the allocator declines: a `Table`
  ##   with an unsupported key, an ownership wrapper) onto its own path
  ##   before the RHS is lowered. The INT-37 entry check stopped such a walk
  ##   with `weInternalWalkerFault`; the decline's own kind is now reported
  ##   on its path. No key bytes change.
  ## - RFC-0016 int6 integration (458->459): the K9e scan-counter and range
  ##   conversion change (457) and R2-08's heap write taint drain (458) were
  ##   written on separate branches, each from 456; their merge is one tip
  ##   above both. No key bytes change.
  ## - RFC-0016 K2 c_longdouble sentinel (459->460): an element, tuple slot or
  ##   dereference of a container typed with `c_longdouble`, and a `cast` to
  ##   it, are `c_longdouble` values (`isLongDoubleTyped`): they declined as
  ##   a `weInternalWalkerFault` where the other sites decline
  ##   `feUnsupportedParamType`. No key bytes change.
  ## - RFC-0016 int6 float range stores (460->463; 461 and 462 are reserved
  ##   by sibling branches): a conversion into a float range is checked
  ##   (`iekConvFloatRange`, its one owner, key `Ex<CFR:`): `v = a`, `U(a)`,
  ##   an argument, and the store system's `+=`, `-=`, `*=` and float32's
  ##   `/=` make into the range they are instantiated at. Each was stored
  ##   unchecked, a false `sxUnsat` for its `RangeDefect`; float64's `/=` is
  ##   a plain `float64` routine and stays unchecked. Nim's check is `x < lo
  ##   or x > hi`, so NaN is a value of a float range (`rangeCondsIfNeeded`),
  ##   which INT-77 had excluded.
  ## - RFC-0016 int6 c_longdouble containers (same bump): an element or
  ##   dereference whose container is an `if`, `case`, `block` or
  ##   statement-list expression, a conversion, a field, or of a named
  ##   container type is read as the container's type
  ##   (`containerHoldsLongDouble`), and declines `feUnsupportedParamType`;
  ##   each was a `weInternalWalkerFault`. No key bytes change.
  ## - RFC-0016 int6 check scopes (463->465; 464 is reserved by a sibling
  ##   branch): a check option belongs to the code region it was compiled
  ##   under, in both directions. A routine declared under `push
  ##   rangeChecks: off` (bound, field, object alike) in a checked build is
  ##   walked unchecked instead of declining `feCheckOption`; one declared
  ##   under `push rangeChecks: on` in an off build raises `RangeDefect`
  ##   (it was a false `sxUnsat`: the range drain read the build's bit).
  ##   Each body takes the scope of its own declaration, never its
  ##   caller's; system's range store of `*=` and of a float range's `op=`
  ##   takes the build's, and its operand the caller's. Key bytes change:
  ##   every routine body carries `@on{...}:` in every build, and those
  ##   stores gain a block (their operand a `let`).
  ## - RFC-0016 int6-o overflow regions (465->467; 466 is reserved by a
  ##   sibling branch): `overflowChecks` belongs to the code region it was
  ##   compiled under, as the four checks above do. A user routine whose
  ##   position turns the build's overflow checks off on every reading
  ##   (`push overflowChecks: off`, `checks: off`) is walked unchecked, as a
  ##   `--overflowChecks:off` build is (`asPushedOff`: an `ubSignedOverflow`
  ##   halt, a defined wrap at 8 and 16 bits or under `-fwrapv`), instead of
  ##   declining `feOverflowCheckOption`; its caller and its callees keep
  ##   their own. An overflow pragma inside a routine's own definition, or a
  ##   position both pushed on and off in a build with overflow checks off,
  ##   declines `feCheckOption`. System's integer `*=` is walked as system's
  ##   routine (the build's arithmetic), as its range store was. Key bytes
  ##   change: such a body renders `@asPushedOff:`, and an integer `*=`
  ##   gains a block (its operand a `let`).
  ## - RFC-0016 int6-w scan text (467->468): the check-option scan reads a
  ##   module's text from disk when a macro first asks, after the compiler
  ##   parsed it. A file edited in between was read against the old
  ##   positions: two lines added above a `push overflowChecks: off` routine
  ##   read it checked, and its overflow came back a trusted `sxRaised` the
  ##   binary never raises. A user routine whose text on disk ends before
  ##   its position, or defines its name but not starting there
  ##   (`textDisagrees`), now declines `feCheckOption`. No key bytes change.
  ## - RFC-0016 int6-f field regions (468->469): a variant field accessed
  ##   on the wrong branch inside a routine pushed `fieldChecks: off` in a
  ##   checked build is walked as a `--fieldChecks:off` build walks it (the
  ##   union's bytes on c, `ubInactiveVariantField` on cpp) instead of
  ##   declining `feUnsupportedOp` on its path. The variant's memory is one C
  ##   struct in every region, so a program with any such region
  ##   (`SymexProgram.fieldImage`) carries the off build's union image (c)
  ##   and active member (cpp) through its checked regions too, which keep
  ##   their `FieldDefect` on the discriminator; on cpp a checked read of a
  ##   member an unchecked write left inactive is `ubInactiveVariantField`.
  ##   A checked access in a `--fieldChecks:off` cpp build no longer tests
  ##   the active member for its `FieldDefect`. No key bytes change (the
  ##   flag follows the bodies' `@on{...}` scopes).
  ## - RFC-0016 int6 D1 (468->470): a
  ##   command (`f x`) is a call in expression position too (`parseExpr`),
  ##   as it always was in statement position, and the call-shape
  ##   recognisers (`isMarkerCall`, the `addr` and `low`/`high` shapes, the
  ##   `for` iterator shapes, `calleeReturnsVar`) read both kinds. Semantic
  ##   analysis keeps the kind the source spelled: Nim 2.2.10's `filterIt`
  ##   ends in `move result`, and every path through it declined with
  ##   `feUnsupportedExprKind`, so no hit was clean and a `seq[seq[int]]`
  ##   parameter's walk enumerated every unwound path (past 900 s). No key
  ##   bytes change.
  ## - RFC-0016 int6 D1b (470->471):
  ##   `walkRLimit` charges each own-context solver a fixed
  ##   `walkerContextUnits` (25,000) beside its Z3 units and term visits: the
  ##   context, solver, check overhead and teardown no count saw, measured at
  ##   6.56 ms a query. A k-unroll of small queries (the k9cg FilterIt probe)
  ##   was charged about a quarter of its wall, so the budget did not bound
  ##   it and the walk ran to the stall backstop; it now ends on the budget
  ##   (`ckWalkWork`, `beBudgetExhaustedPrune`). A walk the budget cut
  ##   before is cut sooner, so verdicts move. No key bytes change.
  ## - RFC-0016 int6 D1d (471->472): a
  ##   pruning check that a model kept from an earlier SAT search satisfies
  ##   is SAT without a search (`refuteStatus`), `mergeMemberships` returns a
  ##   query with no membership literal at once, and `walkerContextUnits` is
  ##   re-measured at 20,000. A walk the budget cut before spends less and
  ##   may now decide (the k9cg FilterIt shape's unroll 4: 141.4M units to
  ##   86.0M), so verdicts move. No key bytes change.
  ## - RFC-0016 int6 l1 (472->475; 473-474 were held for wip/int6-a, which
  ##   integration renumbered to 476-477): a
  ##   routine a template or macro body spells is placed by the compiler
  ##   where the body is expanded, not on the line its name is written, so
  ##   int6-w's text guard read every such routine (a `{.dirty.}` template's,
  ##   or any template's that writes the name itself) as moved and declined
  ##   it `feCheckOption`. `textDisagrees` no longer tells such a name's
  ##   position apart (`expandedAt`), as it already did not for a name a
  ##   macro made; a text that ends before the position still disagrees.
  ##   Verdicts move (`feCheckOption` to a walk). No key bytes change.
  ## - RFC-0016 int6-a (475->476; bumped 472->473 on its branch): a stdlib
  ##   routine whose module pushes
  ##   `rangeChecks`, `boundChecks`, `fieldChecks` or `objChecks` off at its
  ##   position on every reading (`system.nim`'s and `strutils.nim`'s
  ##   `checks: off`), with no check pragma inside its definition, is walked
  ##   under that scope, as a user routine is, instead of declining
  ##   `feCheckOption`; its `overflowChecks` turned off so and modelled by no
  ##   stdlib row are walked `asPushedOff`. Key bytes change: such a body's
  ##   `@on{...}` scope and stamp, and its digest's `om=`.
  ## - RFC-0016 int6-a2 (476->477; 473->474 on its branch): a check pragma
  ##   under `when defined(x)`
  ##   (`not`, `and`, `or` of such) at a position the walk reads is decided
  ##   as compiled: the entry macro has its call site evaluate each `x` and
  ##   expands again, where the position was read both ways and declined
  ##   `feCheckOption` (float checks included). Key bytes change: such a
  ##   body's scope, stamp and digest.
  ##   RFC-0016 int6-a5 (also 477): a check push and pop inside a routine
  ##   body is modelled as a region of its own, its statements walked under
  ##   its check scope and arithmetic, where the routine declined
  ##   `feCheckOption`; unbalanced shapes still decline, and the opaque
  ##   defect scan reads such a body as unreadable. Key bytes change: such a
  ##   body's region blocks, their scope and stamp.
  ##   RFC-0016 int6-a6 (also 477): a push open at the import that first
  ##   compiles a user module (Nim's compile order, replayed from the
  ##   project file) is that module's position state, walked as such, where
  ##   it was a leak that declined `feCheckOption`; a stdlib module compiled
  ##   before the push is not reached. Key bytes change: such a body's
  ##   scope, stamp and digest.
  ## - RFC-0016 int6-m6 (477->478): a module-level call before or under an
  ##   import under a push no longer stops the compile-order replay where
  ##   its callee's name is defined, in every module visible at the call
  ##   (read as definition text alone), only by `proc`, `func`, `method`,
  ##   `converter` or `iterator` definitions: such a call imports nothing.
  ##   A template, a macro, an overload set holding either, or a name the
  ##   text does not place still keeps the coarse reading. Verdicts and key
  ##   bytes move where the replay now runs: such a body's scope, stamp and
  ##   digest.
  ## - RFC-0016 int6-m6 (478->479): a stdlib routine whose definition text
  ##   pushes check options inside its body is unreadable to the opaque
  ##   defect scan (any Defect, "may be undefined"), as int6-a5 made a user
  ##   routine, where it was read as one scope. Verdicts move (a trusted
  ##   label past such an opaque call is no longer trusted). No key bytes
  ##   change.
  ## - RFC-0016 int6-r2 (479->480): a conversion into a float range from an
  ##   integer (`U(i)`) converts the integer to the range's base first
  ##   (`iekConvIntToFloat`), then checks, as Nim does; it reached the
  ##   check's lowering as an integer and faulted the walk ("operand is not
  ##   a float", sxUnknown). An operand of any other kind declines at parse
  ##   time. Verdicts move (sxUnknown -> a definite verdict). Key bytes
  ##   change: such a body's IR.
  ## - RFC-0016 int6-t (480->481): the opaque defect scan finds a check push
  ##   in a routine's typed body (`dsl_parser.bodyCheckPragma`), not its
  ##   definition text, so a push a template expands or a macro emits makes
  ##   the body unreadable too; the text trigger is gone. The toolchain's
  ##   `system/iterators.nim` `unCheckedInc` step inside that module's own
  ##   iterators is read through (audited allowlist,
  ##   `tests/0016-allowlist/pushexempt.txt`). Verdicts move (a trusted label
  ##   or a trusted sxUnsat past such a callee no longer is; a callee reaching
  ##   a `sequtils` routine's own `unCheckedInc` is unreadable). No key bytes
  ##   change.
  ## - RFC-0016 int6-u (481->482): a routine declared inside a routine whose
  ##   typed body pushes check options (`check_options.typedPushingHost`) is
  ##   placed under that push and declines, as one inside a body whose text
  ##   pushes did (int6-a5); a template's or a macro's push around it was
  ##   missed and the routine walked under its host's checks. A host whose
  ##   typed body cannot be read declines too. The opaque defect scan reads
  ##   through `sequtils`' own `unCheckedInc` inside that module's routines
  ##   (audited allowlist, `tests/0016-allowlist/pushexempt.txt`), so a
  ##   callee reaching `concat`, `cycle`, `distribute`, `keepIf`, `delete` or
  ##   `insert` has its pre-int6-t verdict again. Verdicts move (a trusted
  ##   verdict through such a routine now declines; such a callee is readable
  ##   again). No key bytes change.
  ## - RFC-0016 int6-w2 (482->483): the opaque effect summary
  ##   (`dsl_parser.scanOpaqueEffects`) reads a declaration's names and value,
  ##   not its type slot, and a conversion's operand, not its target type:
  ##   a type runs nothing, and a template can leave one untyped in the typed
  ##   body (`toSeq`'s `seq[typeof(iter)]`), which stopped the compile with
  ##   `node has no type`. An expression whose type it reads but which has
  ##   none (`dsl_parser.typeless`) makes the call non-inert; `mayWrite`
  ##   reads such a stdlib argument as a pointer. The audited loop-counter
  ##   step's shape admits the routine's `result` as well as a local `var`
  ##   (`check_options.loopIncRegion`), so `sequtils.count` is read through.
  ##   Verdicts move (an opaque `toSeq(s.items)` builds; a callee reaching
  ##   `count` has its pre-int6-t verdict again). A stdlib routine declared
  ##   inside a stdlib body that pushes is placed under that push
  ##   (`typedPushingHost`, no longer skipped for the stdlib; none on 2.2.10).
  ##   The module-level call rule reads the definitions inside a module-level
  ##   pragma block (`check_scan.defsWalk`): a template there, named by a
  ##   proc's name too, keeps the coarse reading (a trusted verdict through
  ##   a module it imports first now declines). No key bytes change.
  ## - RFC-0016 int6-x2 (483->484): the audited loop-counter step of
  ##   `sequtils`' templates `findIt`, `keepItIf`, `toSeq` and `toSeq2`, which
  ##   expand into the caller's routine, is read through when the stepped
  ##   counter's symbol is declared at the template's own counter declaration
  ##   in `sequtils`' text (`check_options.loopIncCounters`); a user's
  ##   `{.all.}` step of its own variable stays unreadable. Verdicts move (a
  ##   callee using `findIt` or `keepItIf` has its pre-int6-t verdict again).
  ##   No key bytes change.
  ## - RFC-0016 int6-f2 (484->485): `findIt`'s counter step is read through
  ##   only where the typed loop around it calls a `system/iterators.nim`
  ##   `items` whose yields stay below `high(int)`, read from the resolved
  ##   iterator symbol (`check_options.boundedItemsLoop`): an openArray,
  ##   array, seq, string, set or cstring, or an ordinal slice or enum type
  ##   of at most 4 bytes. A user's or a `{.closure.}` `items`, sequtils'
  ##   over a closure iterator, and an `int` slice leave the callee
  ##   unreadable (an opaque `findIt` over an `int` slice was a trusted
  ##   sxSat). No key bytes change.
  ## - RFC-0016 CR4-H1 (485->486): a routine at its module's level, inside
  ##   the block argument of a template's or a macro's call, declines
  ##   `feCheckOption` where the expansion may push a check option around it
  ##   (a template whose text, or a template it expands, pushes; any macro;
  ##   a callee that is no name), as one declared inside a routine does
  ##   (`check_options.moduleLevelExpansionHost`). It was walked under the
  ##   module's own checks, a false verdict where the template came from
  ##   another module. No key bytes change.
  ## - RFC-0016 CR4-M2 (486->487): a cell held at several sorts whose float
  ##   leaf is NaN in the model is recorded lossy (`crossSortCellFidelity`):
  ##   the witness renders Nim's one canonical NaN, so the payload another
  ##   view reads (`a[] == 0x7FF8_0000_0000_0001`) is not replayed. An
  ##   INT-90 trusted sxSat becomes untrusted. No key bytes change.
  ## - RFC-0016 CI seq-eq (487->488): an unbounded whole-seq `==` masks each
  ##   data array as `map(ite, mask, data, const)` over a mask lambda that
  ##   reads no array, not as one lambda that reads the data array: Z3
  ##   4.13.4 answered the latter `incomplete (theory array)`. The term
  ##   changes, the verdict is the same where both decide. No key bytes
  ##   change.
  ## - RFC-0016 CR4-H1 round 3 (488->489): the expansion read of
  ##   `check_options.moduleLevelExpansionHost` resolves a callee by scope,
  ##   through transitive imports and `include`, from a per-module index
  ##   read once, and an expansion nested past the depth bound declines
  ##   (fail closed). A template reached that way, which the round-2 read
  ##   missed, now declines its routine. No key bytes change.
  ## - RFC-0016 INT-FI (489->490): the `=dup` a sink position runs on a seq
  ##   of plain values (`isPlainValueType`: no user hook anywhere in it) is
  ##   the value copy, not `dupSeqValue`'s k-unrolled element loop, which
  ##   ran the element type's empty `=dup` once per element: a `seq[int]`
  ##   added to a `seq[seq[int]]` in a loop multiplied the paths by the
  ##   unroll bound each iteration, and a path whose inner seq was longer
  ##   than the bound was tainted `beBudgetExhausted`. The fan-out and the
  ##   taint are gone; an untrusted sxUnknown at the walk work cap becomes a
  ##   trusted sxSat. No key bytes change.
  ## - RFC-0016 W4 perf (490->491): an `IndexDefect` raise side `indexOobSide`
  ##   forks is first asked the bounded check a loop guard runs under
  ##   (`loopArmInfeasible`), and dropped (and logged) when the path's own
  ##   facts refute it, instead of reaching `routeRaise`'s full solve. An
  ##   undecided side is kept. Verdicts are unchanged; the walk's solves and
  ##   prune log differ. No key bytes change.
  ## - RFC-0016 W4 CR (491->492): a routine a module-local template produces
  ##   at module level (its definition is not in the text by its own name) is
  ##   no longer declined `feCheckOption` by the module-level expansion read
  ##   for being unplaceable; each call spanning its line is judged by the
  ##   callee's expansion, which declines only when it may push. Verdicts of
  ##   such routines change from a decline to a walk. No key bytes change.
  ## - RFC-0016 code review round 3 (492->493): the module-level expansion
  ##   read resolves each callee in the defining module's scope and in the
  ##   instantiating module's (a name a template does not declare binds
  ##   there), indexes templates a template defines, takes every identifier
  ##   of an expansion as a candidate callee, and keeps a verdict decided by
  ##   the read depth for that depth only. A routine under a late-bound or
  ##   nested pushing template changes from a walk to a decline; a chain
  ##   once read too deep is read when reached shallower; a module that
  ##   instantiates a template-defining template at its module level exports
  ##   the templates it defines (a module-level call of a macro whose text can
  ##   build a definition fails closed for names the module does not hold).
  ##   No key bytes change.
  ## - RFC-0016 code review round 5 (493->494): the module-level expansion
  ##   read is structural, fail closed by construction: a routine at its
  ##   module's level is read only where every statement spanning its line
  ##   has an expansion closure the scan reads whole (every identifier,
  ##   through every module in scope, the templates reached injecting the
  ##   definitions their bodies hold) and finds pushing nothing; a module
  ##   whose statements expand any user macro, or a template not read whole,
  ##   is an open scope, in which a name no text defines is incomplete; a
  ##   template's product is placed by every statement whose closure reaches
  ##   the template; a routine whose definition the text does not hold at
  ##   its line, unspanned, declines. The round-4 per-form machinery (the
  ##   macro body-text keyword list, the one-level injection, the call hosts)
  ##   is gone. Routines under a transitively injected, block-defined or
  ##   macro-built pushing template change from a walk to a decline;
  ##   routines of open modules that are not plain definitions decline. No
  ##   key bytes change.
  ## - RFC-0016 code review round 6 (494->495): every template or macro
  ##   definition a module's text holds, wherever it stands (inside a `suite`
  ##   or `test` block, a `block:`, a routine's body), is the module's
  ##   scope's, so a use of a block-local pushing template declines; a
  ##   spanning statement's identifiers keep every call block nested below
  ##   the statement's own; a module-level call block is unplaced only where
  ##   its callee is a toolchain block template trusted by name (`suite`,
  ##   `test`), and any other callee no text defines, or one the scan cannot
  ##   spell, is incomplete; a pragma block's pragma slot is an entry. A
  ##   routine under a block-local, nested or untrusted-block pushing
  ##   template changes from a walk to a decline. No key bytes change.
  ## - RFC-0016 code review round 7 (495->496): a trusted toolchain block
  ##   (`suite`, `test`) nested at any depth below a module-level statement
  ##   (under a call block, in a definition's pragma slot; a routine's body
  ##   is not descended, R7-1) is peeled into entries of its own, mirroring
  ##   the spanning statement's identifiers, which leave it out. A routine
  ##   under a pushing template inside such a block changes from a walk to a
  ##   decline. No key bytes change.
  ## - RFC-0016 code review round 8 (496->497): a routine lexically inside a
  ##   routine of the text (a lambda in a body) takes its host's placement,
  ##   the host's body statements spanning it judged as the module's level
  ##   is (a macro call wrapping it declines); a template's product whose
  ##   name is a template parameter is placed by the name symbol's position
  ##   (the instantiating statement), not by every statement of the module
  ##   whose closure is not read. Lambdas in ordinary bodies and parameter-
  ##   named template products change from a decline to a walk. No key bytes
  ##   change.
  ## - RFC-0016 code review round 9 (497->498): a toolchain block trusted by
  ##   name (`suite`, `test`) inside a template's body is its own position,
  ##   left out of the template's closure (found wins over trust there too,
  ##   in the template's module or in the root); a product declared inside
  ##   one declines. A module's openness is positional: a lookup from a
  ##   module-level statement before the first opening entry is closed
  ##   (inside routine bodies every lookup keeps the whole module's openness).
  ##   Template products beside a trusted block, and template products before
  ##   a module-level macro call, change from a decline to a walk. No key
  ##   bytes change.
  ## - RFC-0016 code review round 10 (498->499, R8-1): an entry's ordinal for
  ##   the positional openness is that of its outermost module-level
  ##   statement, so an opener nested in a template call's block opens the
  ##   holder's own closure. A module-level template call whose block holds a
  ##   macro call and whose body names a macro-emitted name changes from a
  ##   walk to a decline. No key bytes change.
  ## - RFC-0016 W4 perf (499->500): a witness renders a nested seq
  ##   whose model length is over `preferredNestedSeqLen` within it where
  ##   the path allows it (`walk_solve.boundWitnessLens`: the query is
  ##   searched again with those lengths bounded; UNSAT or undecided keeps
  ##   the first model). A tainted walk, which answers every target hit as a
  ##   candidate and so extracts and replays each path's witness, rendered a
  ##   length the path does not constrain at a model value in the tens of
  ##   thousands (the `While` probe over a `seq[seq[int]]` parameter, about
  ##   100 s). Verdicts are unchanged; the witness of such a path is shorter.
  ##   No key bytes change.
## - RFC-0016 W4 getCheckOptions (500->501): on a toolchain with
##   `macros.getCheckOptions` (patch 0010, `nimHasGetCheckOptions`) a
##   routine's check options are the compiler's (`PSym.options`,
##   `check_options.compilerPosition`), not the text scan's reading of its
##   position: a routine a macro or a template produced, one under an
##   importer's push, one between a macro-built push and pop, is read
##   exactly where the scan declined `feCheckOption` or (SND-13) read it as
##   checked. Verdicts move (declines to walks, a false `sxRaised` to the
##   native verdict); without the API nothing changes. No key bytes change.
## - RFC-0016 W4 SND-13 fallback (501->502): without the API, the module-level
##   expansion rule (`check_options.expHiddenPushBefore`) declines a routine
##   that follows a statement at the module's scope whose expansion the scan
##   does not read (a macro call, a name an open scope cannot resolve), with
##   no written `{.pop.}` between them: the hidden push is bounded in neither
##   direction. SND-13's false `sxRaised` becomes a `feCheckOption` decline;
##   routines after a fixture macro call decline where they were walked.
##   With the API nothing changes. No key bytes change.
## - RFC-0016 W4 review (502->503): the order rule's openers by shape
##   (`check_options.expHiddenPushBefore`): a compound module-level statement
##   (`block`, `if`, `try`, `for`, `while`, `case`, `static`) holding an
##   unread expansion opens; a template of another module whose text leaves
##   the option stack changed (`stackUnbalanced`) opens, a balanced one does
##   not; no written `{.pop.}` clears an opener (a pop takes one frame of a
##   number the text does not tell); a template's product is placed in the
##   order by its name's position, and a routine the order does not hold is
##   declined where the module has any opener. Without the API, routines
##   after such statements move from a walk (a false verdict where the
##   hidden push was in force) to a `feCheckOption` decline. With the API,
##   `RoutineChecks.assertsMaybeOff` is true where the scan has not read the
##   module whole (`scanSide`): a shared stdlib iterator's `assert` then
##   declines instead of raising. No key bytes change.
## - RFC-0016 W4 review (503->504): the order rule's opener by a template's
##   stack effect is COMPOSED across the templates its text expands, in
##   source order (`check_options.expEffect`, now `expFold` over `expEvents`): a push in one helper's text
##   and the pop in another's is balanced (no opener; routines after it are
##   read again where 503 declined them), a helper's push nothing takes back,
##   or a net-zero pop-then-push that takes the caller's frame, is an opener.
##   An `include`'s statements take ordinals of their own in the module's
##   order, so a lookup from one before the module's first opening entry is
##   closed, as the includer's own are. Without the API, routines after a
##   pair-balanced template move from a decline to a walk; routines of an
##   included file before the module's first macro statement likewise. With
##   the API nothing changes. No key bytes change.
## - RFC-0016 W4 review, round 10 (504->505): the text scan's order rule, four
##   readings. A template's stack effect under a `when` is each branch's on
##   its own, the branches' common effect where they agree and no one effect
##   where they differ (an opener): the sequential walk read `when c: {.push
##   X.} else: {.pop.}` as balanced while the compiled branch pushes
##   (soundness; `tests/tsymex_0016_w4_order_f.nim`). A pragma key that is
##   one of the compiler's special words (`noinline`, `used`, `push`,
##   `rangeChecks`) expands no template or macro (`isPossibleMacroPragma`
##   requires a non-keyword), so it is no name the scan has to resolve. A
##   bracketed import item `a {.all.}` names `a` (it was an unplaced `?`
##   target that opened the module's scope from its first lookup). The
##   callee of a toolchain block template trusted by name (`suite`, `test`,
##   no text in scope defining it) is read by that trust in the order rule
##   as R5-3 reads its block, not as a name an unread expansion may have
##   defined. Without the API, routines of a module after a `suite` that
##   follows a macro in a `const`, after a `{.noinline.}` routine under an
##   `{.all.}` import, move from a decline to a walk; a routine after a
##   when-branch push moves from a walk to a decline. With the API nothing
##   changes. No key bytes change.
## - RFC-0016 W4 round 11 (505->506): an import's `{.all.}` names the same
##   module as the import without it, in every form the parser gives it. The
##   parser binds the pragma to the last path component (`import std/sequtils
##   {.all.}` is `std/(sequtils {.all.})`) or to the alias (`as sq {.all.}`);
##   round 10 read the bracketed item only, and the unbracketed form still
##   fell through the include-path reader, an unplaced `?` target that opened
##   the importing module's scope from its first lookup. Every reader of an
##   import path (the import graph's targets, the push leak's names, an
##   alias's name for `export`) now goes through one path reader
##   (`check_scan.importPathOf`). Without the API, routines of a module that
##   imports `std/x {.all.}` unbracketed, or any module importing it, move
##   from a decline to a walk; an `export sq` of an `as sq {.all.}` alias
##   re-exports the module instead of naming a symbol. With the API nothing
##   changes. No key bytes change.
## - RFC-0016 W4 round 11 review (506->507): the text scan's order rule. A
##   template may expand an argument, or a parameter's default, twice or
##   never, so a step standing there has no one count: a name whose
##   composed effect is not the identity, or a written push, pop or check
##   pragma, in a call's argument or a default makes the closure no one
##   effect, an opener (soundness: `twice(pushOffP()); popP()` read balanced
##   while a frame stays pushed; `tests/tsymex_0016_w4_order_g.nim`). The
##   pragma words a key is skipped for are wordrecg's less
##   `nonPragmaWordsLow .. nonPragmaWordsHigh` (the C/C++ codegen keywords,
##   which `whichPragma` maps to `wInvalid`: a user `template new` used as
##   `{.new.}` expands; soundness), compared normalised (the camelCase
##   words, `noSideEffect`, never matched). The names and the stack effect
##   are read from one traversal (`check_options.expEvents`); a trusted
##   block's callee is dropped by position, not by name. Without the API, a
##   routine after a template that expands a pushing argument other than
##   once, or after a codegen-keyword macro pragma, moves from a walk to a
##   decline; a routine after a camelCase pragma word in an open scope moves
##   from a decline to a walk. With the API nothing changes. No key bytes
##   change.

## - RFC-0016 W4 round 12 review (507->508): the text scan's order rule. A
##   trusted block's callee is dropped as `expTrustedBlock` extracts it
##   (`calleeName`: `a.suite`, `suite[T]` as well as `suite`), its receiver
##   and generic arguments still judged; a pragma item's key is read for the
##   compiler's `nkPragmaCallKinds` only (`k: v`, `k(v)`, `k"v"`, the last
##   unwrapped: `{.deprecated"x".}` is a pragma word), not `nnkCommand`
##   (fail-closed). Without the API, a routine after a dotted trusted block
##   or a string-literal pragma word moves from a decline to a walk; one
##   after an `nnkCommand` pragma item may move from a walk to a decline.
##   With the API nothing changes. No key bytes change.

## - RFC-0016 REPLAY-3 (508->509): two replay endings are run-dependent that
##   were not. INT-23: under `-d:useMalloc` a child that dies of `SIGSEGV`
##   (a failed allocation at the memory limit returns nil, no hook runs) is
##   `rdReplay`, so its `:unk` is no longer stored. INT-15: a re-executed
##   replay declines while the host holds a `setControlCHook` handler. A
##   verdict moves from a stored `:unk` or a confirmed witness to an
##   unstored decline, on a `-d:useMalloc` build or a re-exec path with the
##   hook set. No key bytes change.

## - RFC-0016 WF-1 (509->510): an arm-specific field read taken straight off a
##   declined variant constructor (`T(axis1: x, ...).a1`) bound its receiver,
##   the declined constructor's zero-value placeholder, into an
##   `isVariantField` statement that lowers it as a leaf; it ended in
##   `weInternalWalkerFault`. The receiver is bound to a `let` first, so the
##   run ends in the constructor's `feUnsupportedExprKind` decline. A
##   verdict moves from a fault (`sxUnknown`) to a classified `sxUnknown`.
##   No key bytes change.

## - RFC-0016 CRH-03 (510->511): `walkBlock` charges every live path past
##   `walkerLivePathFree` (1024) `walkerLivePathUnits` per statement to the
##   walk's `walkRLimit` budget. A walk whose live set doubles per guard
##   (a `ref` local rebuilt on a guard, nothing joined) was killed by memory
##   exhaustion with the budget nearly unspent; it is now cut as `ckWalkWork`
##   (`beBudgetExhaustedPrune`, `sxUnknown`). A walk never past 1024 live
##   paths spends the same units. No key bytes change.

## - RFC-0016 HANG-1 (511->512): a check that mentions a sequence-sorted term,
##   ran with the sequence theory on and spent at least `seqSearchUnitsFloor`
##   Z3 units is charged `seqSearchUnitWeight` times them against the walk
##   budget (`ownContextCheck`), and its rlimit is lowered to what the walk
##   has left over that weight. A walk cut by `walkRLimit` is cut earlier
##   (the verdict was `sxUnknown`/`ckWalkWork` already); a decided walk moves
##   only past 62.5M seq-searching units. No key bytes change.

## - RFC-0016 K10d (512->513): the 16 kinds nothing produced and `ceNotImplemented`,
##   `eeUninterpRefExtraction`, `ekZ3MemoryError`, `ekZ3InternalError`,
##   `ekZ3SolverError`, `feEnumOrdinalUnresolved`, `seVariantFieldOnDeclinedCtor`
##   and `weBreakOutsideLoop` leave `SymexErrorKind`, so every later ordinal
##   moves. A `stkUndefined` target's key spells a `UbKind` by `ord`, so its
##   bytes change; a stored record under the old spelling would name another
##   kind. Cached findings keep their kind by name and an unknown name reads
##   as absent. The unresolved-enum decline is `feUnsupportedExprKind`, a
##   halt on a loop-less jump or a non-variant variant-field receiver is
##   `weInternalWalkerFault`; no source program reaches those.

## - RFC-0016 PRC-STR-a (513->514): `==` and `!=` on
##   an array, and on a seq of any element but an atom, walk the compiler's
##   instance of system's `==` (`isSystemRecordEq`, now also system/
##   comparisons.nim), whose element `==` is the one Nim resolved, a user's
##   included; a system seq `==`'s `when nimvm` lowers its runtime branch, and its
##   payload-address shortcut is dropped. A seq compared with
##   itself over a float element declines. Was an `eqBV` decline for an
##   array and a non-atom seq. No key bytes change.

## - RFC-0016 PRC-STR-a2 (514->517): a seq, array, tuple or record `==`
##   holding a seq whose element `==` may be non-reflexive (a float, a user's
##   `==`) declines by name unless an operand is a fresh value (a
##   construction or a by-value call): Nim's payload-address shortcut makes
##   `s == s`, `let t = s; t == s`, a field and a local bound to it, and a
##   payload shared across a call boundary true where the element loop says
##   false, and the walk keeps no payload address. Replaces PRC-STR-a's
##   syntactic `s == s` decline. No key bytes change.

## - RFC-0016 FW-MIX (517->518): `+ - * /` on a float32 and a float64
##   operand widen the float32 exactly (`fpToFp`, RNE), as a comparison already
##   did, and the result is a float64. Was a `weInternalWalkerFault`
##   (`arithFloat` asserted equal kinds). No key bytes change.

## - RFC-0016 PRAGMA-1 (518->519): a local
##   pragma that changes no value a single-threaded walk computes (`align`,
##   `register`, `volatile`, `deprecated`, `guard`, `compileTime`, `byaddr`)
##   and a `{.bycopy.}` formal that is not `var` are admitted, where they
##   declined (`feLocalPragma`, `feUnsupportedOp`); a formal written
##   `x {.noalias.}: ptr T` no longer fails the walker's own build
##   (`formalSymNode`). No key bytes change.

## - RFC-0016 PRC-DEF (519->522): a routine formal typed only by its default
##   (`pad = 'x'`, `order = SortOrder.Ascending`) is read from the formal's
##   symbol, so the call binds and fills the default where it declined
##   (`feUnsupportedOp`). No key bytes change.

## - RFC-0016 PRC-CTR (522->524): `low`/`high` of a seq value fold (0 and
##   `len - 1`), so system's `min`/`max(openArray)` instance walks; `&` of a
##   string and a char, `s.add(c)` and `strutils.intToStr` are modelled
##   (see the handoff). Was a decline by name. No key bytes change.

## - RFC-0016 ALIAS-VAR (524->525): `seqAliasRisk` reads every field an
##   object can hold (an inherited parent's, a variant part's branches, nested
##   record lists and `when` branches; an unread node kind is risk), so a seq
##   `==` or record `==` of an object whose inherited field is a seq of floats
##   declines where it answered from the elementwise model. No key bytes change.

## - RFC-0016 NEGZERO (525->526): the binding of a call's result to the
##   callee's returned float (`retBindEq`) is SMT `=`, not IEEE `==`, so the
##   sign of a returned zero is the callee's (`1.0 / idf(0.0)` was `-inf` or
##   `+inf`, free). No key bytes change.

## - RFC-0016 PRC-GENVAR (526->527): a `var T` formal binds `T` at the
##   pointee (`parseHex(s, v)` no longer instantiates `T` at `var[int]`), and
##   a stdlib concept (`SomeInteger`, ...) matches a `range` type (`Natural`,
##   `range[0 .. 9]`) by its base type, where both declined
##   (`geConceptViolation`). No key bytes change.

## - RFC-0016 GECV (527->528): `geConceptViolation` leaves `SymexErrorKind`
##   (no program Nim compiles reaches it; the backstop is
##   `weInternalWalkerFault`), which moves the ordinal of every later kind,
##   and a `stkUndefined` target's key spells a `UbKind` by `ord`. No key bytes
##   change for a target that is not `stkUndefined`.

## - RFC-0016 REC-OBJ (528->529): an object holding a
##   `case` part inside a branch of another is an unsupported type and its use
##   declines by name (the walk stopped the build); system's `==` on a generic
##   instance of a record walks as over a plain object (it declined `eqBV` on a
##   record value). No key bytes change.

## - RFC-0016 PRC-ITER (529->530): a `return` in a closure iterator a `for`
##   calls leaves the expansion (it was declined); a `finally` around a
##   `yield` and a `var` element of a tuple yield are pinned as modelled.

## - RFC-0016 PRC-NESTVAR (530->531): a `case` part inside a branch of another
##   is an axis of the multi-variant with a parent guard (`parentAxis`,
##   `parentTags`), gated in `axisGate`; construction, reads and writes under
##   it are exact and a read off the guarded path raises FieldDefect (it
##   declined). The canonical form of a nested axis gains `;under=`.

## - RFC-0016 PRC-STDROWS (531->532): a `case` range label (`of 'a' .. 'f'`,
##   `of 1 .. 9`) matches by bounds (it declined `nnkRange`); `s[a .. b] = t`
##   on a string is modelled (a splice, an IndexDefect for an equal-length
##   write outside the string, a named decline for a splice outside it); a
##   stdlib `when nimvm` is its run branch; `system.cmp[T]`,
##   `parseutils.parseHex`, `algorithm.sort`/`sorted`, `strutils.align`/
##   `alignLeft` are walked by body; `system.cmp` on strings and
##   `strutils.formatFloat` decline by name. No key bytes change.

## - RFC-0016 PRC-STRLIB (532->533): the string-library calls beside the
##   string theory (W-41): `contains(s, {literal set})`, `split` by a char, a
##   set or with `maxsplit` (a literal receiver is folded, a symbolic one
##   declines by its `strutils.split/symbolicReceiver` facet), `cmp(a, b) <=>
##   0` on strings, and the stdlib rows `system.cmp`, `algorithm.binarySearch`
##   and `strformat.formatValue`; the string `cmp` facet is PRC-STDROWS'
##   `system.cmp/string`. No key bytes change.

## - RFC-0016 PRC-GEN (533->534): `std/options.
##   Option[T]` for a value type is the object `(val, has)` and is walked by
##   `options`' own bodies (`some`, `none`, `isSome`, `isNone`, `get`,
##   `get(default)`, `==`); `get` of a `none` raises UnpackDefect; an
##   `Option` of a pointer type declines by name. `none(T)` is lowered by
##   name; a by-value parameter's `lent` view is its own copy. No key bytes
##   change.

## - RFC-0016 PRC-HEAPA part 1 (534->535): a typed
##   raw-heap allocation is `new`'s cell. `create(T)` and
##   `cast[ptr T](alloc0(sizeof(T)))` bind a fresh zeroed cell of the pointee
##   (`heapAllocShape`, `mkNewT`) in place of the allocator's body; `createU`,
##   `alloc`, `create(T, n)` and a cast to a pointer of another size decline
##   by name; `dealloc(p)` of a typed pointer is nothing unless a later use
##   of `p` (or a loop it outlives) can reach the freed cell, which declines
##   as a use-after-free. A `case` object in a heap cell reached through a
##   global is pinned exact. No key bytes change.
##
## - RFC-0016 PRC-LIBM1 (535->536): the `math` composition routines: float
##   `mod` (C `fmod`: `fp.rem` corrected to the truncated quotient),
##   `degToRad`, `radToDeg`, `frexp` (the tuple, from the IEEE bit fields),
##   `round(x, places)` for `places` in 0..22 (0..10 for float32), `divmod`
##   (lowered by name; a zero divisor or `low(T) div -1` declines
##   `feCheckOption`), and `splitDecimal` and `almostEqual` walked by body;
##   `float(k)` of a `Natural`/`range` operand converts (it was a walker fault).
## - RFC-0016 PRC-STR-b (536->537): `$` of a seq, array, tuple, object and set
##   walks system's generic `$` as a routine (`collectionToString`, the tuple
##   and object `$`), `addQuoted` of a string or char is modelled for the
##   bytes it leaves alone, and `addInt` is the decimal text of its operand.
##   No key bytes change.
## - RFC-0016 PRC-HEAPA-1b (537->538): `dealloc(p)` of a typed pointer is the
##   exact no-op only when the cell has no other name. `usedAfterFree` follows
##   the symbol `p`; a use through an alias (`let q = p`), a store of `p`
##   (field, seq, global), an argument, a `return`/`result =`, `addr` or a
##   capture was invisible to it and the walk read the freed cell, which the
##   native run reads as undefined behaviour. `cellHasOtherName` declines
##   those by name, as does a parameter or reassigned pointer. No key bytes
##   change.


## - RFC-0016 PRC-HEAPA part 2 (538->539): `procCall f(args)` is a static
##   call of the routine the compiler resolved: a method it names is walked
##   as itself, not dispatched on the receiver's dynamic type (PRC-21);
##   `GC_ref`/`GC_unref` on a `ref` are their argument's evaluation, declined
##   for a cell whose type may have a finalizer or user `=destroy`, and for a
##   `GC_unref` that is not the release of an earlier `GC_ref` (PRC-20);
##   `new(p, finalizer)` is `new(p)`'s cell for a finalizer that writes no
##   global or cell and raises nothing, any other declines (PRC-19). No key
##   bytes change.
## - RFC-0016 PRC-VIEWS part 1 (539->540): a named proc type (`type Cl = proc (x: int): int`) is the proc
##   type it names, so a value of it is a routine or closure or nil and
##   `f == nil`, `f != nil` and `f.isNil` decide (PRC-13); `let p = addr
##   o.f` of a field of a `ref` object held by a `let` or a by-value
##   parameter is the field's own spelling for as long as `p` lives, as it
##   is under a value object's variable (PRC-14); `len` of a nested seq's
##   element needed no change (PRC-11, pinned). Verdicts change from
##   `sxUnknown` to exact. No key bytes change.
## - RFC-0016 PRC-CALL part 1 (540->541, PRC-28): `inc`, `dec` and `swap` on a
##   location whose index calls a routine (`inc(gs[nextI()])`) bind the call
##   once, before the read and the write-back, as Nim takes the address once.
##   Each declined (`feUnsupportedOp`) before. No key bytes change.
## - RFC-0016 PRC-CALL part 2 (541->542, PRC-36): a call to a user routine that
##   returns `var T` through a path over its `var` formals (`vs(s, i)` for
##   `s[i]`) names that location where it is used as a `var` actual or the
##   receiver of `inc`, `dec`, `swap` or an assignment, its by-value actuals
##   bound once in order. Each declined before. No key bytes change.
## - RFC-0016 W5 PBF (542->543): a call to a system magic with a `var`
##   parameter that the magic axis declines (`parseBiggestFloat`'s
##   `openArray[char]` overload, importc'd) records the row's `feUnsupportedOp`
##   at `ensureProcRegistered`, where it recorded `feOpaqueCallUnmodelled`
##   through the foreign-import opaque arm first. No key bytes change.
## - RFC-0016 PRC-VIEWS part 2 (543->544, PRC-12, AUD-08, PRC-10): a
##   `HashSet[string]` (a local, a field of a value object, a field of a `ref`
##   object) is held as a string-keyed table's present array; `incl`, `excl`,
##   `in`, `len` and a copy read and write it. Each declined
##   (`seUnsupportedSetCharInterop`) before. No key bytes change.
## - RFC-0016 PRC-CALL part 3 (544->545): a
##   `{.cast(uncheckedAssign).}` block on the c backend marks the program
##   `fieldImage`, so a value variant carries its byte image through the
##   discriminator write and the new arm's fields are the old arm's bytes at the
##   layout's offsets (PRC-37). A hooked type, cpp and a bool or range arm keep
##   `feUncheckedDiscBytes`. No key bytes change.
## - RFC-0016 PRC-HEAPB (545->546): a `Table[K, ref T]` value is a heap address
##   (a lookup is an address in the heap model, `tvRef`), so cells reached
##   through two keys, or through a copy of the table, follow heap identity
##   (W-44); `of` on a value object is decided by the type where `T` is the
##   value's own static type or an ancestor, and a descendant declines by
##   name (W-45). Verdicts change from `sxUnknown` to exact. No key bytes
##   change.
## - RFC-0016 PRC-CALL part 4 (546->547): a call
##   through a variable of a NAMED proc type is a closure call, as one of an
##   unnamed proc type was (PRC-13b); the proc-type test reads the type's
##   implementation, so such a call is also seen to move a seq or rearm a
##   ref. Verdicts change from `sxUnknown` to exact. No key bytes change.
## - RFC-0016 PRC-HEAPC (547->548): a value object of
##   an inheritance hierarchy the program tests with `of` against a proper
##   descendant carries the run-type tag as hidden fields (`@lvl1 ..`), as
##   the native object header does: a constructor sets it, every value copy
##   and conversion keeps it, a free value ranges over the type and its
##   descendants, and `of` reads it (W-45b). A program without such a test
##   keeps its terms and key bytes; a gated one's canonical form carries the
##   hidden fields.
## - RFC-0016 PRC-CALL part 5 (548->549): a stdlib Table slot (`t[k]`,
##   `t.mgetOrPut(k, d)`) handed to a user routine's `var` formal or receiver
##   is copied in at the actual (`KeyError` for `[]`, the insert for
##   `mgetOrPut`), the formal bound to a temporary and `t[k] = tmp` written
##   back on every exit (PRC-52). A table that is not a local with its address
##   untaken, another actual naming it or holding a closure, and a callee that
##   captures it or reaches a closure through a global decline by name.
##   Verdicts change from `sxUnknown` to exact. No key bytes change.
## - RFC-0016 PRC-ITER-b (549->550): a closure iterator with a `finally`
##   that a `for` calls is expanded with a flag set while the for-body runs,
##   and the `finally` is `if not flag`: a for-body that leaves the loop
##   (`break`, a routine `return`, a labelled `break`, a raise) abandons the
##   iterator as Nim's call-per-element loop does, and the `finally` never
##   runs (W-40c). It runs when the iterator ends by itself. Verdicts change
##   from `sxUnknown` to exact. A program with such an iterator carries the
##   flag in its canonical form.
## - RFC-0016 PRC-STRLIB-b (550->551, renumbered from 554 at landing): `a .. b` as a
##   value is system's `HSlice` (a plain object, walked by its own `..` and
##   `len` bodies), so `toSeq(a .. b)` is exact; `splitWhitespace` of a
##   literal receiver is folded by Nim's own routine, of a symbolic one it
##   declines by the `strutils.splitWhitespace/symbolicReceiver` facet (it
##   exhausted the unwind budget). Verdicts change from `sxUnknown` to
##   exact. No key bytes change.
## - RFC-0016 PRC-STRVIEW (551->552, renumbered from 553 at landing): `f(s[i], s)` with `s` a string: the
##   `var char` formal and the string are one memory, as a seq's element and
##   its seq are. A write through the char is seen as `s[i]` and a write of
##   `s[i]` through the char; a resize or whole assignment of the string while
##   the char is held declines by name (W-42). The shape declined before. No
##   key bytes change.
## - RFC-0016 SND-STRLIT (552->553, renumbered from 556 at landing): a `var char`
##   into a string's buffer (`f(s[i])`, `f(s[i], s)`) is modelled only when
##   the walk knows the string owns its memory. A literal's buffer is
##   read-only and Nim makes no copy for a `var` actual (a write is a
##   SIGSEGV natively; `s[i] = c`, `add` and `setLen` copy first), so a
##   string still on a literal's memory, or of unknown provenance, declines
##   by name (`bindVarLocs`, mode `strchar`). `$n` and `setLen` results are
##   owned. Verdicts change from a trusted `sxSat`/`sxUnsat` to `sxUnknown`
##   for the literal-backed shapes. Call keys of a `var char` of a string
##   gain a `:strchar` loc.
## - RFC-0016 SND-STRLIT-C (556->557, renumbered from 561 at landing): the owned strings of a seq of strings
##   (`seqStrOwned`, one bit for the whole seq: every element owns its memory),
##   of a tuple field, and the read-only callee made transitive (a `var char`
##   handed on to a read-only `var char` formal) and extended to a `ptr char`
##   formal of an `addr` actual. A `var char` / `addr` of such a string, which
##   declined `feUnsupportedOp` ("may be a literal's") or an unsupported
##   `ss[i][j] = c` write-back, is now exact; a literal element still
##   declines. Verdicts change from `sxUnknown` to exact. No key bytes change.

## - RFC-0016 SND-STRLIT-D (557->558, renumbered from 562 at landing): the ownership of a string is kept per
##   element of a seq of strings (`seqOwn`, an `Int -> Bool` array beside the
##   data, kept by the stores the walk models) and per cell of a string field
##   behind a ref (`Path.strOwn`, beside the field heap), and read as a term
##   (`SymVal.strOwnT`). A `var char` actual of a string whose ownership is a
##   term runs on the path where it holds, the other side declines by name
##   (the native SIGSEGV). Verdicts change from `sxUnknown` ("may be a
##   literal's") to exact. No key bytes change.

## - RFC-0016 SND-STRLIT-E (558->559, renumbered from 563 at landing): the ownership of a string is followed
##   two refs deep (the loc carries the parser's type of each object a field
##   step is a field of, `VarLoc.tys`), per string of an object or tuple that
##   is an element of a seq (`ownLeafPaths`: one ownership array per string
##   path, `locGet`/`locSet` step into the element), at a closure call (a
##   `var char` of a string is now recorded there, as it was not: a literal's
##   was a trusted verdict; an ownership term runs the body where it holds
##   and routes the other side as a tainted crash), and behind an index that
##   `stableIndex` does not vouch for (evaluated once into a `let`). Verdicts
##   change from `sxUnknown` ("may be a literal's") to exact, and a closure
##   call's `var char` of a literal from a wrong `sxSat` to a decline. No key
##   bytes change.

## - RFC-0016 SND-STRLIT-F (559->560, renumbered from 564 at landing): the ownership of a string is followed for an
##   element of an `array[N, string]`. A merge of two strings (the index fold
##   of a symbolic array index) keeps whose memory each side is (`iteSV`); an
##   array element of a seq keeps one ownership array per string of the array
##   (`ownLeafPaths`, `ownLeafOf`, `withOwnLeaf`); an `array[N, string]` field
##   behind a ref keeps the ownership of each string beside its leaf heap
##   (`Path.strOwn`, `heapStrOwnAt`'s array step), and the parser records the
##   array step of such a path. Verdicts change from `sxUnknown` ("may be a
##   literal's") to exact. No key bytes change.

## - RFC-0016 SND-STRLIT-G (560->561, renumbered from 565 at landing): the ownership of a string is followed
##   for an array of arrays of strings behind a ref (`strArrayDims`: one leaf
##   heap per string, row-major; `heapStrOwnAt` takes an index per level and
##   the parser records one array step per level), and for an array field of
##   up to `ownLeafCap` (1024) strings in a seq element (was 64 per array, 256
##   per element). Verdicts change from `sxUnknown` ("may be a literal's") to
##   exact. No key bytes change.

## - RFC-0016 SND-18 (561->562, renumbered from 566 at landing): a closure iterator's
##   `except` around a `yield` no longer receives a for-body's raise (native:
##   the iterator is called, not on the stack, so the raise leaves the loop).
##   The PRC-ITER-b abandon flag also guards such a handler, which re-raises
##   while the for-body runs. Verdicts change on a for-body raise under that
##   shape (a false `sxSat` for "the handler ran", a false `sxUnsat` for "the
##   raise escaped").

## - RFC-0016 PRC-STRLIB-c (562->563, renumbered from 568 at landing): `split` of
##   a symbolic receiver by a literal char or string separator is unrolled to 6
##   parts through `str.indexof`, the one execution past them a fresh seq on a
##   path tainted through the `uninitReadConds` sink (now `TaintCond`: kind and
##   message per deposit); the generic `cmp[T]` at `string` is `system.cmp`
##   (walked, exactly -1, 0 or 1), not the `memcmp` overload, so
##   `binarySearch(a, key)` over a `seq[string]` is decided; an instantiated
##   generic's own formals are no outer reach of its closure. Verdicts change: a `split` or `binarySearch` that declined is decided.

## - RFC-0016 PRC-STRLIB-d (563->564, renumbered from 569 at landing): `fmt`/`&` of an integer or a string with a
##   literal format specifier is lowered at parse time from `$n`, `substr` and
##   `&` (Nim's own `parseStandardFormatSpecifier` reads it): a radix-10 integer
##   width, alignment, fill, sign and zero pad is exact, and a string's width
##   and alignment pad by the rune count (`iekStrLen` of strOp "runeLen"), the
##   byte length where every byte is ASCII and a tainted path (a fresh count)
##   where one is not. Any other specifier declines by
##   `strformat.formatValue/specifier`. Verdicts change: a `fmt` with a
##   specifier that ended in the unwind bound is decided.

## - RFC-0016 SND-STRLIT-H (564->565, renumbered from 567 at landing): a read of a seq element that holds
##   strings (`isIndex` of a tree element) keeps each string's ownership
##   (`seqElemOwned`, was `seqElemAt`), so a field store that rebuilds the
##   element from that read (`ss[0].b = "lit"`) no longer records its other
##   owned strings as not owned. An owned store then a literal store to
##   another string of the same element goes from `sxUnknown` ("may be a
##   literal's") to exact. No key bytes change.

## - RFC-0016 PRC-52c (565->566, renumbered from 570 at landing): a call through a local proc value returning
##   `var T` is exact. A proc value that may hold several routines splits the
##   statement by the routine held (`if f == r:` per assigned routine, the
##   direct PRC-36 call in each arm, a named decline for the rest); a proc
##   value that holds one lambda, a lambda or a nested routine returning a
##   `var` of a captured local, resolve to the captured local itself. Verdicts
##   change: a `var`-returning proc value call that declined is decided; a
##   captured local passed by address through such a call still declines.

## - RFC-0016 PRC-NESTVAR-c (566->567, renumbered from 572 at landing): an unchecked write of a discriminator a
##   nested `case` part depends on is modelled (was `feUnsupportedStmtKind`):
##   the same value, and a value of the same branch, change nothing; another
##   branch gives the new arm and every nested axis under it a fresh value
##   (`feUncheckedDiscBytes`; zero where the write zeroes). A nested axis read
##   or written through a `ref` or `ptr` under `fieldChecks:off` is exact under
##   its parent's branch (was `feUnsupportedOp`); outside it, a named decline.
##   Verdicts change, no key bytes do.

## - RFC-0016 PRC-52d (567->568, renumbered from 573 at landing): a call through a local proc value returning
##   `var T` that may hold several lambdas, or a lambda and routines, splits
##   the statement by the lambda held (`if f == <lambda>:`, one arm per site,
##   the call read as that lambda's); a captured local handed by address
##   (`bump(f())`) to a top-level callee whose body and callees call through
##   no proc value is no longer a by-reference-capture clash (the cell and the
##   local agree after the call's copy-out), where it declined
##   (`ceCaptureByRefUnmodelled`); a proc value declared with a written proc
##   type returning `var` declines on the C++ backend (INT-95: the call does
##   not compile or drops its write). The guarded roots of such a call change,
##   so its canonical form does.

## - RFC-0016 PRC-STRLIB-e (568->569, renumbered from 571 at landing): `split` of a symbolic receiver by a set
##   of chars and `splitWhitespace(s, maxsplit)` are unrolled over fresh
##   part/separator/remainder strings with a char-class regex per part (to 6
##   and 4 parts, a tainted path past them); `fmt` of a bool or an enum with
##   a width or alignment is read where the specifier literal is; `$n` of an
##   8- or 16-bit integer is its digits from fresh digit variables, not
##   `str.from_int` (two renders in one equality ended `sxUnknown`). Verdicts
##   change: those that declined or ended undecided are decided.
## - RFC-0016 PRC-05 (571->572, renumbered from 577 at landing): a by-value actual the callee reaches by name
##   and only READS is decided (`byValueWritten`'s reach-by-name decline is
##   kept only for a callee that may write a global, a capture or the heap).
##   Verdicts change: `f(gs)` with a body that reads `gs` and the formal,
##   writing nothing, was declined and is exact.

## - RFC-0016 PRC-52e (569->570, renumbered from 575 at landing): a call through a proc-typed PARAMETER
##   returning `var T` is exact where the call passes a top-level routine for
##   it: the callee is registered specialised to that routine (its key gains
##   `#procarg:`), and the call through the formal is the direct call the
##   PRC-36 arm models. A lambda, a local proc value, a caller's parameter and
##   the walk's own entry still decline, each by its own name; on the C++
##   backend a parameter's written proc type declines naming INT-95. The
##   registered callee's key changes for such a call only.

## - RFC-0016 PRC-NESTVAR-f (570->571, renumbered from 576 at landing): the byte image of
##   a nested `case` layout, W-71f slice A. A multi-variant carries the C
##   layout pragma and no-copy-mem flags a single `case` does
##   (`IRType.mvLayoutPragma`/`mvNoCopyMem`; the latter is in `==` and, only
##   when set, in the canonical key). On the c backend with `fieldChecks:off`
##   and a derived layout, a value carries the top union's bytes
##   (`SymVal.mvImage`): built by construction, a free parameter and a zeroed
##   local, kept by an in-arm field write, dropped wherever a value is rebuilt
##   from its slots. An out-of-arm READ of a field of it is the image's
##   bytes. Verdicts change: those reads, `feUnsupportedOp` before, are decided.

## - RFC-0016 PRC-NESTVAR-f (572->573, renumbered from 579 at landing): the axis write, W-71f slice B. A
##   discriminator written under `{.cast(uncheckedAssign).}` of a multi-variant
##   that carries its image no longer drops it: a nested discriminator's bytes
##   go into the image, and a move to another branch reads the new arm's fields
##   and every axis under it (any depth), discriminator included, from the
##   bytes (`multiAxisMove`), split on those discriminators being in their
##   enum's range; the out-of-range side is the old fresh outcome. Verdicts
##   change: `v.j = jb` then `y`, `k = kb; k = ka` then `y`, a `kb` field over
##   `x`, `feUncheckedDiscBytes` before, are decided.

## - RFC-0016 PRC-05c (573->574, renumbered from 582 at landing): a by-value
##   module-level seq the callee writes ELEMENTS of by name (`wrG(gsq)` with
##   `gsq[0] = 99; s[0]`). Nim shares the payload with the formal on every
##   memory manager and backend, so the callee is specialised under a
##   `#galias:` key with the formal's uses spelled as the global (one
##   location); a callee that writes the seq whole, adds, or sets its length
##   keeps the decline. Verdicts change: `feUnsupportedOp` ("reaches by name")
##   before, decided after.

## - RFC-0016 PRC-NESTVAR-f (574->575, renumbered from 581 at landing): W-71f slice C. An out-of-arm WRITE of
##   a value of a multi-variant that carries its image is exact: the bytes go
##   into the image and every field of the active chain they cover takes its
##   value from it (declined where one is a bool or restricted place, or where
##   an active nested discriminator is covered). A nested discriminator read
##   outside its branch is its bytes in the image (an enum tag, a bool's 0 or
##   1; any other byte is the declined side). A bool nested discriminator is a
##   value of the axis write (`discFromImage`). Verdicts change: those accesses,
##   declined before, are decided.
## - RFC-0016 PRC-NESTVAR-f (575->576, renumbered from 583 at landing): W-71f slice D. A ref to a multi-variant
##   whose layout is derived carries the byte image in its heap cell
##   (`__@img`/`__@msk`, stored bytes under the active chain's fields): `new`
##   is zero (an uninit constructor, naming every field of the active chain,
##   indeterminate), a whole-cell store keeps the value's image, and a read
##   through the ref of a field outside its arm, or of a nested discriminator
##   outside its branch, is the bytes of the cell. A multi-literal omitting a
##   field of its active chain is zero-filled (`mvlZeroFilled`, the `Z` suffix
##   of its key). Verdicts change: those reads, declined before, are decided.

## - RFC-0016 PRC-STRLIB-f (576->577, renumbered from 578 at landing): a concatenation of integer renderings,
##   `fmt` fills and literals compared with a literal is a formula over the
##   values, split by part and by the sign branch (`catLitCmp`), so two or
##   three 32- or 64-bit renderings in one equality decide; `fmt` of an
##   integer in radix 2, 8 or 16 (`x`, `X`, `o`, `b`, `#`, the zero pad and
##   sign) is exact, its digits one rendering of the magnitude
##   (`$mag:<radix>:<typ>`, from bit groups of it: no digit variable, no
##   fact); `setLen` of a literal to a numeral length inside it (every `fmt`
##   text starts at `newStringOfCap`'s) is the literal prefix, not a fresh
##   leaf; `fmt` of a string (a bool, an enum) with a precision is exact on
##   ASCII, and past a byte above 0x7f the kept byte count is a fresh one in
##   [min(p, len), len] on a tainted path (`runeCut:<p>`), as the alignment's
##   rune count is. Verdicts change: those shapes declined or ended
##   `sxUnknown` at `seqQueryRLimit`.

## - RFC-0016 PRC-05g (577->578, renumbered from 584 at landing): an element of a module-level seq passed as a `var`
##   actual (`sqG(gsq[i])`) to a callee that also reads the seq by the global's
##   name. The global is the root of a `slot` entry (`globalSlotBinds`,
##   `slotGuards`): the frame keeps the formal and the element equal statement
##   by statement. A callee that resizes or reassigns the seq while it holds the
##   element, or passes the formal on to a callee that reaches the global,
##   still declines. Verdicts change: those calls, declined before, are decided.

## - RFC-0016 PRC-NESTVAR-f (578->579, renumbered from 585 at landing): W-71f slice E. A write through a ref
##   to a multi-variant whose cell carries the byte image: an arm field
##   stored outside its branch is the cell value with the field written
##   (`multiFieldStore`: bytes into the image, the covered fields of the active
##   chain re-read), stored back; a discriminator write that changes branch is
##   `multiAxisMove` over the cell value, per tag. A read through a ref no
##   longer takes the unwritten-byte taint when the value is the same whatever
##   those bytes hold, and a path the solver refutes does not reach the view
##   arm's decline. Verdicts change: those writes, declined before, are decided.

## - RFC-0016 PRC-15b (580->581, renumbered from 590 at landing): the entry value of a module-level `ref` or
##   `ptr` global is modelled (`programGlobal`, `entryValueOf`; any other `var` by value too, K9d-gN5b): an address as
##   a `ref` parameter's, nil or a cell the property did not allocate, its
##   pointee free in the logical heap, one value per run shared by every read
##   and every aliasing parameter. A read of it taints the path
##   `feGlobalHavoc`: an `sxUnsat` stands for every entry value, a hit is
##   decided only when a replay of the compiled program (which carries the
##   global as the process holds it) confirms it; K9d-gN (976->977): that confirmation is `rsAmbient`, not trusted, as the witness does not carry the global. Verdicts change: a read of
##   such a global, `feGlobalReadUnmodelled` before, is decided or replay-refuted.

## - RFC-0016 W-40b (579->580, renumbered from 587 at landing): a closure iterator held in a `let` (`let c = it;
##   c(); finished(c)`) is a replayed state: a synthetic yield count and a
##   `done` flag, each `c()` the iterator's expansion re-walked with its
##   yields skipped up to the count (`IterReplay`). Exact for an iterator that
##   touches only its own locals and scalar formals, called with the same
##   arguments each time; a call after a raise out of a call, an iterator that
##   is passed, stored or captured, and an impure one still decline by name.
##   Verdicts change: the shape, declined before, is decided.

## - RFC-0016 PRC-42b (581->582, renumbered from 588 at landing): `CountTable[K]` and `OrderedTable[K, V]` are `itTable` with a
##   flavor (`tfCount`, `tfOrdered`), and `Option` of a `ref`/`ptr`/`pointer` is the one-field object `(val: T)`. The
##   flavor is part of the type key (`:count`, `:ordered`; a plain Table's key is unchanged). A CountTable reads 0 for an
##   absent key, `inc` stores or removes at 0; insertion order is not modelled. Verdicts change: those, declined before.

## - RFC-0016 PRC-53 (582->583, renumbered from 592 at landing): the new arm of an unchecked discriminator
##   write (`{.cast(uncheckedAssign).}`), c: a bool field, or a `range` field
##   with its checks on, reads the old arm's bytes as a value on the side
##   where they are one (a byte of 0 or 1; an integer in the range's bounds),
##   exact; the other side keeps the replayed havoc. Verdicts change: a hit
##   through such a field, `feUncheckedDiscBytes` before, is decided.

## - RFC-0016 PRC-05k (583->584, renumbered from 593 at landing): `t.clear()` and `t.pop(k, v)` of a Table, OrderedTable or
##   CountTable. `clear` is the empty table assigned to the receiver; `pop` is `hasKey`, then (present only) `v` takes
##   the stored value and the key is deleted, and the bool is `hasKey`. With a live view the slot after the change
##   depends on the hashes, so those forms stay declined (PRC-05n). Verdicts change: the plain forms, declined before.

## - RFC-0016 W-36c (584->585, renumbered from 591 at landing): `s[a .. b] = t` on a seq is modelled as on a
##   string (the equal-length write, the splice by `s[0 .. a - 1] & t &
##   s[a + L .. ]`, an IndexDefect for a write outside the seq, a named decline
##   for a splice outside it); `cmp(a, b)` on strings read against `1`, `-1`
##   where that asks only the sign (`< 1`, `<= -1`, `> -1`, `>= 1`) is the
##   strings' own comparison. Verdicts change: those shapes declined before.

## - RFC-0016 PRC-NESTVAR-f (585->586, renumbered from 594 at landing): W-71f slice F. An `else` arm is an arm of the
##   multi-variant's byte image (c, `fieldChecks:off`): `multiImageGate` accepts it (its key -1 is no ordinal), the arm
##   selections of the image (`multiAxisImage`, a move, a field store, a ref read and write) are `armMembership`, a
##   nested discriminator read from bytes is in range where it is any tag of its enum, and a discriminator written
##   through a ref into an `else` arm moves over the image with the written value as its tag. Verdicts change: an
##   access of a `case` object with an `else` arm outside its arm, or a move to or from it, `feUncheckedDiscBytes` or
##   a decline before, is decided on c.

## - RFC-0016 SND-12 (586->587, renumbered from 595 at landing): a soundness regression of PRC-05c the integration
##   gate found. A `#galias` callee is specialised only when its by-value seq formal is read where it stands
##   (`formalReadInPlace`: an element of a copied type, a call's actual, a `for`'s iterable, the result). A
##   `let c = s` or `var c = s` is a cursor natively when cursor inference proves the formal unwritten, and
##   spelled as the global the walk copied it: a trusted wrong `sxUnsat`. Verdicts change: those shapes, and an
##   element owning memory held the same way, decline again ("reaches by name"); no key bytes change.

## - RFC-0016 PRC-52f (587->588, renumbered from 598 at landing): a proc-typed formal returning `var T` whose actual
##   is a capture-free lambda is specialised to it (`procActualBinds`, key `#procarg:f=lambda@<site>`; its call heads
##   name the lambda, `singleLambdaTarget`), and a call passing a LOCAL proc value for one is split by the routine it
##   holds (`splitProcActualStmt`, `f == r`, the else a decline). A lambda with a capture, or one whose formal is
##   used other than called, stays declined (PRC-52g). Verdicts change: those shapes, declined before, are exact on c.

## - RFC-0016 PRC-NESTVAR-f round trip (588->589, renumbered from 597 at landing): the byte image's conversion of an `int` field (`normSlot`,
##   `bv64Operand`) takes back the bit-vector an Int was converted from (`convertedBits`, `intOfBV`), as `leafBits`
##   does, instead of `int2bv` of the conversion. A parent discriminator moved twice through a ref (`r.k = lb;
##   r.k = la`, then `r.x != a`) reached Z3 as `int2bv(bv2int(bytes))` nested in the stored image, a query Z3 did not
##   return from under its rlimit (killed at 300 s to 900 s on c). Verdicts change: that shape is an exact sxUnsat in
##   well under a second; the terms of every image write of an Int-converted field change, no key bytes do.

## - RFC-0016 W-71f item 8 (589->590, renumbered from 600 at landing): an `int` field of a free ref read into the byte
##   image (an Int-heap cell no write reached, `select(h, r)` of a heap constant) gets its own signed bit-vector once
##   (`freeCellBits`), recorded as the cell's conversion (`intOfBV`) with `select(h, r) == bv2int(b)` an entry fact,
##   and the bits of an `ite` of converted Ints are the `ite` of their bits (`intTermBits`). The image reads `b`, and
##   a guard comparing the cell with a bit-vector meets it as `b`: no `int2bv` of a free Int against `bv2int` of the
##   other side, which Z3 did not return from (killed at 240 s to 300 s on c). Verdicts change: that shape is exact
##   in under a second; no key bytes change.

## - RFC-0016 PRC-42c (590->591, renumbered from 603 at landing): `deques.Deque[T]` is the seq of its elements front to back (`seqDeque` on `itSeq`, key
##   `Ty<Sq:..:deque>`; a plain seq's key is unchanged). `addLast` is an add, `addFirst` an insert at 0, `popFirst` reads
##   index 0 and removes it, `popLast` is a pop, `peekFirst`/`peekLast` read the ends, `[]` raises RangeDefect for a
##   negative index (`Natural`) and IndexDefect past the end, `[]=`, `clear`, `len`, `contains` and a `for` are the
##   seq's. `$`, `==`, `hash`, `shrink`, `toDeque` and a Deque parameter stay declined. Verdicts change: every Deque
##   program, declined before.

## - RFC-0005 S8cl (591->592, renumbered from 605 at landing): `newStringUninit(n)` is modelled where the walk entered its body and declined at the
##   `cast[ptr NimStringV2](addr result)` it stores the length through (`heUnsafeCast`, after PRC-HEAPA's `alloc0`
##   recognition let the walk get that far; it was `feUnsupportedStmtKind` before). Its result is a fresh string of
##   exactly `n` bytes (the same `Natural` guard and bound as `newString`), its bytes unspecified: the path is tainted
##   `feUnsupportedOpHavoc`, so a hit is replayed natively and a byte-dependent one is not trusted, while the length
##   alone is exact (an `sxUnsat` is sound over a fresh leaf). `isSetLen` canonicalises `;uninit` as it does `;fresh`.
##   Verdicts change: a program calling `newStringUninit` (or `substr`'s copy of one) declined before.

## - RFC-0016 CRH-10 (592->593, renumbered from 601 at landing): a query that multiplies two bit-vector terms (a nonlinear product) is asked first
##   over the integers (`bvIntForm`, `checkCapped`): each term its signed value, each `bvadd` / `bvsub` / `bvneg` /
##   `bvmul` the exact result wrapped back into range by a fresh quotient, under `bvIntFormRLimit` (1M). Its UNSAT is
##   the query's own; a model of it pins every bit-vector variable and the query itself is asked under the pins, so
##   a SAT there is the query's model. The overflow side of `x = x * x + k` once `x * x` is known not to overflow
##   spent the whole `queryRLimit` (250M units, 56 to 90 s) undecided on each of two asks, and four steps ended on
##   `walkRLimit` (`ckWalkWork`, 267 to 296 s). Verdicts change: those shapes are exact in under a second; a
##   nonlinear query's witness may be another model; no key bytes change.

## - RFC-0016 CRH-11 (593->594, renumbered from 607 at landing): a call in the index of an assignment target (`a[abs(x) mod 4] = v`,
##   `a[f(x)][g(x)] = v`, `a[next()] += v`, `inc a[abs(x)]`) is evaluated once, before the value, into a `let`
##   (`hoistIndexCalls` with `all`), and the target is lowered over it. Verdicts change: those shapes declined
##   (`unsupported nnkAsgn shape`, or `feUnsupportedOp` for `op=`) before; no key bytes change.

## - RFC-0016 W-36d (594->595, renumbered from 606 at landing): `let c = cmp(a, b)` over strings is the sign (-1, 0 or 1)
##   when every later use of `c` in its list reads only the sign (`signOnlyUses`: `c < 0`, `0 <= c`, `c == 0`,
##   `c < 1`, ...); any other read of it still declines by `system.cmp/string`. `chargedCallDepth` also leaves the
##   one `mergeAlt` frame `sort` calls out of the budget, so `sorted`/`sort` with a closure comparator over a
##   concrete length decides where it declined at `maxCallDepth`. Verdicts change: those programs, declined before.

## - RFC-0016 PRC-15c (595->596, renumbered from 608 at landing): the witness sets the entry value of a `ref`/`ptr` global. The global's entry value (`entryValueOf`,
##   nil or a cell, PRC-15b) rides in the heap snapshot beside the parameters (`entryGlobalParamName`), the replay child assigns each
##   global it renders before the property runs, and the native judge (`pinFind`) does the same (`SymexResult.entryApply`). A hit through
##   it is then a trusted `sxSat` where the compiled program takes it; an `sxUnsat` is unchanged.
##   K9d-gN5b widens the set the witness carries to the by-value globals `entryValueCarriable` names.
## - RFC-0016 PRC-53b (596->597, renumbered from 609 at landing): an `{.cast(uncheckedAssign).}` discriminator write is modelled on three more shapes. A scalar-only
##   variant with a hook of its own (`vNoCopyMem`: `=copy` as `{.error.}`, `=sink`) zeroes the case (`effectiveDiscMode`:
##   `dwmZeroing`), so the new arm reads 0 where it was a fresh value. A write through a `ref` or `ptr` variant is the
##   `fieldChecks: off` store of the tag (parsed in a scope without `fieldChecks`), exact on c; before, `feUnsupportedStmtKind`.
##   On cpp the old member stays the active one (`vActive`) and the new arm has no value to carry: a read through it is
##   `ubInactiveVariantField`, as under `--fieldChecks:off`; a program with an unchecked write now carries the active member on
##   cpp, as on c it carries the image. Verdicts change: those programs, declined before; no key bytes change.

## - RFC-0016 PRC-15d (597->598, renumbered from 610 at landing): a `let` `ref`/`ptr` global initialised by `nil` holds nil (`IRGlobal.init`, as a literal scalar `let` holds its
##   literal), so a hit that needs it non-nil is `sxUnsat` where it was an untrusted candidate. A `var` and a computed `let` stay free.
## - RFC-0016 PRC-53c (598->599, renumbered from 612 at landing): an object of two (or more) top-level `case` parts has a byte layout: each part is a
##   union of its own (`k`, a union, `j`, a union; `multiVariantLayout`), the image spans from the first union and `multiTopsImage`
##   lays each part's arms over it. An `{.cast(uncheckedAssign).}` write to one part's tag re-images only that part (the new arm reads the
##   old arm's bytes) and moves nothing in the other, so a hit through it is `sxUnsat` where it was `feUncheckedDiscBytes` (c).
## - RFC-0016 W-40d (599->600, renumbered from 613 at landing): a closure iterator value escapes its binding, passed to a proc that calls it (`drain(c)`,
##   `drain(it)`, forwarded on) and aliased (`let d = c`). The state of a value bound in the entry routine is `__gl:`-named cells
##   (the yield count, `done`, the raise flag), threaded through every call, so a callee's `c()`/`finished(c)` and an alias's `d()`
##   advance the one state the caller reads next; the callee is registered specialised to those cells, its iterator formal dropped.
##   A field, a capture, an iterator with arguments, a value bound inside a callee and a call after a raise stay declined by name.
##   Verdicts change: the shapes, declined before, are decided. Key bytes change only for a program holding an iterator value.
## - RFC-0016 PRC-15e (600->601, renumbered from 614 at landing): a `let` `ref`/`ptr` global bound to an allocation (`new(P)`, `P(a: 3)`, `create(P)`) is never nil
##   (`IRGlobal.nonNil`, an entry fact) and its fields stay free; the replay writes the witness cell's fields through the binding's own
##   pointer (`entryGlobals` `fixed`), since a `let` cannot be rebound. `g.isNil` is `sxUnsat` where it was an untrusted `feGlobalHavoc`
##   candidate; a field condition is a trusted `sxSat`. Key bytes change only for a program with such a global (`!nn` in `gl=`).
## - RFC-0016 PRC-42d (601->602, renumbered from 615 at landing): a `Deque`'s `x in d` (the linear scan, int/bool/string elements), `$d` (`[1, 2]`, int/bool
##   elements), `toDeque` of an array literal and `shrink` of literal counts are the seq flavour's (a loop or an unrolled edit over the elements), and a
##   top-level `OrderedTable` parameter's witness is rendered (`readOrderedTableAs`). Verdicts change: those, declined before.
## - RFC-0016 PRC-42e (602->603, renumbered from 617 at landing): a top-level `CountTable` parameter is decided: a free CountTable holds a key only at a non-zero count
##   (`containerCardConds`: `present(k) => data(k) /= 0` at every key term; a key no term names is rendered at count 1,
##   `readCountTableAs`). A Deque's `$` of string elements is `addQuotedText`'s, and `toDeque` of a seq variable is its copy. Verdicts
##   change: those, declined before.
## - RFC-0016 HRV-81b (603->604, renumbered from 619 at landing): `strutils.find(s, {literal set}[, start])` and `rfind` lower (`find:set:` / `rfind:set:`, `lowerFindSet`): the first (last)
##   byte of `s[start ..]` in the set as a fresh index over `pre ++ c ++ post` (`stripDecompConds`), or -1. Verdicts change: those, declined
##   `seUnsupportedStringOp` before (a computed set, start or last still declines). No key bytes change.
## - RFC-0016 HRV-07 (604->605, renumbered from 620 at landing): an if-expression arm that raises is a statement (`ifExprArmStmt`, as `hoistCaseExpr`'s arm), so a composite
##   result through `if c: raise E else: P(..)` binds; a `bool` symbolic discriminator of a variant constructor constructs
##   (`isVariantConstructSym`, was `weInternalWalkerFault`); the ordinals only an `else` arm covers join a symbolic discriminator's tag set
##   (a target on one was a false `sxUnsat`), bounded by `maxVariantConstructorForks`, a range-alias discriminator declines. Verdicts change:
##   those. No key bytes change.
## - RFC-0016 PRC-15f (605->606, renumbered from 616 at landing): a `ref`/`ptr` argument the model holds at the witness cell of a `let` allocation global is handed that global's own
##   pointer by the replay (`emitWitnessSplat` `fixedEntry`) and the native judge (`entryApply.alias`), so `p == g` is realised and a trusted
##   `sxSat` where it was an untrusted `feReplayRefuted` candidate. No key bytes change.
## - RFC-0016 HRV-07b (606->607, renumbered from 621 at landing): a symbolic index into a literal `let` array or seq of top-level routines (`fs[i](n)`, `procArrayCallIR`) is an `if` over
##   the literal indices whose out-of-range arm raises `IndexDefect`; a multi-case object constructor with a symbolic discriminator forks per tag across
##   the cartesian product of its `case` parts (`mvSymbolicCtor`), within `maxVariantConstructorForks`, past it `beBudgetExhaustedUnmodelled`. Verdicts
##   change: those, `feUnsupportedOp` / `ceUnsupportedHof` / `feUnsupportedExprKind` before. No key bytes change.
## - RFC-0016 PRC-05a, PRC-05d (607->608, renumbered from 620 at landing): a `lent` loop (`items` over a seq, a Table's `values` and `keys`) whose
##   body stores an element of the container binds its variable to the element's location (`items`: `c[k]`, as `mitems`
##   does; `values`: read again after each statement that may write the Table; `keys`: declines where a key is added or
##   removed), so the write is seen through it; and `pairs` / an array's `items` over an element that holds memory
##   copies it when only the body's own names reach the container (orc and arc). A resize, a whole assignment, a
##   pointer, an `addr`, a callee reaching the container by name and a proc value keep their decline. Verdicts change:
##   those shapes declined before.

## - RFC-0016 PRC-15g (608->609, renumbered from 623 at landing): a field a cell holds at the witness cell of a `let` allocation global is that global's own pointer in the replay
##   (`emitWitnessSplat` `cellFix`) and the native judge (`entryApply.apply`), so `gC.next == gC`, a cycle through two globals and a field of a parameter's
##   cell that is the global are realised and a trusted `sxSat` where they were an untrusted `feReplayRefuted` candidate. No key bytes change.
## - RFC-0016 PRC-42f (609->610, renumbered from 622 at landing): a CountTable's `[]=` of a negative count is the `AssertionDefect` raise (assertions on), `==` and `$` (up to one entry), `merge`,
##   `toCountTable` of an array literal or a seq variable, and `largest`/`smallest` of a UNIQUE extreme (a tie, a negative count at `largest` and no positive count at
##   `smallest` decline) are modelled; a CountTable or OrderedTable in an object field (`inc`, `[]=`, the witness); a Deque parameter (the seq witness, `toDeque`); a char
##   Deque's `$`; `isNone`/`isSome` of a `var` Option of a pointer (`get` of a `var` Option of a ref). Verdicts change: those, declined before. No key bytes change.
## - RFC-0016 PRC-53d (610->611, renumbered from 625 at landing): the unchecked discriminator write on cpp, for an object of two `case` parts. Each axis carries the member of its union last written
##   (`VariantAxisSym.active`, nil: the discriminator's own arm; `multiAxisActiveTracked`): a tag-only write leaves it where it was, a field write makes the field's arm the
##   active one, and a read through another member is `ubInactiveVariantField` (the single `case` model of PRC-53b), the other part untouched. A value whose member is not its
##   discriminator's that goes to a ref cell, a part set apart from the value or a callee's result declines (`feUncheckedDiscBytes`, `divergedActive`). No key bytes change.
## - RFC-0016 PRC-05q (611->612, renumbered from 624 at landing): a `lent` loop (`items` over a seq, a Table's `values` and `keys`) whose variable is last read before the first
##   statement that may write the container is the element as the iteration began, whatever reaches the container (a callee by name, a pointer, a `var` formal, a resize, a
##   whole assignment, a key added or removed); a size change is the iterator's own `AssertionDefect`, and a store that keeps the size is read afresh by the next step. A body that
##   names the variable from the first write on keeps its decline. Verdicts change: those shapes, declined before.
## - RFC-0016 HRV-21 (612->613, renumbered from 627 at landing): `raise e` is exact for a `var` local initialised by `newException(T, ..)` and never written again in its routine (raises `T`), and for the `as e`
##   binding of the innermost enclosing `except` handler (the bare re-raise of what it caught, so its dynamic type). A reassigned `var`, one taken by address and a binding of an
##   outer handler raised from a nested one stay `eeUnknownExnType`. No key bytes change.
## - RFC-0016 PRC-05a regression (613->614, renumbered from 628 at landing): `for x in d` over a Deque stays on the by-value `items` path; the lent-view binding (PRC-05a) took it and `parseMutIter` declined it
##   (`deques.items` is not a `yield c[k]` loop), so `d7`/`d7d` of prc42c read `sxUnknown`. Verdicts change: that loop is decided again.
## - RFC-0016 HRV-73 (614->615, renumbered from 629 at landing): `strutils.toOct(x, len)` with a literal `len` on a fixed-width int lowers as `toHex`/`toBin` do (`iekRadixFmt`, base 8, three bits a
##   digit). A `toHex`/`toBin`/`toOct` of a signed operand whose digits reach past its width, or of more than 64 digits, declines by name (the native call sign-extends a
##   BiggestInt). `nre`'s `find`/`match`/`contains` no longer take the `std/re` arm (a false `sxRaised`; they decline). Verdicts change: `toOct`, declined
##   `seUnsupportedStringOp` before; `nre` calls, a false `sxRaised(RangeDefect)` before. No key bytes change.
## - RFC-0016 HRV-64 (615->616, renumbered from 630 at landing): an augmented assignment (`+=`, `-=`, `*=`, `&=`) whose target is a numeric or string location reached through a ref, a ptr, a seq element or a chain of them
##   (`r.x += 2`, `s[i].x -= 1`, `r.s[i] += 1`, `r.f *= 2.0`, `r.st &= "x"`) is the read, operate and write-back of the simple variable's arm, where it declined `feUnsupportedStmtKind`; a range-typed
##   target keeps its decline. `{.bycopy.}` on an object type is read (`pragma:type/bycopy`, `feUnsupportedOp` before): the type is passed by value at any size, so `typeCopiedByValue` does not cap
##   its weight. Verdicts change: those shapes, declined before. No key bytes change.
## - RFC-0016 HRV-86 (616->617, renumbered from 632 at landing): `inc`/`dec` of an enum, `char` or ranged ordinal that is a field, a seq element or another lvalue (not a bare variable) is checked against its own
##   type's bounds as the bare-variable arm is, `OverflowDefect` outside them (`ordStepBounds`, `checkedOrdinalStep`); it declined `feUnsupportedOp` before. A range whose bounds are
##   not read still declines. Verdicts change: those receivers, `sxUnknown` before. No key bytes change.
## - RFC-0016 PRC-42g (617->618, renumbered from 635 at landing): `for x in mitems(d)` over a `Deque` is walked as the seq's `mitems` is (`parseMutIter`: the element is the location `d[k]`, a write
##   through it is a write to the deque, a length changed by the end of an iteration is Nim's `assert`); it declined `feUnsupportedStmtKind` before. Verdicts change: those loops,
##   `sxUnknown` before. No key bytes change.
## - RFC-0016 HRV-79b (618->619, renumbered from 638 at landing): the write-back of a by-reference capture whose value reaches heap cells (a `ref`, a seq of them) is carried (`applyClosureGround`, `heapOk`), the cells it
##   reaches threading through the heap as a call result's do; it declined `ceCaptureByRefUnmodelled` before. Verdicts change: those closure calls, `sxUnknown` before. No key bytes change.
## - RFC-0016 HRV-09 (619->620, renumbered from 636 at landing): `map` and `filter` over a seq of symbolic length with a closure (also a capturing `map`) unroll to `seqInlineThreshold` elements, each application
##   guarded by `index < len` (the closure's raises and exit facts hold only there); a length past the bound is the tainted fork `beBudgetExhaustedUnmodelled`, pruned where the path's
##   query shows no such length. `foldl` over a parameter seq no longer declines `lent/unlisted` (`nnkPragmaExpr`, the `a {.inject.}` of its body, is a listed node kind). Verdicts
##   change: those shapes, `sxUnknown` (`ceUnsupportedHof`, `feUnsupportedOp`) before. No key bytes change.
## - RFC-0016 PRC-42h (620->621, renumbered from 637 at landing): a local `OrderedTable`'s insertion order is modelled (item 1). An `svTable` of that flavor carries a stamp array (key -> the counter it was last inserted at) and the next counter
##   (`tabOrdKnown`/`tabOrdStamp`/`tabOrdNext`/`tabOrdFor`; `emptyTable`, `[]=`, `del`, and a join of equal orders carry it, every other site leaves it unknown and the order is believed only while it was written for the
##   value's own presence array, `tabOrderKnown`), and a `for` over such a table visits the keys in stamp order, exact, with no `feTableIterOrder`. A parameter table, a leaf rebuild, a call result and a join of two
##   different orders keep the free, replay-gated order. Verdicts change: an order-dependent verdict over a local OrderedTable, `sxUnknown` or replay-only before. No key bytes change.
## - RFC-0016 HRV-24 (621->622, renumbered from 641 at landing): under unchecked arithmetic an unprovable add/sub/mul/neg bans the int params it depends on (traced through the locals it reads), not every int param, so a provably safe sibling
##   promotes; a node the trace cannot follow keeps the whole-program ban. A string length carries the interval `[0, high(int)]`, so `s.len - a` is provable. Verdicts change: promotion (`r.abstractions`) in
##   `-d:danger` and `--overflowChecks:off` builds; the bit-vector and the Int answer the same. No key bytes change.
## - RFC-0016 HRV-13 (622->623, renumbered from 642 at landing): a `raise newException(T, msg)` whose message is a local the walk holds as a literal string, or a `&` of those and literals, carries that message (HRV-12; `foldRaiseMsg`, read from the raising path's own env, not the first path's). The
##   message reaches `raisedMsg` of the finding and `getCurrentExceptionMsg()`/`e.msg` in a handler, which were unknown for it. A `symexTarget` inside a statement the parse declined is named on its `isUnsupported` marker (`unHidden`, part of
##   the canonical form only when set) and auto-discovered as a target (HRV-22); its run says why it is not reached. Verdicts change: a handler reading `e.msg` of such a raise, `sxUnknown` or a degrade before. Key bytes change only for a program with a hidden target.
## - RFC-0016 W-40e (623->624, renumbered from 643 at landing): a closure iterator value in a field of a local object (`var m = Mach(it: cnt3)`, `m.it()`, `finished(m.it)`), one that takes arguments (the first call's are kept in cells, read by every replay, so a later call or a callee may pass others or none that matter), and one bound inside a callee that cannot recurse (its cells are `__gl:`-named, as the entry routine's are) are exact. A field's state is the cells of the value it was built from, keyed `m.it`; the object holds a placeholder nil there, and every use of `m` is checked lexically to be a field access or a call of an iterator field. An object that escapes, a capture, a recursive binder and an impure iterator stay declined by name. Verdicts change: those shapes, declined before, are decided. Key bytes change only for a program holding an iterator value.
## - RFC-0016 INT-06 (624->625, renumbered from 646 at landing): an array access whose index type names more positions than a term walk takes (`termWalkMaxDepth`) but whose path confines the index (`a[n and 7]`, `a[n mod 8]`, a `0 ..< 8` guard, on `array[1024, int]`) is exact over the positions the path proves it can name, not declined. The proof is two bounded solver queries at most (the array's first and its last `termWalkMaxDepth` positions); an undecided query or an index elsewhere keeps the decline. Verdicts change: those accesses, declined before, are decided. Key bytes change only for a program holding such an access.
## - RFC-0016 PRC-53e (625->626, renumbered from 640 at landing): the unchecked discriminator write on cpp reaches a part with an `else` arm (its member is a value no explicit tag names; a nested part stays untracked and declined). A
##   hooked multi-variant of scalar fields with no `else` or nested part zeroes the written part (`effectiveDiscMode`); a `{.packed.}` object of one `case` part is no longer declined at the
##   K3c type row (a plain packed object and a two-part one still are). Verdicts change: those shapes, `sxUnknown` before. No key bytes change.
## - RFC-0016 PRC-41 part 2 (626->627, renumbered from 644 at landing): float64 `mod` (C `fmod`) is exact by a bit-level restoring division of the aligned significands (`fmodBits`, the model float32 now takes too; `fp.rem`,
##   which did not terminate over the 11-bit exponent, is gone), and `frexp(x, exponent)` writes its `var` actual through the write-back arms and returns the fraction. The
##   `math.mod/float64` facet cell is gone (one row, both widths); `math.frexp/exponent` is a modelled row. The transcendentals stay declined by name (PRC-41b). Verdicts
##   change: float64 `mod` and the `var` `frexp`, `sxUnknown` before. No key bytes change.
## - RFC-0016 AUD-05 (627->628, renumbered from 647 at landing): step 1c's equality classes close under word cancellation: a stated word equality with a common term at one end of both sides (`y ++ "x" = z ++ "x"`) emits `implies(A = B, y = z)` and joins `y`, `z`, so a needle link guarded by `y = z` fires theory-free. Verdicts change: a query step 1c now refutes that a cancelled step 1 and an exhausted uncapped step left `sxUnknown`. No key bytes change.
## - RFC-0016 INT-27 (628->629, renumbered from 651 at landing): under `--panics:on` replay is no longer declined for every target (`replayInScope`); the child classifies a Defect at its raise through `unhandledExceptionHook` (`armReplayPanic`), so a lossy clean winner can be `rsConfirmed` and `trusted()`, and an `scSpurious` crash candidate settles into a `witnessUnsafe` claim instead of `sxUnknown`. Verdicts change on panics builds only; no key bytes change.
## - RFC-0016 INT-05 (629->630, renumbered from 650 at landing): an alias of an object type, and a chain of aliases (`O2 = O1; O1 = O`), classifies as the object: the alias arm of `classifyType` follows the symbol on an alias's right by its definition (`classifyResolvedType`) when its `getTypeInst` resolves back to the alias. Verdicts change: a parameter, field, seq element, tuple member, ref pointee or local of such a type was `feUnsupportedParamType` (sxUnknown) and is now decided. No key bytes change.
## - RFC-0016 HRV-24b (630->631, renumbered from 653 at landing): the unchecked-arithmetic wrap scan proves more nodes and traces more of them per node: a local carries the hull of the values its `let` and assignments give it (`localIntervals`), a parse result has the int64 window, a seq length `[0, high(int)]`, a string length `[0, 2^62)`; a non-int param is a root of the def-use trace, and an element, a dereference, a call result and a global read through the heap pseudo-variable; a body with a closure, a nested-routine call, a declined statement or an unsafe cast keeps the whole-program ban. Verdicts unchanged; more params promote on checks-off builds. No key bytes change.
## - RFC-0016 W-41g (631->632, renumbered from 654 at landing): `fmt`'s string alignment pads by `alignString`'s count read exactly over every byte string (`runeLen` where `validateUtf8` holds, a regular language, else the byte length; the rune offsets unrolled up to the width, `alignLen:<w>`), and a precision of at most 64 keeps the bytes before rune `p` (`runeCut:<p>`, the same offsets). Verdicts change: a byte above 0x7f in an aligned or cut string was a tainted fresh count (never `sxUnsat`, SAT replay-gated) and is now exact; `fmt"{s:>5.2}" == "   abc"` was `sxUnknown` and is `sxUnsat`. No key bytes change.
## - RFC-0016 W-41h (632->633, renumbered from 656 at landing): a query naming a string / seq with no leaf to cap (each pinned to a literal, or none) runs its uncapped check under `seqQueryRLimit` too (it ran under `queryRLimit` alone, past 900 s), and a string a root pins to a literal is read as that literal where `catLitCmp` then reads a comparison (`foldLiteralStrings`). Verdicts change: `fmt"{x}:{y}" == s and s == "1234567890:-5"` ran past the 900 s bound and is `sxSat`; such an undecided query is `sxUnknown` at `seqQueryRLimit`. No key bytes change.
## - RFC-0016 W-36e (633->634, renumbered from 657 at landing): `cmp(a, b)` over strings read as a value is `a.len - b.len` on the path where the shorter string is a prefix of the longer (`memcmp` over the shorter length is 0 exactly there, strmantle.nim `cmpStrings`), and declines by `system.cmp/string` (halting) on the other path alone; a string `cmp` that is the whole result of a comparator lambda handed straight to `algorithm.sort`/`sorted` is its sign (`isSorted` is noted too but has no stdlib row), -1, 0 or 1 (every caller reads only the sign, `signCmpNodes`); an `int` param named in a slice-assignment bound is allocated as a width-stamped, range-bounded Int (`collectSliceBoundParams`, ADR-0027's lift for that shape). Verdicts change: each was `sxUnknown` (`feUnsupportedOp` or the bit-vector bound) and is exact. No key bytes change.
## - RFC-0016 HRV-09b (634->635, renumbered from 658 at landing): a `map`/`filter` closure that reaches the heap (`t:`) or calls a proc value (`*`) is unrolled over a seq of unknown length as a pure one is, its exit heap
##   guarded per element (`ite(index < len, exit, before)`, `applyClosureGuarded`); a body that havocs a heap epoch declines `ceUnsupportedHof`. A concrete length past `seqInlineThreshold` takes the
##   same unroll with an always-true overflow (the budget deposit `beBudgetExhaustedUnmodelled`, SAT replay-gated) instead of the axiom path. Verdicts change: those shapes, `sxUnknown` `ceUnsupportedHof` before. No key bytes change.
## - RFC-0016 HRV-81c (635->636, renumbered from 659 at landing): `for c in s` / `for i, c in s` over a string is system's byte iterator, the index loop over the length read once with the seq iterator's length assert (`AssertionDefect` when the body changes the length), under the loop budget; a `varargs[T]` (and `varargs[T, conv]`) formal is the `seq[T]` an `openArray[T]` is held as, and a call's argument array, a seq or an array passed whole, or `[]`, is its actual. `seByteIterUnsupported` lost its only producer and leaves `SymexErrorKind` (ordinals after it shift). Verdicts change: each was `sxUnknown` (`seByteIterUnsupported`, `feUnsupportedParamType`, `feUnsupportedStmtKind`) and is exact or a budget `sxUnknown`; `f()` of a varargs routine was a compile error and is exact.
## - RFC-0016 HRV-79c (636->637, renumbered from 660 at landing): a closure built inside a closure's body is built over its builder's env cell for a capture the builder captured (`closureCells`, `registerCapCell`
##   reuses the frame's cell), an env cell the body makes for one of its own locals is carried back to the caller, and a closure-returning closure's value is the closure every
##   value exit builds (exits returning different closures decline `ceUnsupportedHof`). A callee's `var` formal whose actual is a whole by-reference capture is kept in the
##   capture's env cell (`capCells`, `capVarBound`), so a closure the callee runs reads and writes the formal. Verdicts change: those shapes, `sxUnknown`
##   `ceCaptureByRefUnmodelled` / `ceUnsupportedHof` before. No key bytes change.
## - RFC-0016 HRV-81d (637->638, renumbered from 661 at landing): a `HashSet[float]` / `HashSet[float32]` is backed (`isBackedSetElemTy`), its members held in the float `Table` key's cell
##   (`floatKeyCell`: `-0.0` folded onto `0.0`, as `hash(x + 0.0)` and `==` make them one member). A NaN is never `==` to a member: `incl` of a NaN adds an entry
##   no lookup reaches (the size grows, the member array is unchanged), and `contains`/`excl` of a NaN find nothing (`tabKeyNaN`). A free one renders from its
##   cells' IEEE bits (`witnessIntAs`); a `Table` value of one is backed too. Verdicts change: each was `sxUnknown` `seUnsupportedSetCharInterop`. No key bytes change.
## - RFC-0016 PRC-52g (638->639, renumbered from 662 at landing): a lambda that captures, passed for a proc-typed formal returning `var T`, specialises the callee to it (`procActualBinds`, key
##   `#procarg:<formal>=lambda@<site>`; a generic callee's formal of a type parameter too, on c and cpp, its body substituted once monomorphised): the callee reaches
##   the lambda's captures by the caller's names, as a nested routine does (`ProcSig.captures`), and the closure is not built at the call. A captured variable an
##   index of the returned path reads is bound at the call (`closureIndexCaptures`). Verdicts change: those shapes, `sxUnknown` `feUnsupportedOp` /
##   `ceCaptureByRefUnmodelled` before. Key bytes change only for the callees now specialised (their `#procarg:` key and `cap=[...]`).
## - RFC-0016 INT-27b (639->640, renumbered from 663 at landing): under `--panics:on` a replay child also observes a Defect through `onUnhandledException` (`replayPanicReport`), which Nim calls after `unhandledExceptionHook` on the panic path, so a SUT that writes `unhandledExceptionHook` while it runs no longer displaces the replay's classification: its Defect claim is classified by the name the report ends with (`unhandledReportName`, `replayReachedByName`) and can be `rsConfirmed`. Replay status changes on panics builds only (a stored claim from 638 would keep `rsUnconfirmed`); no key bytes change.
## - RFC-0016 HRV-13b (640->641, renumbered from 645 at landing): `getCurrentExceptionMsg()` where the walk does not hold the raised
##   message reads a free string (`feExnMsgUnheld`, `dcFreshSymbol`), no longer `""`; `e.msg` of a
##   handler's `as e` reads the same message. No key bytes change.
## - RFC-0016 HRV-79d (641->642, renumbered from 665 at landing): a call through a proc value as the whole operand of `x op= y` is hoisted ahead of the read of `x` (`augRhsAppliesProcValue`),
##   as Nim evaluates the operand first (probed, c and cpp); a nested routine called directly keeps a capture the calling frame holds in an env cell in that cell,
##   and the calling frame adopts a cell the callee made for a closure over one of its captures, so the closure and the caller's variable are one location.
##   Verdicts change: `x += g()` with `g` writing `x` (`sxUnknown` `ceCaptureByRefUnmodelled` before), and a closure built by a nested routine over an
##   enclosing local (a false `sxSat`/`sxUnsat` before). Key bytes change only where an `op=` operand is a closure call (one more `let`).
## - RFC-0016 HRV-09c (642->643, renumbered from 664 at landing): `map` / `filter` with a pure closure body over a seq of any length (symbolic, or concrete past `seqInlineThreshold`) is modelled
##   without an unroll (`lowerHofSymbolic`): the body is descended once over `xs[i]` at a free index and its value exits fold to one term; a `map` result array is
##   the lambda `lambda i. body(xs[i])`, a `filter` the recursive count `cnt(n)` with element `k` at `nth(k, 0)` (`Z3_add_rec_def`). A body that raises, writes a
##   capture or the heap, or descends a closure keeps the bounded unroll. A captured closure value contributes no funcSym domain sort (`buildClosure`), so a body
##   calling it is exact. Verdicts change: those shapes, `sxUnknown` `beBudgetExhaustedUnmodelled` / `seUnsupportedCompoundSortLeaf` before. No key bytes change.
## - RFC-0016 HRV-09d (643->644, renumbered from 668 at landing): a closure body's descent no longer leaves its own path as the caller's (`currentCallerPc`, taint, undefined
##   restored in `applyClosureGround`): a second closure call in one expression is solved under the caller's pc, and a pure `map`/`filter` body's raise
##   dead only under the caller's bound (`x mod 10 + c`) refutes. A `map`/`filter` body that raises (and writes nothing) is exact past the bound: each
##   raise forks at a fresh first raising index `k` (`none(k)`, a recursive "no application below `k` raises"), the continuation holds `none(len)`.
##   Verdicts change: those shapes, `sxUnknown` `beBudgetExhaustedUnmodelled` before (and a target in a second closure body). No key bytes change.
## - RFC-0016 HRV-79e (644->645, renumbered from 666 at landing): a `var`-returning call as a closure call's `var` actual (`h(f(), g)`, `h` a closure) is the location it names
##   (`closureCallIR`, as `resolveVarActuals`); a `var` actual the calling frame keeps in a capture's env cell is that cell in the closure's body
##   (`capCellVarActuals`, `cellLocalOf`), so the closures the body applies and its formal are one location. A closure-returning closure whose
##   value exits build different closures returns a guarded choice (`choiceClosure`), which the statement receiving it forks on, one closure per
##   arm under its exits' conditions (`settleClosureChoices`). Verdicts change: those shapes, `sxUnknown` `ceCaptureByRefUnmodelled` /
##   `ceUnsupportedHof` before. Key bytes change only where a closure call's `var` actual is a `var`-returning call.
## - RFC-0016 HRV-81e (645->646, renumbered from 667 at landing): a `HashSet` of a tuple or object of scalar leaves (int, bool, char, enum, float) is backed when a probe in the caller's scope shows its `==` and `hash` are the
##   stdlib's (`recStdEq`, `symexSetEqProbe`): a member is held at the concatenation of its leaves' cells (`setRecordKey`), a float leaf's `-0.0` folded and any NaN leaf never found. Verdicts change:
##   each was `sxUnknown` `seUnsupportedSetCharInterop`. Key bytes change only for a probed record element's type (`:stdeq`).
## - RFC-0016 HRV-73b (646->647, renumbered from 669 at landing): `toHex`/`toBin`/`toOct` read the operand as the native 64-bit value (sign extended when signed): a signed operand past its width, more than 64
##   digits (a constant pad past the 64 bits: '0', or 'F' for a negative signed `toHex`) and a symbolic `len` (bound, `RangeDefect` below 1 when converted to
##   `Positive`, a suffix of the digits or a fresh pad in `0*`/`F*`) lower. The strOp gains `:<s|u><width>` and `*` for a symbolic len, so key bytes change for every
##   radix call. Verdicts change: those shapes, `sxUnknown` `seUnsupportedStringOp` before.
## - RFC-0016 HRV-85b (647->648, renumbered from 671 at landing): a `seq[Table[K, V]]` (a plain, backed `Table` element) is held leaf-split as a seq of seqs is (`isTreeSeqElemTy`): its zero is the empty seq, so a `new` field of one is no longer `heNewFieldZeroUnsupported`, and `len`, `add`, an indexed read, an indexed Table store, `pop`, `setLen`, `newSeq` and `for` decide. A seq-of-Table parameter keeps its decline (no witness reader). Key bytes change for such a seq type.
## - RFC-0016 HRV-09e (648->649, renumbered from 670 at landing): a `map`/`filter` body that calls a named proc past `seqInlineThreshold` (a raise, a second return) is exact: the callee's result constant `<ret>_c<N>` and its `c == value` equation are eliminated from the arms and exit facts. A `filter` over a free length carries definitional lemmas of its kept count (prefix refutations decide). An opaque call in a body applied at a certain index (a concrete length past the bound) no longer declines `ceUnsupportedHof`. Verdicts change: those shapes, `sxUnknown` before, are decided.
##   Key bytes change only for a program holding such a `map`/`filter` (the axiom set of a `filter` grows).
## - RFC-0016 W-41h (649->650, renumbered from 672 at landing): `fmt` of a float with type `f` or `F` and a precision up to 12 (`{x:.2f}`, `{x:f}`, `{x:08.3F}`) is exact for a magnitude below `2^k` (`k = 62 - bits(10^p)`): the digits are `N = round_half_even(|x| * 10^p)`
##   computed in bit-vector arithmetic from the IEEE fields, split `Q = N div 10^p`, `R = N mod 10^p` (`strOp` `$fscaled:<p>:q|r`), with the specials, the sign of a negative value that rounds to zero, the `#` point at `p = 0`, the
##   zero pad's sign column and `alignString` as strformat lays them. Verdicts change: those shapes declined by `strformat.formatValue/specifier`. Key bytes change only for a `fmt` of a float with a specifier.
## - RFC-0016 HRV-79f (650->651, renumbered from 674 at landing): a local no closure names and nothing takes the address of (`neverCaptured`) is not reached by a proc value the body calls, so `h(m, g)` with `h` calling a proc value is exact (`l:` touch tag); a closure-returning closure whose exits return tuples holding closures is a guarded choice per differing closure slot (`closureComp`) with the other leaves merged by the exits' conditions. Verdicts change: those shapes, `sxUnknown` before, are decided.
## - RFC-0016 HRV-85b-fix (651->652, renumbered from 673 at landing): a `seq[Table[K, V]]` has a witness reader (`seqWitnessReader` is `swrTree` for it; `readSeqAs` reads a `Table` element as a cell), so a parameter of one, or an object holding one, renders and decides; the parameter declined (`feUnsupportedWitnessType`) and an object holding one demoted whole. Key bytes change for such a seq type.
## - RFC-0016 INT-144 (652->653, renumbered from 675 at landing): the `$` of an 8- or 16-bit value renders its decimal digits as a term of the value alone (`bitRadixDigits` in radix 10, a `bvudiv`/`bvurem` per digit), not fresh digit variables tied by a path fact (W-41e), so the walker's term is determined by the value; a 32/64-bit extension of an 8- or 16-bit value (`$int(a)`, `a: int8`) renders as that value (`narrowRenderKind`, the kind `registerIntRender` records), the same term. Verdicts do not change by design; key bytes change for every `$` of an 8- or 16-bit value or an extension of one.
## - RFC-0016 HRV-85c (653->654, renumbered from 676 at landing): a `seq[HashSet[T]]` (a backed `HashSet` element) is held leaf-split as a seq of Tables is (`isTreeSeqElemTy`): its zero is the empty seq, so a `new` field of one is no longer `heNewFieldZeroUnsupported`, and `len`, `add`, an indexed read, `incl` through an index, `pop`, `setLen`, `newSeq` and `for` decide; a parameter of one, or an object holding one, has a witness reader (`readSeqAs`, `readCellSet`). An unbounded set's size fact no longer asks `mkInt` for a domain past `cint` (a `RangeDefect` internal fault at the first such read). Key bytes change for such a seq type. `seq[OrderedTable]` stays unbacked (its insertion order is no cell leaf).
## - RFC-0016 HRV-79g (654->655, renumbered from 677 at landing): a closure callee that also captures its `var` actual by name keeps the formal and the capture as two names of one env cell (`closureHoldsCell`; `reconcileCells` makes every name of a shared cell take the side that wrote), so `h(f())` with `h` capturing `l` is exact; a proc-typed call actual of a closure call is bound to a temporary in the argument's own statements (`parseOrderedArgs` `bindProcCalls`), so a guarded closure choice settles before the callee applies it. Verdicts change: those shapes, `sxUnknown` (`ceCaptureByRefUnmodelled`, `ceUnsupportedHof`) before, are decided.
## - RFC-0016 W-41i (655->656, renumbered from 679 at landing): `fmt` of a float with type `e` / `E`, `g` / `G` or none (a bare width) is exact for zero and for `2^-100 <= |x| < 2^63` (`fmtSciRound`: the decimal exponent from the binade, `N = round_half_even(|x| * 10^(p - E))` in bit-vector arithmetic, strOps `$fsci:<p>:q|r|x|s` and `$fgen:<P>:<strip>:<letter>`, glibc's `1.e+03` carry modelled); a nonzero value outside that window declines by name, and a precision above 32 raises `RangeDefect`. Verdicts change: `fmt"{x:e}"`, `fmt"{x:g}"` and `fmt"{x:8}"` were declines and decide; `{x:E}` prints an upper-case exponent letter. No key bytes change for any other construct.
## - RFC-0016 HRV-81f (656->657, renumbered from 680 at landing): a `HashSet` of a `distinct` over a builtin scalar whose `==`/`hash` are borrowed (the probe accepts a `{.borrow.}` routine whose first parameter is such a distinct), and of a nested tuple or object (the leaves flattened, a `distinct` ejected, at any depth), is backed (`setLeafTys`, `setLeafVals`), at the leaf-split key of HRV-81e. A user `==`/`hash` on the distinct, a borrow from an enum or a distinct base, a seq and a ref still decline by name. Key bytes change for such a set (`:stdeq` on the distinct).
## - RFC-0016 HRV-79h (657->658, renumbered from 681 at landing): a closure applied away from the frame that built it carries its write to an env cell the calling frame keeps under names of its own to those names (`applyClosureGround`, `frameNamesOf`), so `h(g)` with `g` writing its capture is exact; a statement whose last effect is the store of a captured local keeps the stored value over a cell write its right-hand side made (`reconcileCells`, `lastWriteTo`), so `n = h(g)` and `n = g()` are exact; a proc-typed call actual of a closure call with `var` formals is bound to a temporary (`closureCallIR`). Verdicts change: those shapes, `sxUnknown` (`ceCaptureByRefUnmodelled`, `ceUnsupportedHof`) before, are decided.
## - RFC-0016 HRV-07c (658->659, renumbered from 683 at landing): a symbolic-discriminator variant constructor past `maxVariantConstructorForks` is built ONCE, the discriminator symbolic and every arm carrying the fields it would have as the active one, rather than declined (`beBudgetExhaustedUnmodelled`): the single-case walker arm holds the path to the tag set (one disjunction, `walkVariantConstructSymArm`), the multi-case one (`mvMergedCtor`, `iekMultiVariantLit.mvlAxisDiscs`) also takes a nested `case` part and an `else` arm over a range discriminator (was `feUnsupportedExprKind`); `ckVariantForks` is retired (nothing cuts there). Verdicts change: each was `sxUnknown` and is exact. Key bytes change for a multi-case constructor with a symbolic discriminator (`?` axis keys).
## - RFC-0016 HRV-73c (659->660, renumbered from 682 at landing): a symbolic radix `len` typed int8/16/32 or uint8/16/32 is widened to `int` and lowers like an `int` one; the pad of a symbolic `len` is `substr` of a 256-byte constant run (a pure term; no fresh string with path facts), so a pad byte refutes; a symbolic `len` above `maxRadixSymLen` (272) declines on its path and a literal one above `maxRadixLen` (4112) by name. Verdicts change: those other-width lens were declines and decide; a pad-byte refutation was sxUnknown and is sxUnsat. Key bytes change for those radix calls.
## - RFC-0016 HRV-09f (660->661, renumbered from 685 at landing): a `map` past `seqInlineThreshold` (or over a free length) whose result is a string, tuple, object or seq is modelled by the one symbolic descent (per-leaf lambdas) instead of the bounded unroll: the descent's own structured result `__closureRet.structured#<N>` is no longer read as a degrade placeholder. Verdicts change: those shapes, `sxUnknown` (`beBudgetExhaustedUnmodelled`) before, are decided.
## - RFC-0016 HRV-85d (661->662, renumbered from 684 at landing): a `seq[OrderedTable[K, V]]` (a backed `OrderedTable` element, `ordTabSeqCellTy`) is held leaf-split as a seq of Tables is, with two more leaves per element, the insertion-order stamp array and the counter; an element stored with an unknown order writes the counter -1. An element read back carries its order gated on the counter (`tabOrdGated`): a `for` over it forks, a counter >= 0 the stamp-ordered exact iteration (each visited stamp also below the counter), -1 the free replay-gated one (`feTableIterOrder`). A witness renders an order-known table's keys in model stamp order and `readCellOrderedTable` inserts them in that order, so a parameter's element carries its order. Its zero is the empty seq, so a `new` field of one is no longer `heNewFieldZeroUnsupported`. Verdicts change: `seq[OrderedTable]` shapes, `seNestedSeqUnsupported` / `heNewFieldZeroUnsupported` before, decide. Key bytes change for such a seq type.
## - RFC-0016 HRV-07d (662->663, renumbered from 690 at landing): a single-case variant constructor with a symbolic discriminator that names an arm field, under a `case` proving its branch (`V(kind: k, ax: x)` inside `case k of aX:`), forks per tag of the narrowed set into the literal constructor (was `feUnsupportedExprKind`). Verdicts change: those shapes are exact. No key bytes change for a shape that built before (the IR is the literal and `if` the multi-case fork emits).
## - RFC-0016 HRV-79i (663->664, renumbered from 692 at landing): an element store `s[i] = v` into a captured seq whose value applies a closure that wrote only elements of that seq stores into the seq the call left (the call, then the store, as Nim does); a closure that changed the length or replaced the seq declines by name (`ceCaptureByRefUnmodelled`). Verdicts change: those shapes, `sxUnknown` (`ceCaptureByRefUnmodelled`) before, are decided or decline with the cause.
## - RFC-0016 W-36f (664->665, renumbered from 686 at landing): `strutils.formatFloat` / `formatBiggestFloat` are lowered by name onto W-41i's float text (`formatFloatText`: `%#.*g|f|e` at a precision of 0 or more, `%g|f|e` at -1, `decimalSep` for the point); exact inside the W-41i windows, a precision up to 16 (`fmtFloatPrecCap` raised from 12; `fmtScaledRound`/`fmtSciRound` take 128/192-bit working widths above 12), elsewhere a decline by `strutils.formatFloat/window`. A NaN's text (`formatFloat` and `fmt`) is `nan` or `-nan` by a fresh choice (`$fnan`, `feUnsupportedOpHavoc`): the IEEE theory holds no NaN sign, and `fmt"{x:.2f}" == "-nan"` was a wrong sxUnsat. `algorithm.isSorted` has a walked row (it was `feUnadmitted`). Verdicts change: formatFloat calls and isSorted were declines and decide; a `-nan` text is no longer refuted; `{x:.13f}` to `{x:.16f}` decide. Key bytes change for fmt of a float (the NaN arm) and for those calls.
## - RFC-0016 static audit gates A (665->666, renumbered from 693 at landing): two routine-kind gates that lacked a kind are routed through the sanctioned helpers. `charFormalReadOnly` gated on `nskProc` and so never analysed a `func` callee: a `func` taking a `var char`/`ptr char` it only reads is now exact (a string still on a literal buffer was declined `may be a literal's`). `gateValueOf` walked only proc/func/method/converter symbols and so never an iterator body: an `of` test against a descendant inside an iterator the entry runs now gates its hierarchy (the tag fields were absent, so `b of D` read false on a sliced copy). The nested-routine scan boundaries of `charFormalReadOnly`/`neverCaptured` now also stop at a nested template or macro (conservative). Verdicts change: those shapes, declined or false-unsat before, decide. Key bytes change for programs with such a `func` callee or an `of` test inside an iterator.
## - RFC-0016 HRV-86b (666->667, renumbered from 687 at landing): `succ` / `pred` / `inc` / `dec` of a `bool` step its ordinal 0 / 1 (`OverflowDefect` outside it); `succ` / `pred` of a range over `char` or an enum narrows to the base type exactly; `inc` / `dec` / `+=` / `-=` of a range over an unsigned base is the unchecked unsigned sum (it wraps modulo 2^width and may leave the range, as native); an integer literal inside a ranged field's or array element's range is stored. Verdicts change: those were declines and decide. Key bytes change for those shapes.
## - RFC-0016 W-19d (667->668, renumbered from 694 at landing): an iterator instance first compiled by another module of the program is no longer assumed to have this module's `assert` state: a user module anywhere in the import graph that may compile `assert` out (`assertions: off`) makes `mitems`, `mpairs`, `pairs` and Table iterators over a changed container decline (`feCheckOption`) instead of a false trusted `sxRaised` (`AssertionDefect`). Verdicts change: a trusted raise becomes a decline. No key bytes change.
## - RFC-0016 HRV-79j (668->669, renumbered from 695 at landing): an element store whose value applies a closure that shrinks the captured seq (`setLen` down, `pop`, `delete`) stores into the retained buffer (no defect, the bounds check read the entry length) and one that replaces it with a seq no longer than the entry stores into the new buffer at an index inside it; growth, a longer reassignment, a replaced seq stored past its length and a shrunk non-scalar seq decline by name. Verdicts change: those were declines and decide. No key bytes change.
## - RFC-0016 W-40f (669->670, renumbered from 696 at landing): a closure iterator value whose yields sit only under statement lists, `while`s, `if`s and `block`s is a RESUMABLE body, not a replay: its locals are cells and each call resumes at the yield the last call left (`state`), its formals rebound by every call and its effects run once, so a call whose arguments differ from the first call's (was `different arguments`, declined) and an impure iterator (a global written or read between calls; was declined by `replayScan`) are exact; a pure body of another shape (a yield under a `for`) still replays. Verdicts change: those shapes were declines and decide. Key bytes change for every closure iterator value call (the expansion is the resumable form).
## - RFC-0016 integration audit fixes (670->671): HRV-07d's procedure-array nested-use scan routes through `nestedRoutineScanBoundary`, so a nested template or macro that names the array now declines (it was not a scan boundary before); the bare routine-kind gate routes through `resolveRoutineImpl` (behaviour-identical). Verdicts change only for that nested template/macro shape (exact -> decline, conservative). No key bytes change.
## - RFC-0016 SND-19 (671->672, renumbered from 691 at landing): the sign bit of a NaN is a fresh boolean choice (`feUnsupportedOpHavoc`, `__nanSign`), tainted only on the NaN fork of the path (the W-41c taint sink; the not-NaN fork stays clean and exact): `math.signbit` and the sign `math.copySign` reads are `ite(isNaN(x), choice, isNegative(x))`, since the IEEE theory has one NaN with no sign and `isNegative` is false on it, while x86-64 makes `0.0 / 0.0`, `inf - inf`, `0 * inf` and `sqrt(-1)` negative NaNs. Verdicts change: `signbit(x / y)` at `x = y = 0.0` and `copySign(1.0, x / y)` were a false `sxUnsat` and are `sxSat` (replayed natively); every non-NaN sign is unchanged. Key bytes do not change.
## - RFC-0016 W-40g (672->673, renumbered from 698 at landing): the route proof routes a closure iterator type as it routes a closure proc type (`routeType` had no `nnkIteratorTy` arm, so any iterator-typed value opened every global: `feGlobalRouteUnproved`): a value held in a local, a parameter or a field is routed by what the scan reads of the iterator it names, one reached through a global or a `ref` opens. An impure closure iterator value (a global read) is exact. Verdicts change: those shapes, `sxUnknown` -> exact.
## - RFC-0016 PRC-42h rest (673->674, renumbered from 700 at landing): `$` and `==` of an OrderedTable of int or string keys and values are modelled: the walk of the keys in the table's order (`mkTabKeysStmt`: stamp order for a local, exact; the free, replay-gated order for an unknown-order table), `{:}` when empty, `{k: v, ...}` otherwise; `==` is equal length then keys and values pairwise in step (insertion order is part of Nim's `==`). Verdicts change: a refutation over a local table's `$` or `==` was `sxUnknown` or declined and is exact. Key bytes do not change.
## - RFC-0016 W-41j (674->675, renumbered from 699 at landing): `fmt` of a float with type `f` (and `formatFloat` at `ffDecimal`) is exact at every magnitude and a precision 0 to 32. `|x| < 2^53` past the 64-bit `N` (`|x| * 10^p >= 2^62`, or a precision above 16) is a wide `N` (`$fscaledw`: 128 bits to precision 16, 192 above) split `Q`, `R` and rendered at any width (`fmtBvDecimal`); `|x| >= 2^53` is an integer, the digits of the 1024-bit `m << e` (`$fint`), then the point and `p` zeros, so a refutation over an unconstrained float is no longer withheld. `e` and `g` keep precision 16 and the window `[2^-100, 2^63)`. Key bytes change for every `f` format of a float.
## - RFC-0016 W-36g (675->676, renumbered from 702 at landing): a comparator lambda handed to `algorithm.sort`/`sorted`/`isSorted` in a ONE-STATEMENT routine body was never noted as sign-only (`noteSortComparators` ran only over statement-list items, and a typed one-statement body is the statement itself), so `if isSorted(a, proc (p, q: string): int = cmp(p, q)): ..` declined `system.cmp/string`; it is read by its sign now. A slice-assignment bound that is a `let` local over `+`/`-`/`*` of literals, entry `int` params and such locals is followed to its params (`collectSliceBoundParams`), which are allocated as Int (ADR-0027's lift). Verdicts change: each was `sxUnknown` and is exact. No key bytes change.
## - RFC-0016 HRV-79k (676->677, renumbered from 701 at landing): an element store `s[i] = g()` beside a closure that calls `delete` (the order-keeping removal) on the captured seq is exact: the shifted arrays are recorded (`shiftRecs`) against the value they shifted and classified as the entry buffer shrunk, so the store at an index at or past the new length lands in the retained buffer instead of declining `past the new length` (`ceCaptureByRefUnmodelled`). Verdicts change: those shapes, `sxUnknown` -> exact.
## - RFC-0016 HRV-81g (677->678, renumbered from 703 at landing): `toHashSet` of an array literal, an array of at most 64 elements or a seq is the fold of `incl` over its elements (`parseToHashSet`); a `HashSet` of a `distinct` borrowing `==`/`hash` from an enum, range, tuple or distinct base is backed when the probe also finds the base's own `==`/`hash` to be the stdlib's. Verdicts change: those shapes, declined, are decided. Key bytes do not change.
## - RFC-0016 HRV-79l (678->679, renumbered from 704 at landing; `shiftRecs` of HRV-79k joins the reset): the element-store capture records (`replacedLens`, `elemOnlyWrites`, `shrinkRecs`, `pendingShrink`, `capAssigned`, `elemOnlyArmDepth`) are reset at the start of every run (`resetElemStoreState`), not only at thread exit. A run that declined an element store through `classifyCapture`'s `cmReplaced` left a `Z3Int` of its own context in `replacedLens`, and the next run in the process died inside Z3 (SIGSEGV, no verdict); it returns the same decline now. Verdicts change: a process death is a named `sxUnknown` (`ceCaptureByRefUnmodelled`). No key bytes change.
## - RFC-0016 W-36h (679->680, renumbered from 706 at landing): a slice bound (`s[a .. b]` read or assigned, string or seq) that lowers as a bit-vector (a `var` local, a field, a call result: ADR-0027 lifts only entry params and `let` locals over them to Int) is its signed Int view `sbv2int` (an unsigned one below 64 bits its unsigned view; a `uint`/`uint64` bound keeps the decline), the bridge a `toOpenArray` view's bound already took (RFC-0005 S8bu, `bvIntInverseFacts`, `isIntBridgeableBound`); it declined (`iekStrSubstr`/`iekSeqSlice: slice bound lowered ...`). `formatFloat`/`formatBiggestFloat` whose format or precision is a variable is the case split over the variable's literal values (three formats; precisions -1 to 32, any other value declining `strutils.formatFloat/window` on its own branch), each branch the literal call's text; it declined (`not a literal`). Verdicts change: each was `sxUnknown` and is exact. No key bytes change.
## - RFC-0016 HRV-09g (680->681, renumbered from 707 at landing): a closure returning a `ref` binds its result (`symValFromRawAst`'s `itRef` arm), a fresh cell per call; a `map` to a `ref` past the bound or over a free length lifts the body's allocations to per-index address families (`lowerHofSymbolic`, `liftAlloc`: `A_j(i)` with `inv`/`tag` lemmas at the terms a query names, `isNew` in the live refs so a later `new` stays off them); a free-length `map` whose body makes an opaque call is guarded per element instead of declining `ceUnsupportedHof`. Verdicts change; key bytes do not.
## - RFC-0016 W-36i (681->682, renumbered from 708 at landing): `algorithm.isSorted` and `sort`/`sorted` over a seq of an integer kind or `bool` by `system.cmp` (a literal order, or a lambda whose whole result is `cmp(x, y)`/`cmp(y, x)`) are modelled at any length (`lowerHofOrder`, IR `iekHofCall` with the ops `isSorted`, `sorted` and their `Desc` forms, no closure), not walked: `isSorted(s)` is the recursive `ok(len)` over the adjacent pairs with a skolem witness for its negation, `sorted(s)` is `r[i] = s[find(i, 0)]` over the stable rank; sortedness and the rank bijection are asserted at the index terms each query names (`HofFilterInst.pairs`). A symbolic length met the loop unwind bound (`beBudgetExhausted`) on both a proof and a witness. Verdicts change: those were `sxUnknown` and are exact. Key bytes change for programs calling them (the IR is the op, not the walked call).
## - RFC-0016 PRC-NESTVAR-f (W-71f items 5, 7, 8; 682->683, renumbered from 705 at landing): an out-of-arm write (fieldChecks:off) whose bytes cover an ACTIVE nested discriminator is exact: the discriminator is its bytes after the write and the arm they select is read from the image (`multiFieldStore` over `discFromImage`/`axisFromImage`), the side where the bytes are no value of it declined on its own path (feUnsupportedOp); a move of an axis no longer taints the path that reads no unwritten byte (the read, `==` or `$` that observes one taints instead); an Int-sorted constant the walk minted (a `find` result) enters the image as its own stamped bit-vector (`computedIntBits`), not `int2bv`; and an out-of-arm write keeps the image (the store's image step ran for every later axis too and dropped it). cpp: an out-of-branch ref store over a nested `case` part, stored as if disjoint (a false sxUnsat), is declined (`multiRefNestedCoverDecline`). Verdicts change: those shapes, `sxUnknown` or tainted before, are exact.
## - RFC-0016 HRV-07e (683->684, renumbered from 710 at landing): a call through an array of routines one element of which is an inline lambda is dispatched (`procArrayLambdaElem`: the arm calls the lambda as written, under `procArrayClosureElem`'s frame conditions); a single-case constructor with a symbolic discriminator naming an arm field, under a `case` narrowing it to more tags than `maxVariantConstructorForks`, is one `iekVariantLit` over the symbolic discriminator (`vlDiscExpr`, `vlTagSet`: every tag's slots the one field values, the c byte image laid per tag) instead of a decline. Verdicts change: each was `sxUnknown` (`feUnsupportedOp`, `feUnsupportedExprKind`) and is exact. Key bytes change for a variant literal with a symbolic discriminator (`;?<disc>{<tags>}`).
## - RFC-0016 W-40h (684->685, renumbered from 709 at landing): a closure iterator value held by an object that is copied (`let m2 = m`, `m2 = m`), passed by value to a user routine (`iterEscapeCall`: each field's state keyed `<formal>.<field>`) or whose field is aliased (`let d = m.it`) shares the one state (a copied closure shares its environment); a field or a `var` given a fresh iterator is a fresh state and given a bound value is that value's, where the assignment is a statement of the list that declares the target (`iterRebind`, `iterRebindDominates`), else a named decline; a `var` binding is bound (was a decline); a value captured by a nested routine reaches its binder's shared state (`iterSpecHere` carries it); an iterator declared inside the routine that binds it is held as a value (its expansion reads the routine's locals); a yield under a counting `for` whose bound is computed resumes (the bound is a cell copied once, `rbBoundComputed`). Verdicts change: those shapes were declines and decide. Key bytes change for a nested routine that captures an iterator value (its `#iterarg:` specialisation) and for a resumable body with a computed bound (one more cell).
## - RFC-0016 W-27b (685->686, renumbered from 711 at landing): a `{.borrow.}` of an unsigned operator (`+%` .. `<=%`) on a `distinct` of `int` .. `int64` is system's operator on the base: `iekBorrowOp.borrowUnsigned` (the base's width) reads both operands as unsigned at that width and an arithmetic result back as the signed base before the re-box (wrapping, no `OverflowDefect`; `/%`, `%%` by zero halt `ubUnsignedDivZero`); W-27 declined it (`feUnsupportedOp`). A prefix `..b` over an `int` is the `HSlice` `(0, b)`, and an index that is an `HSlice[int, int]` value (a `let` holding a slice, a prefix `..b`) is the slice of its fields (`hsliceIndexBounds`), seq and string; both declined. A `char` or unsigned-literal variant tag is its ordinal (`tagOrdOf`; the object was `__unsupported`); an unranged 8- or 16-bit discriminator with an `else:` arm admits its whole window (`discDomainOf`; it admitted only the `of` literals, a false `sxUnsat` on an else-covered value of a `uint8` discriminator labelled `of 1:`); an unsigned non-enum discriminator promoted to Int is width-stamped, so arithmetic on it wraps (a false `sxUnsat` on `r.k + 1 == 0` at 255); a non-enum discriminator's witness is built from the case selector's `let` on every arm. Verdicts change; the borrow key gains `u<width>;` for an unsigned borrow only (no other key bytes change).
## - RFC-0016 W-19e (686->687, renumbered from 712 at landing): a stdlib routine's `assert` the walker models (the length assert of a seq, string or Table iterator, CountTable `[]=` of a negative count, `largest`/`smallest` of an empty one) is read off the instance the typed call or `for` names (`dsl_parser.instanceAssert`): its body holds the expanded `failedAssertImpl` for the definition's assert line or not, whichever module, user or stdlib, first instantiated it. With it the raise; without it a seq or string iterator walks on to its entry length and each `yield a[i]` checks the index (`mitems`/`mpairs`: `miYield`, the element guarded by the length at its yield, `miYLen`), a Table's or Deque's slot walk declines by name (`feUnsupportedOp`). The program-wide reading (`assertsMaybeOff`, W-19d) answers only an instance that cannot be read. Verdicts change: a shared instance's loop that declined `feCheckOption` (or, under `--assertions:off`, `feUnsupportedOp`) is exact. No key bytes change.
## - RFC-0016 HRV-85e (687->688, renumbered from 716 at landing): an `OrderedTable` a call returns carries the insertion order its exit built (`orderedLike`, `walk_ctx.nim`: the exit's stamps, counter and gate onto `retSym`, through tuple fields and array elements, on the untainted exit binding; a single-exit cache entry stores it), so `let t = f()`, `s.add f()`, `@[f()]` and an insert after the call iterate exactly (they were the free, replay-gated order, `feTableIterOrder`); a callee returning its parameter's table keeps the free order. A mutation of a seq element reached through a field (`b.ys[0][k] = v`, `b.ys[0].del k`, `o.ys[i].add x`; a ref or value root) is the read, the bare arm's IR and the field-chain write-back (`fieldSeqElemTarget`, `dsl_parser.nim`), when neither the lvalue nor an argument calls a routine; it walked the stdlib body (`feUnsupportedExprKind`). Verdicts change; no key bytes change.
## - RFC-0016 HRV-73d (688->689, renumbered from 713 at landing): `toHex(s: string)` is modelled (was declined `toHex_non_int`): the term is the exact `seq.foldl` over `s` of each byte's two upper-case hex digits (`iekRadixFmt` "toHex:bytes"), registered as `s`'s hex rendering, so its length (`2 * len(s)`), a byte at any index (the digit of a nibble of `s[i div 2]`) and its equality with a literal (the literal decoded) or with another rendering (the sources) are restated without the fold, and `len = 2 * len(s)` is asserted in a query that reaches the fold (`hexLenRoots`). Verdicts change: those calls were declines and decide. Key bytes change for programs calling it.
## - RFC-0016 HRV-24c (689->690, renumbered from 717 at landing): the unchecked wrap scan's local intervals are flow-sensitive (`flowIntervals`, `abstraction.nim`: an interval abstract interpreter with branch refinement, widening at a loop head and two narrowing rounds, checked against the local's type), so a loop counter or a self-assigned local has an interval; a lambda, a closure call, a higher-order call and a call to a nested routine are traced through the heap (captures feed it, by-reference captures and `var` actuals are written by it) instead of banning every int param; a walked call writes only its `var` actuals and its captures (`CallShape`), so a local passed by value keeps its interval. Promotion counts change under unchecked builds; no key bytes change.
## - RFC-0016 HRV-21b (690->691, renumbered from 715 at landing): `raise e` of a `var` local written after its declaration raises the type its last write on the path named: each modelled write (`e = newException(T, ..)`, `e = f`, `swap(e, f)`, a declaration) sets an integer tag local, and the raise is a choice over it (`ExnTagPlan`); an address, a call argument, a cast or a use in a nested routine still declines (`eeUnknownExnType`), as does a plan one of whose writes the parse reached without the statement hook (`settleExnTags`). `raise e` of an enclosing handler's `as e` raises the exception that handler caught, held by value in a slot (`ExceptHandler.bindSlot`, `isRaise.raiseSlot`, `WalkFrame.boundExns`): from a nested handler it was `eeUnknownExnType`, and from a `finally` inside the arm it re-raised the in-flight exception (a false verdict: Nim raises `e`). On the C++ backend an outer `as e` dangles once an inner `except` has caught (`raise e` is a SIGSEGV natively), so there a binding whose arm holds a `try` with an `except` declines (`cppCaughtSlot`), which also retires the old innermost re-raise's false verdict for `raise e` after such a `try`. Verdicts change; key bytes change for a handler whose binding is raised and for that raise.
## - RFC-0016 W-27c (691->692, renumbered from 718 at landing): an `HSlice` value with a `BackwardsIndex` bound (`let r = 1 .. ^2`, `.. ^2`, `^3 .. ^1`, `1 ..< ^k`) is built as the two-field object it is, the `BackwardsIndex` carried as itself (it declined `feUnsupportedOp` at the `..`), and an index or a slice assignment by it resolves that bound against the receiver, `len - k` (`hsliceIndexBounds`; it declined `feUnsupportedExprKind`). Every slice bound is resolved by its TYPE (`sliceBoundIR`): a `let b = ^k` read back and the `succ(^k)` the `..<` template writes (a folded `BackwardsIndex` literal when `k` is constant) were read as the index `k`, so `s[1 .. b]` and `s[1 ..< ^1]` sliced the wrong window (a wrong verdict). `succ` / `pred` of a `BackwardsIndex` is its `int`'s checked step (`ordStepBounds`; it declined). Verdicts change; no key bytes change.
## - RFC-0016 W-41k (692->693, renumbered from 714 at landing): `fmt` of a float with type `e` / `E` / `g` / `G` (and `formatFloat` at `ffScientific` / `ffDefault`) is exact at every finite magnitude and a precision 0 to 32: above precision 16 `fmtSciRoundWide` (`N` at 128 bits, the scale `m * 5^j` at 224; `$fsci:<p>:rh|rl` two registered 16-digit halves of the rest; `$fgen` renders `Q` and `R` from 128 bits by halves); from 2^63 `fmtSciRoundHuge` (`$fsciH`/`$fgenH`: the 1024-bit `m << e` by restoring division over the quotient's columns by a table `10^k`); below 2^-100 `fmtSciRoundTiny` (`$fsciT`/`$fgenT`: the normalised significand times `5^j` at 896 bits by shift-and-add). The `a float precision above 16` and the magnitude declines (`at type e`/`at type g`, `at ffScientific`/`at ffDefault`) are gone. Verdicts change: those formats were declines and decide, and a refutation over an unconstrained `e`/`g` float decides. Key bytes change for every `e`/`g` format of a float. The outside circuits lower under what the path proves of the float (`provenFloatTextFacts`, set around the `let` by `provenFloatTextLet`): a pattern the path fixes is a constant (the circuit is ground), else the exponent-field window bounds the `10^k` / `5^j` tables and picks the working width (128 to 1024 bits from 2^63, 384 to 896 below 2^-100); and `g` there has no `f` style (below 2^-100 at all, from 2^63 up to `P = 18`), so its text is the `e` tail as a literal (`eOnly`), which a refutation by a text with no exponent reads without the circuit; verdicts change from sxUnknown to decided (hEDead, tBare, tG), none from decided to another.
## - RFC-0016 HRV-81h (693->694, renumbered from 720 at landing): a `HashSet` of a seq of an integer, `bool` or `string` element that the program builds is backed (`isSeqSetElemTy`): a member is held at one Z3 sequence term (`seqSetKey`: its elements in order, for a length with a structural bound of at most 64), so `incl`, `excl`, `in`, `len` and `==` are exact; a free one, and a probe of an input's unbounded length, still decline. `s == t` of a float element is decided: an `incl` of a NaN marks the canonical NaN cell, and a set marking it is `==` to no set (`setEqZ3`). `toHashSet` of a string and of an array past 64 elements is the `incl` fold (a loop). Verdicts change: each was `sxUnknown` (`seUnsupportedSetCharInterop`, `feUnsupportedOp`). Key bytes change only for a `toHashSet` of a string or of an array past 64 elements (its IR is the fold now).
## - RFC-0016 HRV-09h (694->695, renumbered from 721 at landing): a closure body's value exit tainted `{scSpurious}` alone (an opaque call's havoc, any `dcFreshSymbol` degrade) binds the call's value (`exitValueBinds`), where it was dropped (`ceClosureBodyUncertain`) and the result left free; an explicit return binds only when its last pc conjunct is the return's binding (mentions the occurrence's `funcApp`). The symbolic `map`/`filter` model does not take such a body (`hofArmsFailed`). A `map` with an opaque call within the unroll bound keeps its length, its untainted values and a fresh havoc per element. Every return axiom's guard also holds its exit's defect-survivor facts (`assertArm`): a binding over an unbounded sum (`x + b.v`, a havocked `Int` cell) bound to a `BV` result asserted the sum in range globally, which refuted the body's reachable `OverflowDefect`. Verdicts change; no key bytes change.
## - RFC-0016 HRV-79l (695->696, renumbered from 723 at landing): an element store `s[i] = g()` beside a closure that shifts the captured seq with `delete` and then stores into it (`s[0] = 9`) or shrinks it in place (`setLen` down, `pop`) is exact: `classifyCapture` takes a value over a recorded shift result (`store`s at the same length, or a `shrinkRecs` value over the shifted arrays) as the entry buffer shrunk, so the store lands in the retained buffer (native c and cpp identical). Verdicts change; no key bytes change.
## - RFC-0016 W-36j (696->697, renumbered from 722 at landing): `algorithm.isSorted` over a float is modelled at any length (the adjacent loop with `cmp`'s own `le`, `x == y or x < y`, transitivity asserted only where no NaN can sit), and `isSorted`/`sorted`/`sort` over `int` by a key comparator `cmp(f(x), f(y))` whose `f` is `mod`/`div` by literals other than 0 and -1 (the op carries `;m<lit>`/`;d<lit>`). Verdicts change: those were `sxUnknown` (the loop unwind bound) and are exact. Key bytes change for programs making those calls.
## - RFC-0016 HRV-07f (697->698, renumbered from 724 at landing): a void call through an inline-lambda element of an array of routines is the expression arm's call, its value sunk (it declined `feUnsupportedStmtKind`); a `var` seq of routines may be declared with no initialiser or from `newSeq[T](n)`, resized by `setLen` or the statement `newSeq(fs, n)`: its ids are 1 .. the routine count and 0 is the nil proc value a grown slot holds, and a call through a seq that can hold a nil declines `feUnsupportedOp` on the nil path only (it declined `ceUnsupportedHof`); a dispatch past `maxProcArrayDesugar` routines or `maxProcArrayElems` elements declines `beBudgetExhaustedUnmodelled` (was `feUnsupportedOp` / `ceUnsupportedHof`). Verdicts change; no key bytes change.
## - RFC-0016 HRV-64b (698->699, renumbered from 725 at landing): an augmented assignment whose target is a range-typed location reached through a ref, a ptr, a value field or a seq element (`r.r += v`, `o.r -= v`, `p.r += v`, `s[i] *= v`) is exact: `+=` / `-=` step with `OverflowDefect` past the range (`checkedOrdinalStep`), `*=` stores through the range conversion (`RangeDefect`), as the simple variable's arm; and `cstring(s)` of a by-value `string` formal is the non-nil `cstring` of `s`'s bytes up to the first NUL, under INT-87's alias rule for the run (`cstrHeldParam`). Verdicts change; no key bytes change.
## - RFC-0016 HRV-85f (699->700, renumbered from 727 at landing): a closure call returning an `OrderedTable` carries the insertion order its value exits built (`closureOrderedResult`, `runtime.nim`: one clean exit its order, several the `ite` over the exit guards of their stamps and counters; it was the free, replay-gated order, `feTableIterOrder`); a call-cache hit of a several-exit callee binds each replayed exit to that exit's order (`CallCacheEntry.exitRets`; one exit was already exact); a mutation of a positional tuple element (`result[0][k] = v`, `p[0].add x`, `o.q[0].del k`) is the read, the bare arm's IR and the field-chain write-back (`tupleElemTarget`, `dsl_parser.nim`); it walked the stdlib body (`feUnsupportedExprKind`). Verdicts change; no key bytes change.
## - RFC-0016 HRV-24d (700->701, renumbered from 728 at landing): the unchecked wrap scan keeps an interval for a local whose address is handed to a walked routine that only reads and stores through its `ptr` formal (or hands it on to one that does): the local holds its own values or what the callee stores (`CallShape.ptrStores`, `summarizePtrFormals`). A declined statement, an unsafe cast and an unregistered nested callee no longer make the body untraceable (no exact verdict rides past one: the walk halts or taints the path); an opaque nested callee still does. More params promote; verdicts are unchanged in kind, no key bytes change. (700->701, renumbered from 728 at landing)
## - RFC-0016 HRV-86c (701->702, renumbered from 726 at landing): `strutils.replace` on a build without `-d:z3WithSeqReplaceAll` is strutils' loop as a recursive definition (`runtime_strings.replaceAllRec`, the value in `regexRecDefConds`, the facts of `replaceLemmas` in `regexRecFactConds`); it was a `seZ3VersionMissing` fresh string. Under the opt-in define, a loaded Z3 without `Z3_mk_seq_replace_all` takes the same definition (it declined `seZ3VersionMissing` through nim-z3's `Z3FeatureUnavailableError`), so `seZ3VersionMissing` lost its last producer and leaves `SymexErrorKind` (ordinals after it shift). Under the define, where the loaded Z3 has `Z3_mk_seq_replace_all`, the native term is a fact of the value (`regexRecFactConds`), not its definition: as the definition it left `s.len == 6 and s.replace("foo", "bar") == "barbar"` `unknown` on Z3 5.1.0. Verdicts change.
## - RFC-0016 HRV-21c (702->703, renumbered from 729 at landing): `raise e` of a rewritten `var` local is followed through a `let p = addr e` alias (`p[] = v` is a write of `e`) and past a `var` argument whose routine only reads it, never copying it (`exnReadOnlyFormal`); a cast and a copying callee still decline (`eeUnknownExnType`), because natively a whole-object write through any alias (`f[] = h[]`) copies the type header. A `symexFind` inside the routine being searched (it did not compile: the method prelude, then the proc-field, string-backed, outer-reach collectors read the whole engine its expansion names) now ends its path declined by name at the call (`symexEntryExpansion`, `isEntryExpansion`, `feUnsupportedOp`). On C++ every exit of an `except` arm nested in another `except` arm of the routine ends its path declined by name (`feUnsupportedOp`): natively leaving it is a SIGSEGV once the inner arm caught (Nim 2.2.10, cpp), with or without a binding, so the outer binding is held again (`cppCaughtSlot` gone) and a path on which the inner `try` catches nothing is exact; before, an arm without a raised binding took C's (false) verdict on C++. Verdicts change; key bytes change for a nested arm on C++, for a nested `symexFind`, and for a raise of a local now tracked.
## - RFC-0016 HRV-21d: a statement that names an exception object whole (a deref that is not the base of a field access: `f[] = h[]`, `s[0][] = h[]`, `getCurrentException()[] = ...`, a `var` object formal written) or casts a reference to one into another kind of address ends its path, declined by name (`exnHeaderWriteDecline`, `feUnsupportedOp`): natively the write copies `h`'s type header (Nim 2.2.10, c and cpp), so a later raise of any alias of the object raises `h`'s type, and before this the static raise id gave a false `sxUnsat` for a copy, field, element, direct or callee write. A `var` argument whose routine copies it is now exact (`exnReadOnlyFormal` admits a copy). Verdicts change; key bytes change for every routine holding such a statement (703->704, renumbered from 730 at landing)
## - RFC-0016 HRV-73e (704->705, renumbered from 733 at landing): a symbolic radix `len` in a `while` guard lowers like one in a statement (its operand and `len` bound, the `Positive` raise and the pad-bound decline in that guard operand's own preamble, run under the operands before it); it declined `<name>_dynamic_len`. `nre`'s `contains(s, re"p")` and `isSome`/`isNone` of `find`/`match` (default `start`/`endpos`) lower to `iekStrMatch` with the flag `nre` (std/re's `contains`/`match` reading of the same `pcre_exec`); where PCRE can stop at a limit (nre raises `RegexInternalError`) the path declines (`seUnsupportedRegex`) instead of taking an error value. Verdicts change: those guards and nre calls, a decline -> exact. Key bytes change for them. (704->705, renumbered from 733 at landing)
## - RFC-0016 W-36k: `algorithm.isSorted` and `sort`/`sorted` over a seq of `string` by `system.cmp` (a literal order) are modelled at any length by W-36i's `lowerHofOrder` (the byte order, `str.<=`), not walked; and the adjacent-loop model asserts no pair lemma at its skolem `k`/`k + 1` (read only where `isSorted` is false, where every lemma is vacuous). A symbolic length met the loop unwind bound (`beBudgetExhausted`); verdicts change: those were `sxUnknown` and are exact. Key bytes change for programs calling them (705->706, renumbered from 731 at landing)
## - RFC-0016 W-40i (706->707, renumbered from 735 at landing; base ec472d34): an object holding a closure iterator passed to a `var` formal is held by address (the callee's `m.it()` advances the caller's state, its plain-field writes are written back); a `yield` under a `for` over a seq, a string or an array variable resumes (`system.items` / `pairs`: the position and the entry length are cells, the element is read live, a changed length raises `AssertionDefect` at the next step). Verdicts change; no key bytes change. (706->707, renumbered from 735 at landing)
## - RFC-0016 W-19f: with a stdlib instance's `assert` compiled out, a Deque iterator walks on, its position `c` the deque's element `c` below its length at the yield (past it declined, never an IndexDefect); CountTable `[]=` stores a negative count; `smallest` with no positive count is the IndexDefect of `t.data[-1]`; a configured `--import:` module is replayed first in the compile order (707->708, renumbered from 734 at landing)
## - RFC-0016 HRV-81i (708->709, renumbered from 736 at landing): a `HashSet` of a ref element whose `==` is system's (identity) and whose `hash`, probed in the caller's scope, reads the address alone (`hash(cast[int](x))`, `hash(addr x[])`) is backed for a set the program builds: a member is held at its heap address (`Ref_T`), so `incl`, `excl`, `in`, `len` and `==` are exact; a `hash` that reads a field or a global, and a user `==`, decline. A record `HashSet` (`isSetRecordElemTy`) is a `Table` container value, held leaf-split at the record key's width. Verdicts change (each was `sxUnknown`: `seUnsupportedSetCharInterop`, `feUnsupportedWitnessType`, `seUnsupportedTableValType`); key bytes change only for a ref set element (`:addrhash`). (708->709, renumbered from 736 at landing)
## - RFC-0016 W-41l (709->710, renumbered from 737 at landing): a part of a float's `fmt` text decides. `endsWith` of a literal over a concatenation of literals, registered renderings, zero fills, string constants and `ite`s is a formula over the parts' values, read right to left (`catSuffixLit`); the integer text of `f` from 2^53 (`$fint`) is a registered wide rendering at the width the path's facts allow (`fmtIntegerNarrow`, `registerWideRender`), so its length is a chain over the digit counts the path allows and a suffix of it a residue mod `10^k`. Verdicts change from sxUnknown to decided; no key bytes change. (709->710, renumbered from 737 at landing)
## - RFC-0016 HRV-09i (710->711, renumbered from 738 at landing): a `map` over a free length or a concrete length past `seqInlineThreshold` whose body makes an opaque call that havocs the heap is modelled by the symbolic descent (`lowerHofSymbolic`) instead of the bounded unroll's budget deposit: every havoc constant the descent minted is lifted to a function of the index, the application at index `i > 0` starts from any contents of the havocked heaps (`ite(i == 0, h, G_k(i))`, a second descent), and the heap after the map is the last application's. The calling path carries `feOpaqueEffectHavoc`. Verdicts change: those shapes, `sxUnknown` (`beBudgetExhaustedUnmodelled`) before, are decided; no key bytes change. (710->711, renumbered from 738 at landing)
## - RFC-0016 HRV-07g (711->712, renumbered from 740 at landing; base 91f95177): a call through a nil proc value of a `var` seq of routines (a slot `setLen` or `newSeq` left nil) is the nil-dereference crash, not a decline: natively a SIGSEGV (Nim 2.2.10, c and cpp, rc 139, by default and under `-d:nimPanics`, `--nilChecks:on`, `--panics:on`, `-d:danger`) that no `except` or `finally` sees, so the nil path is `crashRaise`d as `NilAccessDefect` with `Path.nilDeref` set (never replayed), through a new `raiseCrash` flag of `isRaise` (`mkCrash`). It declined `feUnsupportedOp` ("nil proc value"). Verdicts change: `tNilAccess` finds it (`sxRaised`), a label behind it is `sxRaised`. A `var` seq of routines iterated (`for f in fs`) whose body only calls `f` and never writes `fs` is exact: the length is read once, as system's `items` does, `f` is bound to the element's id on each step and a call through it is the routine case split (`procSeqForIR`, `procSeqLoopBodyOk`); it declined `feUnsupportedOp`. Key bytes change for a call through a nilable seq of routines and for such a loop. (711->712, renumbered from 740 at landing)
## - RFC-0016 HRV-64c: system's `s[^k]` on a seq or a string (a local, a field through a ref or a value, a `var` formal, a `let b = ^k` read back) is `len - int(k)`, the length bound before `k`, the subtraction checked as the build is (`OverflowDefect` at `^low(int)`) and the element's `IndexDefect` fork (`backIndexParts`); `s[^k] = v` (system's `[]=`, the stdlib body declined `feUnadmitted`) stores there after `v` (`backIndexStore`); `s[^k] op= y` reads and writes the one bound position (`backIndexAug`); a `let` array handed to a routine whose only address of the formal is its `lent` result is passed as a `var` array is (`lentResultOnlyAddr`; S8ch's `NIM_CONST` decline). Verdicts change: those shapes, a decline -> exact. Key bytes change for them. (712->713, renumbered from 741 at landing)
## - RFC-0016 HRV-85g: a mutation of a positional tuple element reached through a `ref`, a `ptr` or a `var` formal (`b.q[0][gk()] = 1`, `x[0][bump()] = 1`, `b.q[0].add f()`) with an argument that calls a routine takes the statement-call mutation arm (`tupleElemTarget`, `dsl_parser.nim`), the element read after the arguments through the chain as it then stands: Nim hoists such an argument into a temporary and computes the whole address, dereferences included, after it (c and cpp), so a call rebinding the pointer leaves the new object written. It walked the stdlib `[]=`/`add` body (`feUnsupportedExprKind`). Verdicts change: those shapes, a decline -> exact. No key bytes change. (713->714, renumbered from 742 at landing)
## - RFC-0016 HRV-21e: `system.Exception`'s record is read from the type the compiler built (`dsl_typebridge.exnRootResolvedBody`; its `when` ended the inheritance chain and made it uninterpreted), so every exception type holds `parent`, `name`, `msg`, `trace`, `up`, shares one `Ref_` sort and carries its run-type tags: a field read of a local two exception types reach was an ill-sorted term (`weInternalWalkerFault`), and `e.msg` of a constructed exception was a free string (a false `sxSat`); both exact now. The global-route scan (`routeScan`) no longer walks a nested `symexFind` expansion (the compile of a search of a routine holding one crashed the compiler). Verdicts change; key bytes change for every exception type (714->715, renumbered from 739 at landing)
## - RFC-0016 W-71g (715->716, renumbered from 744 at landing): a nested enum discriminator under the c byte image (`--fieldChecks:off`, or an `uncheckedAssign` move) that holds a byte none of its tags has is that byte (`discFromImage`: every byte is a value of an enum; it was the declined side): `ord`, `==`, `$`, every field read and a `case` with an `else` are exact; a `case` over an enum with no `else` gets a halting decline at its fall-through (C's `__builtin_unreachable()`) in a program carrying the image (`closeUnmatchedCases`); a `{.cast(...).}` pragma block no longer hard-fails the exception-header scan (`exnHeaderWriteSite`, "node has no type"). A bool discriminator's other byte stays declined (undefined in C). Verdicts change; key bytes change for an enum `case` with no `else` in an image program. (715->716, renumbered from 744 at landing)
## - RFC-0016 HRV-24e (716->717, renumbered from 743 at landing): the unchecked wrap scan follows an address-taken local's cell through a bare copy, an address comparison, a callee returning its pointer formal bare and a `var` formal the callee never rebinds (`aliasClassOf`, `PtrStores.returned`); the dead nested-opaque whole-program ban (`DefUse.untraceable`) is gone. Promotions change; no key bytes change. (716->717, renumbered from 743 at landing)
## - RFC-0016 HRV-73f (717->718, renumbered from 746 at landing): `nre`'s `find`/`match`/`contains` with a `start` or an `endpos` lower as `matchImpl` runs them (the subject `str[0 ..< strlen]`, the `doAssert` as `AssertionDefect`, the `cint` conversions as `RangeDefect`, PCRE's bad-length and bad-offset codes as `RegexInternalError`); the verbs `nre.re` moves into compile flags are read (`(*ANCHORED)` anchors, `(*NO_STUDY)` is nothing, `(*U)` is `(*UTF8)(*UCP)`, `(*DOLLAR_ENDONLY)`/`(*NO_AUTO_CAPTURE)`/`(*NEVER_UTF)` are nothing where the pattern has none of their subject); `get(find(..)).matchBounds` (`.a`, `.b`, whole) and `.match` are std/re's `findBounds`/`matchLen` of the attempt, `get` of a miss `UnpackDefect`; a UTF-mode pattern under nre declines on an invalid-UTF-8 subject (it read as std/re's miss, a false verdict); `maxRadixLen` 4112 -> 16400 (a literal radix len up to 16400 is exact); nre's `RegexInternalError` (of nre's `RegexError`, of `CatchableError`) and `UnpackDefect` are known types (a both-modules `RegexError` declines); an `except T` of a `ref object of` exception type is `T`, not `T:ObjectType` (no named handler caught such a raise: a false `sxRaised`). Verdicts change: those nre calls, a decline -> exact or a raise; those literal lens, a decline -> exact; such a handler, a false `sxRaised` -> caught. Key bytes change for them. (717->718, renumbered from 746 at landing)
## - RFC-0016 HRV-79n: a closure's write-back of a captured seq whose exit value holds a `lambda` (`delete`'s shift) is carried as the defined term `lambda k. ite(pc_i, v_i[k], ..., w[k])` with only the lengths bound by axiom (`definedSeqWrite`), not as a fresh seq equated with the lambda: a sat query pinning a shifted element to an input no longer stalls in Z3 (`beSolverUndef` at the clock). Verdicts change: those shapes, `sxUnknown` -> exact. No key bytes change. (718->719, renumbered from 745 at landing)
## - RFC-0016 W-36l (719->720, renumbered from 747 at landing): a comparator over strings that calls the `memcmp` `cmp` (`system.cmp/string`: bare, or a lambda whose whole result is `cmp(x, y)`/`cmp(y, x)`), read by `sort`/`sorted`/`isSorted` only for its sign, is admitted by `orderModelOp` (`orderCmpAdmitted`) and modelled by `lowerHofOrder` at any length; it was walked (`beBudgetExhausted` at a symbolic length). Verdicts change; key bytes change for programs calling them.
## - RFC-0016 W-19g (720->721, renumbered from 749 at landing): a `for` over an OrderedTable ends after its last entry whatever the body did to the table there (`forAllOrderedPairs` reads `next` before the yield): a length change with the iterator's `assert` compiled out, and a removal with the length kept (assert or not), at position `L - 1` are exact (`ordWalkLast`); both declined. A change at an earlier entry, and a plain Table's or CountTable's slot walk, still decline. Verdicts change: each was `sxUnknown` and is exact. No key bytes change.
## - RFC-0016 HRV-07h (721->722, renumbered from 750 at landing): a `var` seq of routines (the seq of their ids) flows through a copy (`let gs = fs`, `var gs = fs`: the copy's routine set is the source's, then its own, so a copied id names the same routine), through system's `==` of an element with another element, `nil` (id 0) or a top-level routine (its id, or -1 for a routine the seq never holds; the index read with its check), and may be written inside a `for` over it after the body's last call through the loop variable: `items`'s length assert ends the step that resized it (`AssertionDefect`, or the old length run on where the instance compiles the assert out). It declined `ceUnsupportedHof` / `seNestedSeqUnsupported`. Two different routines compare by their frame keys (`routineIdentityExact`, `identity/routine` definedness row): exact unequal only where each one's stack trace prologue names it and the two differ in name or file; otherwise `==` declines `feUnsupportedOp` (MSVC's /OPT:ICF folds identical code). The rule is shared by `procSeqEqIR` and `closureEq`, whose different-site verdict was always unequal; a parser-written dispatch by site (`bSiteDispatch`) keeps it. A module-level routine taken as a value is sited by its name and declaration position (`parseProcAsValue`), no longer by `symBodyHash` alone, which does not hash the name: two routines with one body shared a site and `fa == fb` was exactly true (a false `sxSat`; natively false). Verdicts change; key bytes change for those shapes, for every lambda (`;frame=`), every dispatch binop (`@sd;`) and every module-level routine value's site.
## - RFC-0016 W-19h (722->723, renumbered from 751 at landing): a Table's slot count is part of its value: `initTable(n)` and its kin (a literal `n` whose `slotsNeeded` is not the default 64, or a computed `n`) and `clear` (which keeps the receiver's count, not known) build an empty table whose presence array is tagged with the count (`zvCap`, `tagTableCapacity`). A wholesale assignment `t = u` in a `for` over `t`, `u` of `t`'s key history and another slot count, kept `t`'s presence term, so the walk went on over the entries Nim's saved slot index no longer reads: a false `sxSat` (natively a skipped key, a hang or an IndexDefect); it now declines as a removal. Verdicts change; key bytes change for every such construction.
## - RFC-0016 W-19i (723->724, renumbered from 752 at landing): a `for` over a local Table or OrderedTable with integer keys, built in the loop's own statement list by unconditional `[]=`/`del` on literal keys (a literal or default slot count), under a body whose `[]=`/`del` are unconditional or decided by the loop key or the table's length (no `continue`), follows Nim's walk: the parser runs `tables.nim`'s layout (`tabslots`: `hashWangYi1`, the probe, `enlarge` at `mustRehash`, an OrderedTable's `del` rebuild, a plain Table's backshift) and unrolls the loop over the keys Nim yields, in Nim's order (`tableWalkSim`); the length-changed (assert off) and removal declines are dropped there, the assert's raise is kept. A walk that never ends, reads past the slots or passes 64 keys keeps the named declines. Verdicts change (declines become exact; no order taint on such a loop); key bytes change for every such loop.
## - RFC-0016 W-19i (724->725, renumbered from 754 at landing; items (2)-(3), base c33ca53a): CountTable `largest` of an empty table whose `assert` is compiled out is exact for a local table whose every mention the parser reads (`ctStoreDecl`: a by-value read, the table of `inc`/`[]=`/`del`/`clear`/`pop`/`merge`, an assignment from the default value, `initCountTable`/`toCountTable` or another tracked table): an IR bool per table holds whether its storage exists (`ctStoreDecl`; set by `initCountTable`/`toCountTable`, by any `inc`/`[]=`/`merge` that leaves it non-empty, copied by an assignment), and the empty read is `(default(A), 0)` with storage, an IndexDefect without. Any other table (a parameter, one passed by `var`) keeps the named decline. Item (2): a Deque `items`/`pairs`/`mitems` iteration whose `assert` is compiled out, past the deque's last element, is exact for a local int or bool Deque whose every mention the parser reads (`dqGhostDecl`/`dqUsesOk`: a by-value read, the deque of a `std/deques` routine that changes its slots or writes a held one, an assignment from the default value, `initDeque`/`toDeque` of a literal or another tracked deque): a ghost per deque holds its capacity (0: no storage; `nextPowerOfTwo` of the constructor's size, 4 at the first add, doubled when full) and its unheld slots by offset from the tail, updated by `addLast`/`addFirst`/`popLast`/`clear`/`shrink` and `d = e`. A read at position `c` past the length is an IndexDefect without storage, the unheld slot `c - len` below the capacity, position `c mod cap` past it (`dqPastRead`); an `mitems` iteration there binds the loop variable to that slot and writes it through (`dqPastBody`, `dqPastWrite`) while no tail move precedes a use (`dqPastShapeOk`, `dqUseBeforeMove`), else a named decline, as past the capacity and for any untracked deque (a parameter). `toDeque` of an empty literal (a `HiddenSubConv`) is now modelled. Verdicts change (declines become exact or raise); key bytes change for every program with such a local CountTable or Deque (the ghost lets and their updates).
## - RFC-0016 HRV-24f (725->726, renumbered from 756 at landing): the unchecked wrap scan follows an address-taken local's pointer into a lambda or a nested routine that captures it (`summarizeLambda`, `CallShape.capStores`) and through a `var` formal or a capture the callee rebinds (every store through the rebound name counts as one into the cell); a pointer stored in a global or a heap cell, or handed to an opaque routine, still gives no interval. Promotions change; no key bytes change. (725->726, renumbered from 756 at landing)
## - RFC-0016 W-36m (726->727, renumbered from 753 at landing): `sort`/`sorted` of a float seq by `cmp` (a symbol receiver; `sort` in place too) splits on "no element is a NaN" (the `noNaN` order op, `floatSortSplit`, the model arm first): there the rank model (`-0.0` ties `0.0`, kept in input order), its lemmas guarded by the split's local; on the NaN arm (`cmp` is 1 both ways, the merge's NaN placement depends on the values: no closed form) the library body is walked where the length is one value on the path (`lenFixed`: a numeral, or `len == <numeral>` among the path's conditions) and the arm declines by name elsewhere (`algorithm.sort/symbolicLength`, feUnsupportedOp), unwalked; it was walked everywhere (`beBudgetExhausted` at a symbolic length). Verdicts change; key bytes change for programs calling them.
## - RFC-0016 W-36n (727->728, renumbered from 755 at landing): `sort`/`sorted`/`isSorted` of a seq of tuples (`isOrderTupleTy`: `int`, `bool`, `string` or float fields, not an object) by `cmp` is the rank model, the order lexicographic over the fields' `cmp` (`orderEq`/`orderLt`; measured natively: a NaN field's `cmp` is 1 both ways and ends the comparison), admitted only where every routine the `cmp[T]` instance reaches is `system`'s (`orderBodySystemOnly`; with no comparator argument the one the overload passes on, `orderImplicitCmp`); a float field takes W-36m's split (`orderHasFloat`). A tuple's own `<`/`<=` over order tuples, `system`'s generic one reaching `system` alone (a string field's `memcmp` `cmp` read for its sign), is the lexicographic field comparison (`parseOrderTupleCmp`; it degraded through `cmpBV`, sxUnknown), so the walked NaN arm of a float tuple sort at a fixed length is exact. A tuple with no float field orders by `orderChain`, a string field's step `str.<=` both ways (no `==` with `str.<`), so the free-length `(string, int)` refutation is exact. `formatFloat` with a variable `decimalSep` is the text `prefix & sep & suffix`, the point its own piece (`fmtPointPiece`, `fmtSepByteStr`, op `$fsepc`; no `str.replace`); a separator neither literal nor variable declines by `strutils.formatFloat/window`. Verdicts change (those sorts were walked, those separators declined); key bytes change for programs calling them.
## - RFC-0016 HRV-07i (728->729, renumbered from 759 at landing): a `let` copy of a `var` seq of routines modelled as their id seq (`let gs = fs`) is exact where the source is not written (`procSeqWrites`) while the copy is read: the let-sharing guard (`letCursorDecline`) no longer counts a call through one of the seq's routines as a write of it (the source is a local no nested routine names, so no call reaches it); a later store, `add` or `setLen` of the source keeps the decline (refc shares the payload, orc and arc copy it, measured c and cpp). System's `==` of two proc values written as a call (`==(a, b)`) takes the infix `==`'s routing (`procEqCallForm`: `procSeqEqIR`, `closureEq`), where it declined as an unregistered magic. Verdicts change; key bytes change for a program with such a call-form `==` (it lowers as the infix).
## - RFC-0016 HRV-07i (729->730, renumbered from 760 at landing): (3) a `for` over a `var` seq of routines whose body stores an element before a call through the loop variable is exact: `items` yields `lent T`, a view of the slot, so the call reads the stored routine (measured c and cpp under orc, arc, refc, release, danger); `procSeqForIR` records the step's index and `procSeqCallIR` reads the slot again at each call (a resize before a use, or a store inside the call's arguments, keeps the decline). (2) A `var` seq of routines passed to a top-level, non-generic routine the parser reads whole, by value to a `seq` formal or by `var` to a `var seq` formal, is exact: the callee is registered specialised to the caller's routine set (`procSeqPassBinds`, key part `#procseq:`), its formal an id seq over that set (`procSeqFormalSets`), the routines a `var` formal writes joining the caller's set (`procSeqScan`, `procSeqPassFormal`); the by-value share guard lets such an actual through. A recursive callee, an opaque or generic one, an `openArray` formal, a formal that escapes (a global) or a set holding a local closure keep the decline. Verdicts change; key bytes change for every such loop and call.
## - RFC-0016 HRV-24g (730->731, renumbered from 761 at landing): a `ptr` module global every code that may read it is walked (`IRGlobal.readClosed`, set by the S8cs route walk `closedReadRoutes`: named only by the entry and the routines it calls by name through walked bodies, outside nested routines and lambdas, no opaque or transparent routine, callback, routine value, routine-typed global or formal, lifetime hook, thread or foreign pragma) and that every walked body only stores through, loads through, compares or assigns is followed by the unchecked wrap scan (`summarizePtrGlobals`, `globalPtrKey`): an address-taken local whose cell is kept in it holds its own values or a store through it, so `keepP(addr n)` then `gp[] = v` keeps `n`'s interval. A hidden read, a copy, an argument or the address of the global still declines. More params promote; verdicts change; key bytes change for programs with a read-closed global (`!rc`).
## - RFC-0016 HRV-24g (731->732, renumbered from 762 at landing): a pointer kept in a field of a local heap cell (`let x = Box(p: addr n)`) or of a `var` object literal is followed by the unchecked wrap scan (`settleHeld`, `fieldStores`, `litStores`): when the cell is fresh (`new`), every name that may hold it is a local only loaded through, stored through, copied bare or compared, and its field is written only by the constructor (a `var` object: bound once, never copied or written), each load of the field holds the pointer, so every `x.p[] = v` joins `n`'s values. The box or its field passed, captured, stored, copied out, returned, rebound, written again or its address taken still declines. More params promote; verdicts change; key bytes unchanged.
## - RFC-0016 HRV-07i (732->733, renumbered from 763 at landing): (5) `==` of two module-level, non-generic routines of the main module with a Nim body (`check_options.nativeKeyEligible`) is decided by their addresses in the running binary, which the program under test is linked into: the emitted code takes each one's address (`nativeRoutineSyms`), its frame key gains `\x1f` and its code offset from a fixed routine (`types.nativeRoutineKey`, stable from run to run of one binary), and `routineIdentityExact` answers exact unequal where the offsets differ; the id seq's `==` (`procSeqEqIR`) declines a pair only where the binary holds it at one address (`bvNative`, the pair compared natively). Linker ICF (MSVC `/OPT:ICF`, gold and lld `--icf=all`) folds by code bytes whatever a name, `exportc` name or signature says, so no declaration-level evidence was taken. With stack traces off (`-d:release`, `--stackTrace:off`) two such routines were declined `identity/routine` everywhere; a lambda or a nested routine still declines there. Verdicts change; key bytes change for every module-level routine taken as a value (its frame key carries the offset).
## - RFC-0016 HRV-07i (733->734, renumbered from 764 at landing): (7) a `let` array of routines holding a local closure (a `let` closure, a nested routine or an inline lambda element) named inside a closure nested in its owner is dispatched there over its literal's routines (`procArrayClosureElem`, `procArrayLambdaElem`), so the nested closure no longer captures the array of proc values; a `var` closure element still declines `seUnsupportedCompoundSortLeaf`. (8) A seq of routines passed to a by-value `openArray` formal (read only), a `var openArray` formal (its element stores the caller's), or a generic callee (specialised per instantiation, its key naming the type arguments and the routine set; the instance's formal matched by its name and declaration), is the caller's id seq; a module-level seq passed on stays `seNestedSeqUnsupported` (it waits on HRV-24g's `IRGlobal.readClosed`). Verdicts change (those shapes declined before); no key bytes change for a shape walked before.
## - RFC-0016 W-41n (734->735, renumbered from 758 at landing): the length of a registered rendering is read before the substring arm in `strLenOpt`, so a radix rendering (`bitRadixDigits`, a `str.substr` of its digit concatenation) has its digit-count length (`renderLen`) and `fmt"{x:x}".len == 17` is decided at bit-vector level; it was a `str.len` searched by the sequence solver, `beSolverUndef` under `seqQueryRLimit` since W-41h (201e6243). Verdicts change; no key bytes change.
## - RFC-0016 HRV-07i (735->736, renumbered from 766 at landing): (9) slice A: a read-closed module-level `var` seq of `{.nimcall.}` routines is the seq of their ids over the set its literal initialiser and every walked routine's writes name (`procSeqGlobalScan`: `g = @[...]`, `g[i] = r`, `g.add r`; read by `g[i](args)`, `len`, `high`). Its entry value is free (the last run's stores survive, measured), so a call through a slot holding no walked routine's id declines on its path (`ceClosureUnknownCallee`), and a read of one that is not read-closed (named by a routine the walk never enters, such as an opaque one) declines (`IRGlobal.routineIds`, `feGlobalRouteUnproved`). A module-level `var` seq of `{.nimcall.}` routines the scan refuses (a copy, a computed write, a nested routine naming it, or no walked write) declines at its first use on a path by one name, the global and the use refused (`procSeqGlobalRefusal`, `procSeqGlobalDecline`, `seNestedSeqUnsupported`), where it met four kinds downstream before. Slice B: such a global passed to a routine the parser reads whole (`procSeqPassFormal`: a by-value `seq`, an `openArray` or a `var seq` formal) specialises the callee over its set, the formal's writes joining it; `g = x` of a local seq of routines or a seq formal is a copy of ids (the source's set a prefix of the global's, else declined by name); a by-value pass skips the share guard only when nothing the call runs names the global (`procSeqGlobalUnwrittenIn`); a module-level `let` of a literal of routines passed on is its literal's ids (`procSeqLetGlobalIds`). Verdicts change (those shapes declined before); key bytes change for programs with such a global (`!ids`) or such a call (`#procseq:`).
## - RFC-0016 SND-19b (736->737, renumbered from 767 at landing): a NaN's sign is followed through `abs` (cleared), unary `-` (flipped) and an `ite` (a merge, and `copySign`, lowered `ite(sign(y), -abs(x), abs(x))`) to a leaf by declaration kind (`fpSignBit`, `runtime_floats.nim`); only a leaf that can be a NaN is a choice (SND-19), so the default NaN of `0.0 / 0.0` keeps its free sign. Verdicts change: `signbit(abs(0.0 / 0.0))`, `signbit(copySign(0.0 / 0.0, 1.0))`, `not signbit(-abs(0.0 / 0.0))` were `sxUnknown` and are `sxUnsat` (native c and cpp, default and `-d:release`: C `fabs`, `copysign`, `-(x)`). Key bytes do not change.
## - RFC-0016 PRC-05b (737->738, renumbered from 768 at landing): `let c = s` over memory (a seq, a string, a Table, an object holding one) written while `c` is read is modelled by Nim's cursor inference under orc and arc (`letCopiesUnderArc`, `compiler/varpartitions.nim`): a source rooted at a global, or at a routine's `var` written only by its own name, is never a cursor while it is written, so `c` is a copy at the `let` and the walk's value read is Nim's (measured c; default, `-d:release`, `-d:danger`). A by-value formal (a cursor sharing the caller's memory), a path through a dereference, a `var` a callee or pointer reaches, and any other memory manager keep `letCursorDecline`. Verdicts change (each was `feUnsupportedOp` "memory"); key bytes do not change. (737->738, renumbered from 768 at landing)
## - RFC-0016 PRC-05c-b (738->739, renumbered from 769 at landing): a by-value array, or an object the C and C++ code generators pass by address (`cgPassedByAddress` in `dsl_parser.nim`, replicating Nim 2.2.10 `ccgIntroducedPtr`: an object larger than `3 * floatSize` or not final; a `{.bycopy.}` one is a copy), whose actual is a module-level `var` the callee (with what it calls) writes by name, whole or in part, is specialised with the formal spelled as the global (`globalAliasBinds`, `#galias:`): one location, read through either name (native: 99 on orc, arc, refc and `-d:release`, c and cpp). A final object of at most three words is a copy and was already exact. An object holding a seq, a string or a ref, a string, a seq header write and an `importc` or other pragma'd type keep the named decline. Verdicts change from sxUnknown to decided; key bytes change for such a call.
## - RFC-0016 PRC-05f (739->740, renumbered from 770 at landing): a statement calling through a local proc value with a `var` formal (`var f = rab; if c: f = rcd; let r = f(v, t, k)`, or an `if` whose condition starts with the call) is split by the routines the proc value is assigned (`procValueTargets`, `splitProcViewStmt`): `if f == r:` the direct call, which carries `cViewAliases` under `mpairs`; the else (a nil value) declines by name. `procValueTargets` also bounds a value assigned from a call whose every return is a named routine (`returnedRoutines`). A proc-typed formal with a `var` formal is specialised per call site to the routine passed (`procActualBinds`, key `#procarg:`), and the by-value summary reads a call through it as that routine's (`procViewBinds`). Verdicts change: a `var`, parameter or call-returned proc value handed an `mpairs` view and its Table was `sxUnknown` (`closureTakesView`) and is decided (native c and cpp). Key bytes change only for a callee so specialised (`#procarg:`).
## - RFC-0016 PRC-05h (740->741, renumbered from 771 at landing): two `var` actuals that may be one location -- one variable passed twice (`f(x, x)`), or two elements of one routine variable's seq or array at stable indices (`f(s[i], s[0], s)`, `f(s[0], s[0], s)`) -- call the callee's specialisation to one location where they are one (`varAliasPair`; the second formal spelled as the first and read by value, `ensureProcRegistered`'s `aliasPair`), forked on the index equality where it is computed; the other arm keeps two locations (two seq views, `cViewAliases`). Verdicts change: these were `feUnsupportedOp` ("is not a variable and the callee may reach it another way", or the S8ax equal-index decline) and are exact against native c and cpp. A seq header change while an element is held stays declined ("resized"). Key bytes do not change.
## - RFC-0016 PRC-05e (741->742, renumbered from 773 at landing): `let c = s` over a by-value formal while a pointer or ref the callee also gets writes the actual (`f(s, addr s)` with `p[][0] = 9; c[0]`, `f(r.s, r)` with `r.s[0] = 9`) reads the write under orc and arc: the formal is the caller's seq header, its payload shared, and `c` a cursor over it (`compiler/varpartitions.nim` `deps` l. 675), so the callee is specialised under a `#palias:` key with the formal and the `let` spelled as the location (`ptrAliasBinds`, `ptrAliasLetSubst` in `dsl_parser.nim`) where every write through the pointer or ref is a seq payload element store and no user routine is called. A by-value object of scalars copied at the call (`plainCopiedObject`) no longer counts as aliasing an `addr` of its variable (the write is not seen through the formal). Measured c and cpp, orc and arc, default, `-d:release`, `-d:danger`. A whole assignment, an `add` or a string write through the pointer or ref keeps its decline. Verdicts change (each was `feUnsupportedOp`); key bytes change for a call so specialised (the `#palias:` key).
## - RFC-0016 PRC-05j (742->743, renumbered from 774 at landing): a `var` local bound from a container formal (`var c = t`) is a copy on every setting, so a callee holding the Table in one while an `mpairs` view over the caller's Table is live no longer declines (`bindsViewWholeShape` skips it when the copy holds no `ref` or `ptr` part, `varCopyHoldsNothing`); the walk's value binding is Nim's (native c and cpp, orc and arc, default, `-d:release`, `-d:danger`). A `let` over a formal (a cursor under orc and arc) keeps the "holding the whole of one" decline. New `IRStmt.isLet.lIsVarCopy` field (set by the parser on a `var` section's binding): key bytes change for every `var` local (`St<Lv:`). Verdicts change: was `feUnsupportedOp` / `feTableIterOrder`, now exact.
## - RFC-0016 INT-tri1 (743->744, renumbered from 777 at landing): a `varargs` or `openArray` formal packed from the call's own elements (`f(gs)` for `a: varargs[seq[int]]`) holds each element without a copy, so a callee writing `gs` by name is read through the formal natively (50 on c and cpp, orc and arc); `byValueActual` read the bracket as a fresh value, a trusted wrong `sxUnsat` and `sxSat`. The first lvalue element now stands for the shared memory, and the call declines by name. No key bytes change. Verdicts change: was a wrong exact verdict, now `feUnsupportedOp`.
## - RFC-0016 PRC-05i (744->745, renumbered from 776 at landing): a call receiving the Table of an `mpairs` view while the body holds a pointer to the loop variable (`Hold(w: addr v)`) no longer declines: the pointer's cell is the slot's cell. The call carries a `cViewAliases` entry with `viewArg` -1 and the view's name (`viewName`, new field); in the callee one name (`viewPtrPrefix`) gets two `AddrCellEntry`s, the pointer's cell and the Table's value at the key, kept equal statement by statement (`bindViewAliases`, `syncAddrCells`), and a call passing the `var` Table formal on carries the pair. A key added in the callee while the pointer is held declines where it is added (the rehash may move the slot), as the caller's reload already did. A by-value Table formal, a call also receiving the loop variable, and a route to the Table other than the whole formal stay declined. Verdicts change: was `feUnsupportedOp` ("a call receives the Table of an `mpairs` view with a pointer to it"), now exact (native c and cpp, orc and arc). Key bytes change only for a call so marked (`viewName` in its `St<Cl:` views).
## - RFC-0016 PRC-05h-b (745->746, renumbered from 772 at landing): `var` actuals that may be one location in more than one way in one call -- more than one may-alias pair (`f(x, x, y, y)`), one variable or the caller's own `var` formal three times (`g3(a, a, a)`), three elements of one seq at computed indices (`f(s[i], s[j], s[k], s)`) -- call, on each set partition of the candidate actuals the index constraints allow (`varAliasPartitions`), the callee's specialisation to it (each class's later formals spelled as its first and read by value, `ensureProcRegistered`'s `aliasGone`); a generic callee's pair is specialised once its body is monomorphised (`parseCalleeImpl`'s `aliasSubst`). More than 4 candidates decline by name with the Bell-number count. Verdicts change: these were `feUnsupportedOp` ("may reach it another way", or the passed-on-twice decline) and are exact against native c and cpp. Key bytes do not change.
## - RFC-0016 PRC-05e-b (746->747, renumbered from 775 at landing): `ptrAliasBinds` admits a callee that calls a user routine whose effect summary (`scanOpaqueEffects`) bounds its writes away from the location, or that hands the pointer or ref on to a routine writing only elements through it (scanned transitively, `ptrAliasUserCall`), and a callee writing a non-local the location provably is not: a module-level variable, a `var` formal bound to another root, a ref cell of another type with no inheritance (`ptrAliasWriteApart`). Measured c and cpp, orc and arc, default, `-d:release`, `-d:danger` (all twelve identical). A handed-on whole assignment, a `var` formal bound to the same root and another ref of the actual's type keep their decline (the same ref passed to two formals is decided through the one written). Verdicts change (each was `feUnsupportedOp`); no key bytes change beyond the `#palias:` key such a call already takes.
## - RFC-0016 PRC-05e-c (747->748, renumbered from 778 at landing): a `var` formal handed the same routine-local as a by-value formal (`wv(s, s)`) is that location, so the by-value formal is read through it (`ptrAliasBinds`, a `var` bind `j`); an object formal Nim passes by address (`cgPassedByAddress` is `cpAddress`, no case part) whose address the callee takes is passed as the actual's location, as S8ch's array formal is (`addrTakenArrayFormal`, `objectFormalIsActual`), so `unsafeAddr a.x` escaping to a caller local or a global is the caller's live field; a plain proc formal handed a routine-local `let` that can only hold one formal-less lambda capturing the by-value seq actual (`wcb(c, s)`, `closureLetLambda`) specialises the callee with the lambda's body inlined at each call of the formal (`closureInline`, its captures the caller's names) and the by-value formal spelled as the captured local (`ptrAliasBinds`), when the lambda writes that local only as payload elements. Measured c and cpp, orc and arc, default, `-d:release`, `-d:danger`. An object Nim copies at the call keeps the decline (the callee's copy is dead after the return), as does a whole assignment through the `var` formal or in the lambda, and any call through a proc value the scan cannot resolve (`scanPtrAlias`; a ref-reached seq so called was a wrong exact verdict). Verdicts change (each was `feUnsupportedOp`); a by-address object formal whose address is taken is now a `var` parameter in the IR, so key bytes change for those callees.
## - RFC-0016 PRC-41b (748->749, renumbered from 781 at landing): a query holding a float `mod` circuit (`fmodBits`, which records its loop-path result in `fmodTermIds`) and no sequence term runs on a tactic solver (`fmodPipeline`): `simplify, fpa2bv, simplify, bit-blast, sat`, else, when that leaves the goal undecided, Z3's `qffp` on the original goal; no equality-search split (`ownContextSolver`), and an UNSAT under assumptions is undecided (no unsat core). Verdicts change: the sign of a non-zero remainder with both operands free was `sxUnknown` (the 60 s clock), now exact `sxUnsat` (17.6 s, Z3 5.1.0). And the sat side: a term family registers its terms (`abstractionSites`, `AbstractionSite`: the term, its operands, its lemmas proc); `familyAbstractionCheck` (`checkExact` before its plain check, and `concreteScratchCheck`) asks the query with each such term a fresh constant under the family's lemmas (`fmodLoopLemmas`, over `fmodBits`'s loop-path result, the term `fpSignBit` reaches through the selects over the special cases, which stay exact: on the loop path the result is finite, `|r| < |y|`, and its sign bit is `x`'s), whose UNSAT is exact (each lemma holds of the term for every operand pair), and a SAT model is confirmed by solving the query with each term's operands fixed to their model values and the term replaced by its value there (the model's evaluation of the circuit), else that operand point is blocked, at most `abstractionRounds` (3), all in half the clock; the full query gets what is left of the one clock. `a > 0 and b > 0 and a mod b < b` was `sxUnknown` at 70.6 s, now exact `sxSat` in about 3 s (hit natively); the sign shape is refuted by the abstraction alone, and a table arm whose path pins the operands is decided in two rounds where the pipeline took about 18 s. Part 2, the same placeholder: `math.exp` and `math.ln` (both widths) are no longer declined by name; `libmCall` (`runtime_floats.nim`) makes them exact at the points C Annex F fixes for every libm (NaN; `exp(+-0) = 1`, `exp(+inf) = +inf`, `exp(-inf) = +0`; `ln(+-0) = -inf`, `ln(1) = +0`, `ln(x < 0) = NaN`, `ln(+inf) = +inf`) and a fresh constant elsewhere, registered as an abstraction site with a native evaluator (`AbstractionSite.native`); the hook confirms a SAT model by running the routine in the binary on the model's operand and, when the value differs, learns `operand == v -> term == native(v)`; a SAT no model confirmed is `zsUnknown` (`checkCapped`, reason `libmUnconfirmed`; `concreteScratchCheck` likewise). Verdicts change from `sxUnknown` (declined) to exact `sxUnsat` / trusted `sxSat`, or to `sxUnknown` by the new reason. No key bytes change. The one-operand slice, the same placeholder: `libmCall` is a table (`libmRows`: per function its C Annex F points and the routine at both widths) and lowers `cbrt`, `log10`, `log2`, `sin`, `cos`, `tan`, `sinh`, `cosh`, `tanh`, `arcsin`, `arccos`, `arctan`, `arcsinh`, `arccosh`, `arctanh`, `erf`, `erfc`, `gamma` (C `tgamma`) and `lgamma` the same way (F.10.1 to F.10.5; `atan(+-inf)`, `+-pi/2`, is left free); `NativeEval` takes the site's family. Verdicts change as for `exp`; no key bytes change. The two-operand slice, the same placeholder: a row has N operands (`LibmRow.arity`; a point guards each operand, `LibmGuard`; the site's operands are all of them, and the native evaluator runs the routine on all) and the count of its leading points that precede NaN propagation (`nanAfter`); `arctan2` (F.10.1.4: `(+-0, x >= +0)` and `(finite y, +inf)` give `+-0`; every multiple-of-pi cell is left free), `hypot` (F.10.4.3: an infinite operand gives `+inf` even beside a NaN, both ways by the stated symmetry; `(x, +-0)` gives `|x|`, `(+-0, y)` gives `|y|`) and `pow` (F.10.4.4, every cell: `(x, +-0)` and `(+1, y)` give 1 even for a NaN; the zero and infinite bases by an exact odd-integer test, `roundToIntegral` and an exact halving) are rows, and the reciprocal compositions `log`, `cot`, `sec`, `csc`, `coth`, `sech`, `csch`, `arccot`, `arcsec`, `arccsc`, `arccoth`, `arcsech`, `arccsch` are lowered as math.nim's bodies (`libmComposed`: `1.0 / tan(x)`, `arccos(1.0 / x)`, `ln(x) / ln(base)`, IEEE operations in round-to-nearest-even). Verdicts change from `sxUnknown` (declined) as for `exp`; no key bytes change.
## - RFC-0016 INT-06b (749->750, renumbered from 784 at landing): an array access wider than `termWalkMaxDepth` whose index the path confines to a window of at most that many positions is exact wherever the window sits. `provenIndexWindow` finds the window's least and greatest positions by bisection, each step one bounded `loopArmInfeasible` query (at most `2 * ceil(log2 n)`), instead of trying only the array's first and last 256 positions; the access is walked over that window alone. A wider or unproven window of an element of scalars (or tuples and arrays of them) is exact too: a read is a fresh value defined by one flat conjunct `idx == lo + k -> r == a[k]` over the window (`flatArraySelect`, term depth an element's plus two), a write the per-position ite without the per-position simplify (`arrayStore` `fold = false`). Any other element still declines, naming why and the proven window. Verdicts change: a mid-array window, a window two guards make, a wider window, an unconfined index, and writes through them, declined -> exact (native c and cpp). No key bytes change. INT-06c (same placeholder): the flat read and the per-position write extend to every element kind `iteSV` merges exactly (strings, seqs, refs and ptrs, bit sets, distinct values): the definition covers every term the narrow merge carries (`flatTerms`: a string's ownership bit, a seq's length, data and ownership arrays, an address), and a read whose window mentions an unwritten global is recorded as the narrow read records it (`unwrittenIndependent`'s `flatDef`) instead of declining. A variant element still declines (its narrow merge does). Verdicts change: wide string, seq and ref reads and writes, and a wide read of a global the run wrote, declined -> exact; one it never wrote, the width decline -> `feGlobalHavoc`. No key bytes change.
## - RFC-0016 PRC-05e-d (750->751, renumbered from 790 at landing): a by-value formal Nim passes by address (an array, or an object `cgPassedByAddress` gives `cpAddress` with no case part) that the routine hands on unchanged to a top-level, non-generic routine's formal of the same kind is passed as the actual's location (`addrTakenArrayFormal`, transitively through a chain of any depth, a cycle stopped by the routines already on it), and the handed-on formal is admitted at that inner call as the location its own routine was passed (`handedOnFormalIsActual` in `arrayFormalActualDecline`), so `midP(a) = keepP(a)` with `gPi = unsafeAddr a.x` is the caller's live field. Measured c and cpp, default and `-d:release`. A copied hop (`O1`) keeps the decline, as does a hand-on inside a nested routine; a pointer into the middle routine's formal (`pa(a)[] = 7` before the hand-on) declines (S8bh, row PRC-05e-e). Verdicts change (each was `feUnsupportedOp`); such a middle formal is now a `var` parameter in the IR, so key bytes change for those routines. PRC-05e-e/f (790 kept): a pointer equal in the path condition to a live part cell of the frame is that cell (`framePartCellIs`), and a whole variable whose only cells are field cells, handed to a by-address formal, carries them under the formal's name (`bindVarLocs`), so `l19`, `l21`, `l24`, `l29` are exact; an `addr` inside a nested routine no longer makes the middle formal a `var` (`addrTakenArrayFormal`), so key bytes change for those routines too.
## - RFC-0016 INT-06d (751->752, renumbered from 793 at landing): an array of object variants (one `case` part, or several: a multi-axis variant) read or written at a symbolic index is exact, narrow and wide. `iteSV` merges two variants of one shape (`iteShapeWhy`) as the `ite` of the discriminator, every plain field, every arm's every field (live or not), the byte image (c, `--fieldChecks:off`; one side without an image gives none, which readers decline on) and the cpp active member (a nil member is its discriminator); a pair whose shapes differ (an inactive arm's stand-in of another kind) still declines, by name. The flat read covers the same terms (`flatVariantCols`, `flatTerms`). Verdicts change: a variant element's discriminator, arm and plain field reads, a wrong-arm `FieldDefect`, and writes, declined -> exact (native c and cpp). INT-06e (same placeholder): the flat read's image mask cells are built byte by byte from the elements' numeral masks (`flatMaskCell`), so a wide `--fieldChecks:off` read of bytes every element wrote is the data, recorded note `feGlobalHavoc` -> none (verdicts unchanged). No key bytes change.
## - RFC-0016 PRC-05g-b (752->753, renumbered from 800 at landing): an element of a module-level variable passed as a `var` actual to a callee that also reaches it by name, past PRC-05g's scalar seq element. A helper writing an element by name (`helperW()`) is an element store when the callee's effect summary (`calleeMayResizeGlobal`: its body and every user routine it reaches) writes no header of the seq (`VarLoc` mode `gvarElem`, `CallFrameCtx.slotElemOnly`); the formal passed on to a callee is bound to the same element (`globalSlotBinds` from the caller's `slot` entry, not withheld by `slotGuards`); a global array (no header: a whole assignment is in place), an object element (`slotElemGet`/`slotElemSet`), and a global the walk has not written (its entry value, `entryValueOf`, bound at the call). A header write while the element is held still declines, named; so does a call whose summary dereferences a pointer that may name the seq (`gp[].add 9` through a pointer set to `addr` of it, natively a use-after-realloc; a marker before the call), and a method in the summary is a may-resize. Verdicts change (each was `feUnsupportedOp`); key bytes change for a `gvarElem` `VarLoc`. PRC-05g-c (same placeholder): a char of a module-level string passed as `var char` is bound to the string's own byte (`globalSlotLoc` mode `gvar`/`gvarElem` over a string root; `globalSlotBinds` only while the string is `sbOwned`, else the string stays withheld and a by-name access declines), and a string element of a global seq or array passed as `var string` is the element's cell; `strCharLoc` records a global string's char as `strchar` (the ownership check) instead of declining it at parse time; the effect summary's dereference rule narrows to a pointee that may be or hold the global (`pointeeMayHold`; a cast or untyped `pointer` still may), so a `ptr int` dereference no longer declines. Verdicts change (each was `feUnsupportedOp`); key bytes change for the new `strchar`/`gvar`/`gvarElem` `VarLoc`s of those calls. PRC-05g-c residue (same placeholder): a char of a string element of a global seq or array (`secW(gsS[0][0])`) is bound to the element's byte (`globalSlotLoc` mode `gvarElem` with two index steps, a `slot` entry with path `[`; `strCharLoc` records the element's `strchar` ownership check) when the callee's summary writes no header of the seq nor of an element string (`calleeMayResizeGlobal` with `elemStr`: `elemStrMayMove`, a `ptr` to the element type), else a marker declines by name; a char formal bound to a global string or element string passed on to a further callee is bound to the same byte; a string whose ownership is a term binds when the path proves it owned (`loopArmInfeasible` on the term's negation, in `globalSlotBinds` and the `strchar` check), else declines; a char store through the formal keeps the string's ownership; a store through a char formal into a global's string element declined by name (`syncAddrCells`: its write-back left an unbound variable in the query). Verdicts change (each was `feUnsupportedOp`); key bytes change for the new two-step `gvarElem` and element `strchar` `VarLoc`s. PRC-05g-d (same placeholder): that store is written back into the element (`syncAddrCells`) as a one-char string spliced at the char's index (`strSetAtValue` with a string needle, the form the by-name `gsS[i][k] = c` lowers to), not the `seq.mapi` lambda a char term took, which left a bound variable unbound once stored into the seq's string array. Verdicts change (`feUnsupportedOp` -> exact); no key bytes change.
## - RFC-0016 PRC-05l (753->754, renumbered from 805 at landing): a by-value actual that is a slot of a Table the same direct call hands over whole by address (`rd(t["a"], t, "a")`, `t` a routine local whose address is never taken, no closure in reach, every actual plain: `tableViewPeer`) no longer declines. A type on the copied allowlist (`typeCopiedByValue`: at most three words, final, no record case) is copied at the call, so the Table's `var` actual is not "also reached" through it and the walk's copy is Nim's. Any other type (over three words, an array, an inheritable object: `ccgIntroducedPtr`) is passed by address, so the formal is the slot: the call carries a `cViewAliases` entry with the new `byAddr` flag, and the callee keeps the formal equal to the Table at the key (`bindViewAliases`, `syncAddrCells`), as for a `var` view, whose rules it keeps (another key added to a one-entry table leaves the slot in place; the key removed empties it, read as zero; a write through the view after a key was added declines); the view passed on to another callee declines by name. Verdicts change: `feUnsupportedOp` ("also reached through another argument", "may share its memory") -> exact (native c and cpp). Key bytes change only for a call carrying a by-address view (`:byaddr`).
## - RFC-0016 PRC-05m (754->755, renumbered from 810 at landing): a Table's slot count is modelled (`svTable.tabCap`, believed only for the presence array it was written for, `tabCapacityKnown`, so it fails closed). `initTable()` and a storage-less table are 64 slots, `initTable(n)` `slotsNeeded(n)` (a computed `n`, `toTable`'s `pairs.len`, through the new `iekZeroValue.zvCapVar`), a new key doubles the count where `mustRehash` holds (`[]=`), `del`, `pop` and `clear` keep it (`clear`'s zero value names its receiver in `zvCapVar`), a join is the `ite`, a call's result carries its exit's. A parameter's (any Table the walk did not build) is a fresh solver term held to Nim's invariants (`tableCapInvariant`: 0 only when empty, else a power of two of at least 4 not `mustRehash` at the count its last insert saw); the witness pins it to the count `readTableAs` builds (64 slots, one insert per entry), and the tail walk takes the rehash arm only where those pins allow it. Any other route's is unknown. A callee holding a Table slot by address (a `var` view, PRC-05c; a by-address record, PRC-05l; an `mpairs` loop variable) forks after each statement that changed the Table: where the count changed (or, unknown, where a key was added; the caller's `mpairs` loop variable through `tabViewGuards`, `Ex<TMv:`), the formal is marked (`viewMovedPrefix`) and a later read by name or a write through it declines `feUnsupportedOp` by name (a read or write of the store `enlarge` freed: undefined natively); elsewhere the slot is exact, so a write through the view after a key was added that did not rehash no longer declines. Verdicts change: a read through a held slot after a rehashing add, a definite verdict before, declines; a write after an add that cannot rehash, declined before, is exact; a read after an add to a parameter's table is exact where the add cannot rehash and declines where it may, so a label reachable only through the freed store, `sxUnsat` before, declines. Key bytes change for a zero value with a computed size (`:size:`), `clear`'s zero value (`zvCapVar`), the moved-since test (`Ex<TMv:`) and a Table parameter's slot count (its invariant in the path condition).
## - RFC-0016 INT-96 (755->756, renumbered from 816 at landing): the seven recursive definitions of the symbolic `filter`/`map`/`sort`/`isSorted` lowerings (`__hofnone`, `__hofcnt`, `__hofnth`, `__srtnan`, `__srtok`, `__srtrank`, `__srtfind`) carry the RFC-0005 S8bi fuel: a last `fuel` argument, its measure plus one at each call (`n + 1` for a count, `len - j + 1` for a climb to `len`), one less per unfolding, out only where the definition's own base case already holds (same value), so no real evaluation reaches it. `hofFilterRoots` matches the count at arity 2 and the index at arity 3. No verdict changes; key bytes do not change, but the emitted Z3 terms do.
## - RFC-0016 PRC-05n (756->757, renumbered from 815 at landing): an `mpairs` view held past a key removed from a Table of two or more entries no longer declines. Nim's `del` (`delImplIdx`) empties the slot and backshifts its probe cluster, so the view's slot then holds one present entry or none, which hangs on the hash layout: the walk takes either (`mkTabSlotHeld`, `iekTabRemovedSince.trHeld`, `Ex<THd:`), a free choice replay-gated under `feTableIterOrder` (a candidate Nim's layout does not reach declines; an `sxUnsat` holds). The view tracks the key of the entry its slot holds (named by a free enumeration of the keys); a write through it is a store to that key, and on the emptied slot leaves the Table alone. A Table left with no entry is exact at any size (the view reads zero), in the loop and in a callee holding the view. An OrderedTable keeps the one-entry reading. Verdicts change: `feUnsupportedOp` -> `sxSat` (replayed) / `sxUnsat` / `feTableIterOrder` declines. Key bytes change for a view's loop (the slot-key variable, the held test). Step 2 (same version): where the layout is known at parse time (W-19i's `tableWalkSim`, now taking `mpairs` over a plain Table keyed by an integer or a string literal; `tabslots.viewTrace`; a string key hashed by `genHashStr`, a port of `hashFarm` validated natively in `tsymex_0016_prc05n_farmhash`) the walk is Nim's order and the view's slot after each change is exact, selected by the iteration and the keys present; no `feTableIterOrder` taint there. A layout the trace cannot tell apart (a resize under the view, one key set with two slot contents in an iteration) keeps the free choice. Verdicts change (declines become `sxUnsat` / `sxSat`); key bytes change for an `mpairs` loop over such a Table. Step 3 (same version): a callee given the view, and a pointer to it (`addr v`), past a removal. The loop's gone state passes to the callee (`cViewAliases.goneName` / `lenName`, `bindViewAliases`), its value whether the emptied slot is its key's home; the key the holder's slot holds is per path (`viewKeyPrefix`, `slotKeyOf`). `syncAddrCells`'s removal fork is exact where the slot is told without the hashes (the key kept; the Table emptied; a one-entry Table's key put back on its home slot; a dead slot no key was put in), else the slot empty or holding one present entry under a fresh key (`__tabSlotKey`), replay-gated under `feTableIterOrder` (was `feUnsupportedOp`); a pointer's removal takes the same fork, each arm storing its memory. Verdicts change (two trusted wrong `sxUnsat` on a gone slot handed to a callee become `sxSat`); key bytes change for a call in an `mpairs` loop (`:gone=` / `:len=`). Step 4a (same version): `tableWalkSim` reads char literals, enum fields (a holey enum by its declared ordinal) and bool literals as keys, hashed as their ordinal (`hash[T: Ordinal|enum]`); takes `pairs`, `keys` and `values` over a string-keyed Table and `values` over any modelled one (the variable, as `keys`', not read after a change); and simulates `discard t.pop(key, x)` / `take` as `del` in the history and the body. Verdicts change (`feTableIterOrder` declines become `sxUnsat`); key bytes change for such loops (the walk's key literals in place of the free enumeration). Step 4b (same version): the layout is simulated only where the key's `hash` and `==` are the library's, read from the instantiated `[]=` / `del` / `pop` / `take` the program compiles (`simStdHash`, so Nim's own resolution and instance cache decide); a key type with its own `hash` or `==` keeps the free choice. Verdicts change (three trusted wrong `sxUnsat` under a key's own `hash` become `feTableIterOrder` declines); key bytes unchanged. Step 4c (same version): `tableWalkSim` reads through a call in the loop body handing the Table to a non-generic top-level routine of its module (`simCall`: the Table given once and directly, no other actual naming it, no `return` / `raise` / `yield` / `try` / `defer`, no recursion), a formal given a key literal or the loop key reading as it (`simBinds`); and simulates `clear` (`sskClear`, a trace through one not exact). Verdicts change (`feTableIterOrder` declines on a view read after such a call become `sxUnsat`); key bytes change for such loops. Step 4d (same version): a call given the view carries the loop's simulated trace into the callee (`cViewTraces`, `CallFrameCtx.viewTraces`), so `syncAddrCells`'s removal fork reads the slot by the iteration and the keys present, as the loop's `reload` does; a state records whether its statement reset the slot (`ViewState.reset` / `resetCall`: `clearImpl`, or `delImplIdx` emptying a slot a key had filled; a call's changes are one statement of its caller, `sskCall`), which replaces step 4c's not-exact rule for `clear`. A `clear` leaves the view zero, in the loop and in a callee (`CellProducer.clears`); past a call not given the view a dead slot may have been reset (a free choice, replay-gated, unless the trace says); a callee given the view by a `var` formal hands its gone state and slot key back (`viewStateBack`, `viewTrackedName`), and the loop derives nothing after it. A routine whose value is its last expression (`result = (stmts; e)`) reads as its statements (`simBody`). A closure capturing the Table takes no simulated layout (the statement making it names the Table: `tsymex_0016_prc05n_capture`). Verdicts change (trusted wrong verdicts on a dead slot written through the view -- kept past a `clear`, zeroed past a callee's write, kept past a call filling and emptying it -- become exact; `feTableIterOrder` declines on a view read in a callee become `sxUnsat`); key bytes change for a call carrying a trace (`trace`) and for an `mpairs` loop (the tracked flag). Step 4e/4f (same version): a Table or HashSet routine whose instance compares keys with a `==` the program declares (`tabKeyEqForeign`: an instantiated `tables.nim` / `sets.nim` routine reaching a non-library `==`; a `{.borrow.}` `==` is followed to the routine it borrows) declines by name and halts, and so does a routine with a Table, HashSet or OrderedSet parameter whose key type's `==`, probed in the caller's scope, is the program's own (`tabParamsUserEq`, `symexTabEqProbe`; builtin key types too, as a module-local `==` for them is the one the instance calls); the walk holds keys by value, which is Nim's lookup only under the library's `==`. An `mpairs` / `mvalues` view of an OrderedTable used (read, written, handed to a call, or held by a pointer) past a `del` -- of a present or an absent key, a `pop` of a present key, or a call that may run one -- declines (`ordFreedDecline`): Nim 2.2.10's OrderedTable `del` rebuilds the store and destroys the old one; so does any Table's view past a store of the whole Table (not `clear`, which keeps the store and keeps its reading). Verdicts change (trusted wrong verdicts under a program `==`, on a HashSet of an enum, and on a freed view read as zero or re-read, become `feUnsupportedOp` declines; a `del` past which the view is not used, declined before, is exact); key bytes change for an OrderedTable `mpairs` loop (the freed flag). Step 4g/4h (same version): an `mpairs` view's simulated slot is selected by the loop body's statement too: the parsed body marks two positions per top-level statement `k` (`simPosMark`, `parseDeferList`: `2k` before `items[k]`, `2k + 1` after it), the trace's points carry the statement (`SimStmt.at`, `ViewState.at`), and `viewTrace`'s `byPos` gives each position its points (at `2k` the one the statement began at and its own; at `2k + 1` the last at or before it alone). `mutViewWriteBack` tracks the position each reload is at (`ViewPosTrack`; a reload that is its statement's last act, through a block's tail and each `if` arm, is after it), and a reload is exact where its position's points are told apart by the keys present (`clean`); a handler's or `finally`'s entry selects by the mark at run time; a body a lowering re-numbers keeps the per-iteration reading. Verdicts change (`feTableIterOrder` free choices on a key put back, and on a call resetting the view's dead slot to keys seen before it, become `sxUnsat`); key bytes change for a simulated `mpairs` loop (the position marks). Step 4i (same version): a reload whose result is dead takes no choice and is left out (`mutViewWriteBack`'s reloads are placeholders, read backwards for liveness): nothing reads the view, its slot key or its gone state before the next reload overwrites all three (exact at its position, every point there holding an entry) or the iteration ends, with no use between (only an assignment or `let` not naming them, an `if` whose conditions do not, a block, a loop-level `break`; a nested loop, a `try`, a call given the view and any other statement count as a use); only with the simulated layout at known positions, no pointer to the view, no OrderedTable freed flag. Exactness then needs `clean` only at live reloads. Verdicts unchanged in status (the dead choice was unobservable); `feTableIterOrder` free choices recorded on such paths are gone; key bytes change for a simulated `mpairs` loop with a dead reload.
## - RFC-0016 PRC-05n-b (757->758, renumbered from 820 at landing): an `mpairs` loop over a plain Table whose body branches on a condition `tableWalkSim` does not decide (one on a parameter) no longer loses its simulated layout. PRC-05n-b: such an `if` (its condition calling nothing, `pureIndexExpr`, and reading neither the Table nor the view; in the loop's own body, not a callee's) splits the trace (`SimStmt.guarded`, `SimArm.open`): `viewTrace` runs one walk per path through the outcomes (each arm, or the fall-through; a decided arm still decided per path), depth first, each point carrying its path code (`ViewState.code`, one base-16 digit per split `if` run, the outcome's index plus one); the paths must yield the same keys and their visits together stay within `tabSimMaxVisits` (64), else no trace (the free choice, as before). On a split trace a loop-level `break` ends its path's walk (`sskBreak`). The parsed loop records the outcome taken in a path-code variable (`simGuardMark`: each such `if`, found by line info and shape, assigns it at the start of each arm and of an added fall-through `else`), and a reload selects the trace's points by it too; positions on different paths are told apart by the code (`clean`), a callee given the view still compares every two points. An arm's entry is a point (the slot as it stands under the new code). A split `if` the parse did not instrument leaves the loop's reloads the free choice. Verdicts change (`feTableIterOrder` free choices on a read reload past an undecided `if` become `sxUnsat` / `sxSat`); key bytes change for an `mpairs` loop with such an `if` (the path code, the break-bounded walk); loops without one are unchanged.
## - RFC-0016 PRC-05l-b (758->759, renumbered from 830 at landing): a by-value Table slot view is handed on, and an `mpairs` / `mvalues` loop variable is passed by value, as Nim passes the formal. A direct call records, for each by-value object, tuple or array formal whose actual is the caller's own formal or a `for` variable, in a call also handing an actual to a `var` formal, whether Nim passes it by address (not on the copied allowlist, `typeCopiedByValue`, as `tableViewPeer` decides) or copies it (`IRStmt.cFormalPass`, `formalPasses` in `dsl_parser.nim`). `bindViewAliases` carries a frame's slot view (a PRC-05l by-address formal, or a `var` view) into a by-address formal as the same slot (`byAddr`), through any number of hops, and into a copied formal as the copy taken at the call; `markViewAliases` sets `byAddr` on an `mpairs` view handed to a by-address formal. A by-value view of a formal recorded as neither keeps the named decline. Verdicts change: `feUnsupportedOp` ("the view by value (not modelled for a ...)") -> exact (native c and cpp, `tsymex_0016_prc05l_tableview`). Key bytes change for a call carrying `cFormalPass` (`pass<i>:byaddr` / `pass<i>:copy` in its `St<Cl:` views) and for an `mpairs` view passed to a by-address formal (`:byaddr`).
## - RFC-0016 INT-100 (759->760, renumbered from 825 at landing): an `if` arm holding a Table key enumeration (`isTabKeys`, `armEnumeratesKeys`) is always checked for feasibility before it is walked, as a declining arm is: its key terms join the run-global key registry (`containerCard.tabKeys`) every later query carries (byte facts and the quadratic `distinctPresentCount` cardinality fact). PRC-05n's slot-held arm (a fresh enumeration per reload) was walked unchecked on dead paths, so `sWriteAfterDel`'s registry grew from 7 key terms to 81, its queries went `unknown`, nothing was pruned, and each of three labels ran to the walk work cap (`tsymex_rfc0005_s8cn_views_b` killed at 900 s). Verdicts change (`sxUnknown` at the work cap becomes the exact `sxSat` / `sxUnsat`); key bytes unchanged.
## - RFC-0016 PRC-05n-c (760->761, renumbered from 840 at landing): PRC-05n-c: an undecided `if` (on a parameter) inside a routine a simulated `mpairs` body hands the Table to no longer drops the loop's simulated layout; the call site records the routine's outcomes in the path code before the call (`simShadowIR`, the conditions over the call's actuals: only copied scalar formals, literals and constants compared, every actual free of side effects, no `try` / `defer` in the body), and a split arm calling a routine was already exact. Key bytes change only for such a loop (the recording statements); every other program keeps its bytes.
## - RFC-0016 PRC-05n-d (761->762, renumbered from 850 at landing): a reload of an `mpairs` view inside an `if` arm of a simulated body, past a key removed and put back in the arm, no longer takes the free choice. Each statement of an arm that changes the Table has two positions of its own (`SimArm.sub`, numbered past the body's top-level statements, whose numbers are unchanged), marked by the parsed arm (`parseArm`, `simPosMark.arms`); the trace gathers each arm statement's points as the arm runs (the point it began at, its own, the last at its end), so a statement of an arm the path does not take adds none, and the top-level statement keeps only the points no arm statement is under. Two arm lists alike (line info and shape) keep step 4h's reading; an arm list the parse did not mark leaves the loop's reloads the per-iteration reading. Verdicts change (`feTableIterOrder` free choices at such a reload become `sxUnsat` / `sxSat`); key bytes change only for a loop with an arm that changes the Table (the arm's position marks).
## - RFC-0016 INT-102 (762->763, renumbered from 855 at landing): a label in a callee handed a Table slot by `var` (PRC-52) no longer declines the call. The label reaches the marker runtime's global proc value `symexHitSink` (S8ct), which the slot check read as a closure the callee reaches through a global ("the callee reaches a closure through `symexHitSink`"); a global declared in `markers.nim` (`declaredInMarkers`) is exempt, every other reason kept (a program proc value reached by name still declines, and is now named: the last proc-typed global used to win). Verdicts change (`feUnsupportedOp` -> exact); key bytes unchanged.
## - RFC-0016 INT-104 (763->764, renumbered from 870 at landing): a label in a lambda's body no longer makes the S8bh reach (`lambdaOuter`) everything. The label reaches the marker runtime's globals (`symexCapture`, and `symexHitSink`, whose proc type read as `*`); `lambdaEffects` skips a global declared in `markers.nim` (`declaredInMarkers`), as INT-102 did for the PRC-52 slot check. Verdicts change (a global handed by `var`, or a shared by-value actual, to a lambda holding a label: `ceCaptureByRefUnmodelled` -> exact); `;outer=` key bytes change for such lambdas.
## - RFC-0016 INT-103 (764->765, renumbered from 865 at landing): the PRC-05n step 4e parameter scan (`tabParamUserEq`) for a Table or HashSet whose key type's `==` is the program's own reads through a type alias: an alias of a seq or an array (`seq[Table[K, V]]`), an alias of the Table itself (its declaration, which `getTypeImpl` skips past to the Table's object) and an instance of a generic object (`Box[K]`, its fields, not only its arguments). Each was read as holding no Table, so the key's program `==` went unseen and `sxSat` was trusted (fail-open); a generic alias instance (`GTab[K]`, already declined as a parameter type) and a type implementation the scan does not read now decline by name. Verdicts change (a trusted `sxSat` becomes the `feUnsupportedOp` decline); key bytes unchanged.
## - RFC-0016 PRC-53f (765->766, renumbered from 835 at landing): the member last written of a multi-variant (cpp, `VariantAxisSym.active`) goes with the value where PRC-53d declined it (`divergedActive`, `feUncheckedDiscBytes`): a `ref` cell keeps it per axis (`multiActiveStore` / `multiActiveLoad`, each axis view's own `__@act.<disc>` / `__@acton.<disc>` heaps, `activeHeapKeys`; the views shared one pair before, so one axis's unchecked write through a ref fixed the member every axis read back), and a callee's result carries its exit's (`orderedLike`). The whole store `r[] = o` of a multi-variant is no longer `seUnsupportedCompoundSortLeaf` (a constructor's untyped literal of a narrower field is held at its width, `conformIntParts`) and carries the byte image (c) and the members (cpp); the whole read loads them. A multi-variant stored as leaves alone (a seq element, a part of a tree cell, a table value) fits its slot (`conformSV` holds a constructor's literal at its width) and carries each tracked axis's member in two ghost leaves (cpp, `multiGhostAxes`: `@acton`/`@act`, a fresh array all off) and, read back, the byte image of its slots (c, `multiTopsImage` over indeterminate bytes); only a moved member of an axis with an `else` arm still declines at the leaf store. A nested `case` part is tracked too (`multiAxisActiveTracked` no longer excludes it; its own ghost leaves): an access to it where a parent's member is not the branch it is declared in (`parentActiveOut`) is a read through an inactive member (`ubInactiveVariantField`) or, a write or a nested discriminator write, declines `feUncheckedDiscBytes`; a nested field write makes each parent's member the branch holding it (`multiFieldStore`). An object type whose one pragma is `{.packed.}` is admitted whatever its shape (it was only one of a single `case` part): a plain one's layout reads are the compiler's offsets and sizes (`cFieldOffsets`, `viewLeaves`), and `multiVariantLayout` derives a packed one of several or nested `case` parts at alignment 1 (it declined any pragma). The type pragma walk (`typePragmaHit`) reads every declaration of an alias chain (`typeDeclChain`): an alias's own declaration carries none of its target's pragmas and `getTypeImpl` skips past it, so a local of an alias of a `{.union.}` type was admitted and its verdict trusted (inherited from the integration tree); it declines `pragma:type/union` as the type does. Verdicts change (declines become exact or `ubInactiveVariantField`). No key bytes change.
## - RFC-0016 PRC-05r (766->767, renumbered from 860 at landing): a `lent` loop (`items` over a seq) whose body writes only ELEMENTS of the seq is PRC-05a's read-again view (the variable is the element's location) also when the write is made by a callee that reaches the seq by name (`calleeStoresElementsOnly`, transitive: no resize, whole assignment or `addr`), through a pointer (the read-only table on `rrLentView`: every store through a pointer, in the body and its callees, is into an element, row `lentview/elem-store`; any other shape reads its `lent/` row), or to a `var` formal only the body's own uses reach (`formalOnlyAlias`); before, each declined `feUnsupportedOp` "memory". `pairs` over a global a callee stores elements of binds the copy Nim makes (`copyViewApplies`; no cursor from a global).
## - RFC-0016 INT-106 (765->866, a placeholder number): a parameter (or any type) that is a GENERIC ALIAS instance (`GTab[int]` of `type GTab[T] = Table[T, int]`, a two-parameter `GT2[K, V]`, a seq alias) is the type it names, the alias's parameters replaced by the instance's arguments (`instantiateGenericAlias`): the type bridge classifies the instantiated target, and the Table-key `==` scan reads its key type, so a user `==` there declines by the scan's name. Verdicts change: such a parameter was `feUnsupportedParamType` (sxUnknown) and is exact, or the scan's `feUnsupportedOp` decline for a program `==` key. Key bytes unchanged. Also (same bump): a bare `seq[T]` alias body names its parameter as an `Ident`, which the substitution now replaces (a `MySeq[int]` local or parameter was a `seq` of an unsupported `T`), and a Table or HashSet witness asks for the smallest table the path allows (`boundWitnessLens`: `size <= named keys`), so a table no term sizes renders without fill keys.
## - RFC-0016 PRC-05t (768->870, a placeholder number): `inc`, `dec` and `swap` on an element of a seq reached through a `ref` or `ptr` to it (`inc(p[][k])`, `inc(p[][k], n)`, `swap(p[][k], t)`) are the read and the store of the element, through the plain assignment's own arm (`readWriteTarget`; the index evaluated once, the overflow check of `inc` as on a local): exact where each was `feUnsupportedOp` "`inc` on this receiver is not modelled". Verdicts change; key bytes do not.
## - RFC-0016 PRC-05s (769->875, a placeholder number): `pairs` over a MODULE-LEVEL seq whose element holds no counted reference (`typeHoldsRef`) is exact when the body's callee resizes, reassigns or `setLen`s the seq (`namedOnlyAlias(globalCopy)`, `copyViewApplies(seqPairs)`): Nim's cursor inference never borrows from a global (`aliasanalysis.isAnalysableFieldAccess` refuses `sfGlobal`), so the variable is a copy that survives the write (a view would read freed or out-of-range storage); `feUnsupportedOp` "memory" before. A local, an inline iterator's formal and an element with a `ref` field keep the decline (PRC-05v).
## - RFC-0016 PRC-39 (770->879, a placeholder number): a local `{.cursor.}` is the non-owning alias of its source's storage Nim makes, not a copy. `rewriteCursorLocals` spells a provable cursor as its source before the walk (a declaration over a plain local or global `seq`, or a local `ref`, the uses of the cursor rewritten to the source's name, a cursor of a cursor through the chain; a cursor of a type with no destructor is a plain copy, the pragma dropped), so a write to the source reads through the cursor and a write through the cursor shows in the source (native c and cpp, orc; refc, refused at import, ignores the pragma on a seq). A source moved while the cursor is in scope (a resize, a reassignment, a callee or pointer that may), a cursor itself resized, passed as `var`, copied or captured, a write through a cursor of a `let` or module-level source, a `string` (a literal-backed payload is copied at the first write), an aggregate, field, element or formal source, and a module-level `ref` source keep a decline that names the shape (`feLocalPragma`, one message per shape): natively the cursor then dangles or shares a part the model does not hold. The pragma axis row `local/cursor` is read, no longer declined. Verdicts change: `feLocalPragma` -> exact for the admitted shapes (`tsymex_0016_w1b_localpragma`'s two cursor pins). No key bytes change.
## - RFC-0016 PRC-05u (769->874, a placeholder number): `inc`, `dec` and `swap` on a character of a string reached through a `ref` or `ptr` to it (`inc(p[][k])`, `inc(p[][k], n)`, `swap(p[][k], p[][j])`, `p: ptr string`) are the character's read and store through the plain assignment's arm (`readWriteTarget` admits a string pointee; `iekStrSetAt`): exact where each was `feUnsupportedOp` "`inc` on this receiver is not modelled". The `char` ordinal bounds (`ordStepBounds`) keep a step past '\255' or below '\0' an `OverflowDefect`; the index is checked. Verdicts change; key bytes do not.
## - RFC-0016 INT-112 (874->878, a placeholder number): `inc` and `dec` of a character of a string (`inc(s[i])`: a local, a `var` parameter, a global, or through a `ref` or `ptr` to it) write through the character's address, which makes no copy first (`[]=`, `add` and `setLen` do), so on a string still on a literal's shared read-only bytes the write is a SIGSEGV natively. The step is made only on a string the walk knows owns its memory (`iekStrOwned`, `ownBit`: owned is known, or a term the path decides); the literal side, and a string of unknown provenance, decline by name (`feUnsupportedOp`), as a `var char` actual does (SND-STRLIT, `bindVarLocs`). A local string's character is a `readWriteTarget`, so a local `inc`, `dec` and `swap` of one are modelled (they declined). Verdicts change (PRC-05u's pointer shape on a literal: `sxSat` -> decline; local shapes: decline -> exact on an owned string); key bytes do not.
## - RFC-0016 PRC-38 (769->877, a placeholder number): a generic exception object type is identified by its full instantiation, with ancestry from its declared base (`genericExnInstId`, `recordGenericAncestry`, `dsl_parser.nim`): `G[ValueError]` is the id `G[ValueError]`, linked to `G`'s declared base with `G`'s parameters replaced by the arguments (`type G[T] = object of B[T]` makes `G[int]` a `B[int]`; a concrete base is itself), so `except G[int]` catches only `G[int]` and its descendants, `except B` and every ancestor of `B` catch all instantiations, and `except CatchableError` / `except Defect` decide by the declared chain. A generic alias instance (`type A = G[int]`) is the instantiation; a declaration the parse cannot read (a generic alias, a static argument) stays `eeUnknownExnType`. Verdicts change (CR-A's decline cells are exact); key bytes change for a program whose handler or raise names a generic exception instantiation.
## - RFC-0016 INT-123 (770->884, a placeholder number): a `sort`/`sorted` of a seq the walk reads by the library body (a comparator `orderModelOp` does not admit, an element kind with no model) is split before the walk (`symLenSortWalked`, `symLenSortArm`, the `lenSortClosed` order op): the walk where the length is one value on the path (`lenFixed`) or the path bounds it by `sortUnwindMaxLen(maxLoopUnwind)` (the longest length whose merge-sort loops close with the solver's margin: 4 at the default 5), and elsewhere a halting decline `beBudgetExhausted` (`algorithm.sort/symbolicLength`, message names `maxLoopUnwind`) taken at the call, as the float NaN arm does. The walk met the unwind bound on every path of a free length and spent the whole `walkRLimit` (1e9 units, 380 s on c, past 900 s on a loaded host) on the nested unrolls before it ended; a bounded length past that reach ended unknown after a walk of minutes and now declines at once. Key bytes change for programs calling them.
## - RFC-0016 INT-124b (773->885, a placeholder number): a term over numerals only is built as its value (`smt/groundfold`). `binBV` (`+ - * and or xor shl`), `divBV`/`modBV` (a nonzero divisor), `cmpBV`/`eqBV`/`neBV`, the Int `+ - *` of `arithInt`, `iteSV` on a literal condition (its arm), and `svIntToBV` of an Int numeral fold with width-correct wraparound and SMT-LIB signed/unsigned division and shift semantics; a zero divisor, an Int result past int64 and any symbolic operand build the term as before. The loop counter `i + 1` of an unrolled loop was `(bvadd (bvadd 0 1) 1)` under `ite` and `ubv_to_int`, which every query's per-root preprocessing re-walked (`tsymex_0016_prc42h_orddollar_undecided`'s `e8`: 323 solver-reaching `loopArmInfeasible` queries, 234 of ~240 s in Nim-side walks of those terms). Query and cache-key bytes change; no verdict does.
## - RFC-0016 INT-125 (774->887, a placeholder number): the PRC-05a read-again view of a `lent` loop (`items` over a seq, the variable the element's location `c[k]`) applies only where the by-value walk would decline the loop (the body may write the seq and the variable is read after: `lentLoopWhy`). A body that writes nothing kept the view, and its `=dup` sink sites (`dTake(o)` over `o`) read `c[k]`, which `parseDupSite` does not model, so the route proof opened every global (`feGlobalRouteUnproved`, `sxUnknown`) where the walk of a local variable is exact. Verdicts change: `tsymex_0016_prc51_dupfield` s9 (`var s`, `for o in s: dTake(o)`), `sxUnknown` -> exact; key bytes change for such a loop.
## - RFC-0016 INT-117 (774->886, a placeholder number): `inc`, `dec` and `swap` of a character of a string held in an object field (`inc(o.f[i])`, a ref object's, a nested one) or in an element of a seq variable (`inc(q[k][i])`) are the character's read and store through the plain assignment's arm (`readWriteTarget`), guarded as INT-112's string step is (`iekStrOwned`): owned is stepped exactly, a literal's string (native SIGSEGV) and one of unknown provenance decline by name. A `seq[string]` element read now carries the element's ownership (`seqElemOwned`: `sbOwned`, or the ownership term) as an object element's strings do. Verdicts change (`feUnsupportedOp` -> exact on an owned string, a named decline on the rest); key bytes do not.
## - RFC-0016 INT-126 (778->888, a placeholder number): `s[i] = c` over a string of unknown length takes the char as a one-char string spliced at `i` (`strSetAtValue`, the form PRC-05g-d uses) when the char term reads an array (`select`) or holds a lambda, not the `seq.mapi` lambda over `s`. A char read out of a seq's string (`q[k][0] = q[k][0]`, then `inc(q[k][0])` at a symbolic element index `k`) made the lambda's body read the seq's data array, and once the string was stored back into that array Z3 refused the query ("Formulas should not contain unbound variables", `beSolverUndef`). Verdicts change: those shapes `sxUnknown` -> exact, a seq of objects' string field at a symbolic element index too; a char term that reads no array keeps the `seq.mapi` form. Key bytes do not change.
## - RFC-0016 INT-128 (778->890, a placeholder number): a `var char` actual of a string's element (`bump(h[k])`, `proc bump(c: var char) = inc c`) is written back. The read-only scan of a `var char` formal (`charFormalReadOnly`) took a use of the formal as the argument of ANY call as a read, so `inc c` / `dec c` / `swap(c, d)` made the callee read-only: no copy-out, and no ownership decline for a literal-backed string. A use handed to a `var` formal of a routine (a user routine's, or a magic's by its type, `calleeFormalIsVar`) is a write. Verdicts change (a false `sxUnsat`/`sxSat` on an owned string -> exact; a literal-backed string, natively a SIGSEGV, `sxSat` -> a named decline); key bytes do not.
## - RFC-0016 INT-129 (780->891, a placeholder number): `setLen` of a string literal to a numeral length past it (`newString(2)` is `setLen("", 2)`) is the ground string, the literal then NUL bytes (up to 64), not a fresh leaf bound to the literal and a NUL pad by two facts. Every later byte of a `newString` read, store or `inc` was a `substr`/`str.at` over a free string Z3 had to search; the K8c `orNew` string shapes spent seconds per query there. A concat of two literals is likewise one literal, not a `str.++` term. Query bytes change (a leaf and two facts drop out); verdicts do not.
## - RFC-0016 INT-116 (781->892, a placeholder number): a write into a string still on a literal's read-only bytes is the nil-dereference crash (`mkCrash`, the HRV-07g channel: `crashRaise`, `sxRaised(NilAccessDefect)`, never replayed in-process), natively a SIGSEGV no `except` or `finally` sees. It declined `feUnsupportedOp`. `inc(s[i])` / `dec(s[i])` of a character (and so of a `var string` formal's), and a `var char` actual of a string's element whose callee definitely writes the formal as its last statement with no `return` (`varCharFormalWritesLast`), take the crash after the callee returns, when `iekStrOwned` "literal" holds (the string's buffer is known `sbLiteral`; unknown provenance still declines, as does a callee that only may write). Verdicts change: `tNilAccess` finds it, a label behind it is `sxRaised`. Key bytes change for such a call (mode `strcharw`, a new `iekStrOwned` op). (781->892, a placeholder number)
## - RFC-0016 INT-118 (782->893, a placeholder number): whose memory a string behind a `ref` / `ptr` holds (`strOwnWrite`, `strOwnRead`) is kept in the path's `heaps`, as two arrays beside the string heap (`strOwnKey`: the ownership bits; `strOwnValKey`: the string heap as it was when they were stored), not in a side table of the path. Every carry of the heaps already made (a callee's exit, a merge of exit paths, a join of arms, a fork) now carries it, and a heap another store changed leaves the snapshot behind, which makes the record unread, as before. `inc(p[][i])` after a callee's write through the pointer steps exactly on an owned string and is the native crash on a literal's, where it declined as unknown. The retired `Path.strOwn`, `callerStrOwn` fields are gone. Verdicts change (declines become exact or `sxRaised`); key bytes change only where a path holds an ownership record (the extra heaps).
## - RFC-0016 INT-135 (783->894, a placeholder number): a string's ownership behind a `ref` is known only for the cells a modelled store recorded. The ownership record (`strOwnWrite`) gained a third array beside the bits and the snapshot, `strOwnKnownKey` (a ref to Bool array, false everywhere but at the recorded cells), and the bits start from a constant false array, not the free `ownin_<key>` constant: a read of another cell of that heap (a parameter's ref, a ref made before the store) was an unconstrained bit the solver could set to the literal side, a crash verdict for a string whose provenance the walk does not know. `strOwnRead` answers only where the known flag of the cell folds to true, else the ownership is unknown (a decline). The short-circuit join (`mergeJoinPaths`, `heapMetaExtends`) takes a missing record on the skip side as nothing known, so a body that makes the first record still joins. Verdicts change (a false crash becomes a decline); key bytes change where a path holds an ownership record (a third array).
## - RFC-0016 PRC-54 (784->895, a placeholder number): a `{.cursor.}` over a string (`rewriteCursorList`) walks the rest of its scope as a branch on the source's payload provenance (`iekStrOwned`): known literal-backed, the cursor is a plain copy local (a write through either name copies first); known owned, it is spelled as the source (an alias); neither, the path halts with the `feLocalPragma` decline. A resize of the source or the cursor keeps the decline (PRC-57). Verdicts change (`feLocalPragma` -> exact); key bytes change for a body with a string cursor.
## - RFC-0016 INT-136 (784->896, a placeholder number): a crash a path reaches AFTER a label target marks the witness unsafe. The whole-run gate's second walk (`verifyTailDefined`, past the label under the witness's pins) records a `crashRaise` a feasible path reaches (`WalkCtx.tailCrash`), and the claim is `witnessUnsafe` (winner and replay-confirmed candidate alike). Before, a write into a literal's bytes after the target (INT-116, INT-118) was a trusted `sxSat` whose witness hits the target and then dies natively. Verdicts change (such a label claim is untrusted, not host-runnable); no key bytes change.
## - RFC-0016 PRC-55a (785->897, a placeholder number): a `{.cursor.}` over an object, tuple or array built of scalars alone (`cursorPlainType`: no string, seq, ref or routine leaf, no base type, no record case) is a plain copy, as a scalar is: the pragma is dropped and the local keeps its own bytes (a write to either name stays in that name; probed natively on c and cpp). An aggregate with a managed leaf keeps its decline (PRC-55b). Verdicts change (`feLocalPragma` -> exact); key bytes change for a body with such a cursor.
## - RFC-0016 PRC-57a (787->898, a placeholder number): a source seq or ref moved (resized, reassigned) after a `{.cursor.}`'s last use no longer declines "dangles" (`cursorLiveRest`, `dsl_parser.nim`): the move proof reads only the statements up to and including the last that names the cursor (a statement is atomic, so a loop whose body uses the cursor and moves the source still declines). Verdicts change (`feLocalPragma` -> exact); key bytes change for a body with such a cursor.
## - RFC-0016 PRC-58 (898->899, a placeholder number): a `{.cursor.}` over a seq passed as a `var` actual of an element-only callee (already exact: `mayResizeSeq` reads the callee), copied (`var d = c`, `let e = c`: a real copy) or in a scope that calls a nested routine naming neither the cursor nor its source (`cursorNeutral`, `cursorNestedBenign`, `dsl_parser.nim`) no longer declines "cursor is resized". A resize through the cursor, a resizing `var` callee and a capture of the cursor or the source keep the decline. Verdicts change (`feLocalPragma` -> exact); key bytes change for a body with such a cursor.
## - RFC-0016 PRC-59 (899->900, a placeholder number): a write through a `{.cursor.}` over a module-level or `let` seq, and a cursor over a module-level `ref` no routine reached from its scope reassigns, are exact. The by-name effect summaries (`calleeOuterSyms`, `calleeStoresElementsOnly`, `calleeMayResizeGlobal`, `mayResizeSeq` through a `var` formal) read a routine's body with its cursors spelled as their sources (`aliasSpelledBody`, `dsl_parser.nim`), so a cursor's store in a callee is a store to the global. A cursor of a `const` seq and a module-level ref a callee may reassign keep named declines. Verdicts change (`feLocalPragma` -> exact); key bytes change for a body with such a cursor.
## - RFC-0016 HRV-21f (899->901, a placeholder number): `raise e` of a `var` local of `ref` exception type that no static scan names (a callee wrote it through a `var` argument, a nested routine wrote it) reads the run-type tags its cell holds (`exnHeapRaise`, `dsl_parser.nim`): a choice over the static type and every exception type a constructor has allocated so far whose chain extends it (`recordExnAlloc`, `ParseCtx.exnAllocs`), each selected by its tag levels below the static type and then the sentinel. A cell no candidate names, or a nil one, ends its path declined by name (`eeUnknownExnType`, a decline marker, not a raise of the unknown type: the walker checks an arm that only declines, so a cell some candidate names never taints the run). An address passed on (`rcAddrPassed`) stays declined (`feUnsupportedOp`, `addr` of a `ref` local), as do the whole-object header write and the cast (HRV-21g). Verdicts change (`eeUnknownExnType` -> exact); key bytes change for a raise of such a local.
## - RFC-0016 PRC-56 (790->902, a placeholder number): a `{.cursor.}` over a call result or constructor of a seq or ref (a plain local: the owning temp lives to scope end; a `var` or `lent` return stays declined), over a seq or ref field path of a value-rooted local (`cursorPathReason`: spelled as the path, a sibling write moves nothing, a write to the path or a prefix dangles), over an element with a literal or unwritten local index (`cursorElemReason`: spelled as the element, the bind kept as `discard base[idx]` so IndexDefect still raises at the bind) and over a by-value formal that nothing in scope can write (`cursorFormalReason`) is exact. A field path through a ref, a pointer or a variant object stays declined (a nil base is a SIGSEGV natively). Verdicts change (`feLocalPragma` -> exact); key bytes change for a body with such a cursor.
## - RFC-0016 PRC-57b (792->904, a placeholder number): the callee-reach check of a seq cursor (`namedOnlyAlias`, in `cursorReason`, `cursorPathReason`, `cursorElemReason`) reads only `cursorLiveRest`, the cursor's live range (PRC-57a), so a callee that resizes or reassigns the cursor's module-level source after the cursor's last use is no dangle (probe P7 `dead=3`); `feLocalPragma` "reached by a callee" before. A call before a later use keeps the decline. Verdicts change (`feLocalPragma` -> exact); key bytes change for such a cursor.
## - RFC-0016 PRC-59b (792->904, a placeholder number): a store through a `{.cursor.}` over a `const` seq is the native crash (`mkCrash("NilAccessDefect")`, `crashRaise`, `sxRaised`; the payload is static read-only data, probe P10 SIGSEGV), not a named decline. `rewriteCursorList` makes the cursor a copy local and follows each statement-level `c[i] = v` with a planted `nelliCursorCrash()` (index check and operand first, as natively); a read is the constant. A resize, `var` pass, capture, routine declaration or other write through the cursor, and a string `const`, keep the decline. A crash after a label marks the witness unsafe (INT-136). Verdicts change (`feLocalPragma` -> exact / `sxRaised`); key bytes change for such a cursor.
## - RFC-0016 HRV-85h (791->903, a placeholder number): an `OrderedTable` is a heap cell value (`heapCompoundTy` takes `ordTabSeqCellTy`): held leaf-split with its insertion order on the two leaves a seq element's rides, so a tuple holding one, behind a `ref`, a `ptr` or a parameter, is read and stored exactly (`b.q[0][k] = 1`); and a `var` formal handed a module-level variable the callee also names is that variable (`varGlobalAliasBinds`: the callee is specialised with the formal spelled as the global, key `#vgalias`, no copy-out), so a write by either name is seen through the other and a pointer to the global written by name in the same statement is exact. Verdicts change (`heUnsupportedPointeeRead` / `feUnsupportedOp` -> exact); key bytes change for a type holding a heap-held `OrderedTable` and for a call with a `var` formal over a global its callee names.
## - RFC-0016 PRC-56b (793->905, a placeholder number): a `{.cursor.}` in a routine whose body ends in a bare expression is rewritten (the typed body is a `StmtListExpr`, which `rewriteCursorLocals` did not read; it kept the "no initialiser, or not in a statement list" decline); a cursor over an element of an ARRAY of seqs, and over an element whose index is any side-effect-free `int` expression of literals and local variables (`cursorIdxSyms`, each local not written while the cursor lives), is exact (`cursorElemReason`); a cursor over a by-value formal stays exact across a call of a top-level routine that names no module-level variable and is given only scalars not naming the formal (`callMayReachOuter`). A field cursor over a NIL ref is the native crash already (the initialiser is walked as a nil dereference, `mkCrash("NilAccessDefect")`, judged by `runCrashForm`): pinned, no code. Verdicts change: `feLocalPragma` -> exact for these shapes. No key bytes change.
## - RFC-0016 PRC-55d (795->906, a placeholder number): a `{.cursor.}` over a type with a user lifecycle hook (`=copy`, `=sink`, `=dup`, `=destroy`), or holding one, is exact (it declined "lifecycle hook", PRC-55c). Natively the cursor is a bitwise copy that runs no hook at the bind and no `=destroy` at scope end; the kept plain local is bound without one, so a counting hook reads `copies == 0 and destroys == 0`, while a plain `var c = o` reads `copies == 1`. Verdicts change (`feLocalPragma` -> exact); key bytes change for such a cursor.
## - RFC-0016 PRC-55b (796->907, a placeholder number): a `{.cursor.}` over an object, tuple or array that holds managed memory (`cursorAggReason`, `cursorAggMap`, `dsl_parser.nim`) is exact per leaf: the local keeps a copy of the source (a plain leaf is its snapshot) and each use of a seq, ref or string leaf is spelled as the source's own path, after the PRC-56 field-path proof for that leaf; a string leaf forks on PRC-54's provenance. A whole use of the cursor or of a part, an unknown leaf and a moved source decline by name. Verdicts change (`feLocalPragma` -> exact); key bytes change for a body with such a cursor.
## - RFC-0016 HRV-13e (797->931, a placeholder number): `raise newException(T, s)` with a symbolic `s` (a parameter, a global the walk models, a `&` of those) carries its message exactly, where it was a free string read as `feExnMsgUnheld`. The raise lowers `s` on its path (`Path.raiseMsgTerm`, one more field `forkPathTaintPrimitive` copies), and the handler or the `finally`'s raised walk that takes the path binds the in-flight record's string `__exnMsg#<id>` to it (a pc equation, `ExnRecord.msgBound`), so `getCurrentExceptionMsg()` and `e.msg` there are held and no longer degrade. Only an explicit raise sets the term: it is cleared where the handler takes it, an implicit defect never carries one, a `finally`'s re-routed raise re-attaches the original, and a re-raise (`raise`, `raise e`) carries the bound record's string. The message is evaluated before the raise, so a raise inside it is drained like any expression's. Verdicts change (a trusted verdict where a candidate was); key bytes change for a raise whose message was not a literal.
## - RFC-0016 HRV-13e item 2 (931->942, a placeholder number): a pure value-level `if` expression (one condition, an `else`, each arm one `let` of the result temp, no preamble: `IRStmt.ifValue`) is one `ite` in the concolic follow walk (`mergeValueIf`, two `mergeJoinPaths` joins), not a recorded decision, so a flip may choose either arm of a combining function's own `if` while it reaches a gate behind the function's value. The explore walk is unchanged. Verdicts change in the concolic assist only (a gate behind such an `if` is solved, where each flip kept the followed arm); key bytes change for a body with such an `if` (`St<Iv:`).
## - RFC-0016 HRV-13e item 2 (942->943, a placeholder number): the value join covers an `elif` chain and an ordinal `case` expression (`markValueIf`, `mergeValueArm`): each is nested `ite`s in the concolic follow walk, folded right to left through the same two `mergeJoinPaths` joins per arm; a string or other non-ordinal selector, a later condition the replay does not decide, or an inexact join keeps the decision path. Verdicts change in the concolic assist only; key bytes change for a chain or `case` expression whose arms are each one `let` (`St<Iv:`).
## - RFC-0016 HRV-13h (943->944, a placeholder number): the concolic replay's branch outcome (`followBranchOutcome`) is asked again under the path's `pc` when the pins leave it open, as the tail walk already did. A branch on a routine's summarized result (a `toTable` table, a fresh constant the `pc` binds) was open, so the follow walk stopped at it and a gate behind a mapped `toTable` was never a decision. Verdicts change in the concolic assist only (the gate is recorded and flipped); key bytes do not change.
## - RFC-0016 HRV-13h (944->945, a placeholder number): a closure body's exit arm no longer holds, in its guard, the definition of a call result the descent minted. The arm's ground axiom `guard => funcApp == v` kept `(= C T)` (a nested `toTable` callee's `.len`/`.present`/`.data`, `C` a fresh constant) in `guard`, so the solver took `C` away from `T`, the implication held vacuously and the returned value was unbound from the draws (a lambda `toTable` mapped table reached its gate by a flip over a table no draw produced). Each such definition (`C` a 0-ary constant `freshRetSym` minted during this descent, absent from `T`, defined by one conjunct across every arm, acyclic among the hoisted) is asserted unguarded: a fresh constant's definition is a conservative extension. A branch condition, and a constant two paths define differently, stay in the guard. Verdicts change (a mapped table built in a lambda is bound to its draws); key bytes change for a program with a closure whose body calls a routine returning a value.
## - RFC-0016 HRV-13h (945->949, a placeholder number): a `Table` result's slot count is minted state of its call (`noteMinted` logs `tabCap`), and a summarized callee's result slot count is stated as the definition it is (an equality), so the exit arm of a closure whose body calls `toTable` hoists it with the other definitions and a second application of a local table closure is bound to its draws. Verdicts change (a two-application local table closure is bound); key bytes change for a program with such a closure.
## - RFC-0016 HRV-114n (949->950, a placeholder number): a drawn `Table` or `HashSet` with float keys binds from its draws (`bindLayout`), the walker's float key cell (`-0.0` and `0.0` one key) folding the recorded entries; a NaN key declines. Verdicts change in the concolic assist only; no key bytes change.
## - RFC-0016 HRV-114o' (950->951, a placeholder number): a concolic collect records a decision's prefix as the calling path's pc composed with the descent's own (`closureBodyCallerPc`), and the path's `defectSurvivorPc` beside it (`survivorPc`), so a flip of a decision inside or after a closure descent keeps the caller's facts and the exit's defect survivors. Verdicts change in the concolic assist only; no key bytes change.
## - RFC-0016 HRV-114o'''' (951->952, a placeholder number): a concolic collect records a decision inside a closure descent with the calling path's defect-survivor facts at the call (`closureBodyCallerSurvivorPc`, composed through nested descents) beside its own, so a flip of a decision in a local closure keeps the caller's range bound and other survivors. Verdicts change in the concolic assist only; no key bytes change.
## - RFC-0016 HRV-114z (952->953, a placeholder number): a `float32s` param, or a `float32s` key or element of a drawn `Table` or `HashSet`, binds from its float64 draw rounded to float32 (`fp.to_fp`, RNE, the walker's own `toFloat32`), where a float32 was free. Verdicts change in the concolic assist only; no key bytes change.
## - RFC-0016 HRV-114ab6 (953->954, a placeholder number): a closure body's allocation non-nil facts (`ref_k != nil`, from `assertFreshness`) are recorded in `freshNilLog` and hoisted to the ground closure-call axioms instead of being held inside the exit-arm guards, so a model cannot set a fresh ref nil and leave the closure result free. Only the `!= nil` fact is lifted, not distinctness. Verdicts change for closures that allocate; no key bytes change.
## - RFC-0016 HRV-114ab5 (954->955, a placeholder number): the concolic collect walk seeds its live sinks from the ref sorts, nil consts, distinct sorts and closure symbols/bodies env setup allocated before the walk (`seedLiveSinks`, shared with `runSymexImpl` and the tail walk), as the other walk drivers already did. A parameter whose ref sort is minted in env setup (a derived object's nested ref field) raised `KeyError` at its first deref (`nilDerefFork`); it now walks. No key bytes change.
## - RFC-0016 HRV-114ab5' (955->956, a placeholder number): a derived object's nested `ref` field with a product layout binds as a fresh, live heap cell holding its pointee's draws (`bindLayout`'s ref arm), so a gate past it is steered; and a ref actual in a frame-owned tuple/object slot (`refSlotHeld`) no longer meets the S8cq shared-memory decline. No key bytes change.
## - RFC-0016 HRV-114ab9 (956->957, a placeholder number): `just(nil)` of a `ref` type is a nil layout leaf (`clNil`), so a nil-capable ref field under a `oneOf` binds the recorded arm exactly (nil, or a fresh live cell) instead of declining the parameter. No key bytes change.
## - RFC-0016 HRV-114ab9a (957->958): a ref-typed object field's placeholder pointee resolves to the full shape the parser classified for its nominal type (`SymexProgram.pointeeShapes`, `runtime.resolvePointee`), so the layout binder binds a map function's ref parameter as a fresh live cell, as it binds a derived one; the mapped-output prediction reads the cell by the same shape. An unresolvable placeholder still declines. No key bytes change.
## - RFC-0016 HRV-114ab9b (958->959): a ref-valued `oneOf` (a nil-capable field: `just(nil)` and an allocation) is flippable when every arm's draw count is fixed, equal or not; the arm the trace did not take binds from fresh draws (`bindFresh`: nil, or a fresh live cell), and the choice replay shifts an enclosing choice's recorded span by a nested splice's length change. Verdicts change in the concolic assist only; no key bytes change.
## - RFC-0016 slice 114ab7 (959->960): `enums[E]()` of a holey or explicitly valued enum, as a derived object's field, is a table leaf (`ConcolicLayout.lTable`): the draw is the member index, held to the table's range, and the value the declared ordinal at it (an ite chain over the index in the draw's bit-vector sort). Such a field was declined; a gate on any member is now steered and a hole is never produced. Verdicts change in the concolic assist only; no key bytes change.
## - RFC-0016 slice 114ab8 (960->961): an IR `if` arm carries the native coverage slot of its `{.cover.}` `recordEdge` (read verbatim before the call is deleted; -1 uninstrumented), the concolic branch record carries the taken arm's slot, and a flip's intended-coverage claim names the aimed arm's slot; the fuzzer confirms the claim only when the native run hit it. Verdicts change in the concolic assist's coverage split only; no key bytes change.
## - RFC-0016 slice 114ab8' (961->962): a `case` statement's `of`/`elif`/`else` arms and the arms of an if-expression and a case-expression carry their `{.cover.}` edge slot as the `if` arm's do (an expression arm's `nnkStmtListExpr` wrapper is read too); a synthesised arm (an else-less case-expression's zero `else`, a split's outer `else`) keeps -1. A `while` guard records no concolic decision, so its body has no claim to confirm. Verdicts change in the concolic assist's coverage split only; no key bytes change.
## - RFC-0016 slice 114ab10 (962->963): a derived object's `distinct` field (`map(s, u => D(u))`, and a `range` conversion whose source draws inside the range) binds as its base's layout, boxed in the distinct sort; the native value flattens through `distinctBase`; an `Option[T]` field (`oneOf([just(none(T)), map(arbitrary(T), some)])`) binds through layouts `clOptNone` (`(default(T), false)`, no draws) and `clOptSome` (`(payload, true)` over the payload's draws), the untaken arm from fresh variables. It declined the whole parameter before. Verdicts change in the concolic assist only; no key bytes change.
## - RFC-0016 slice 114ab'' (963->964): a derived case object (`oneOf` of per-tag arms, each `map(common.., arm fields.., proc(..): T = T(kind: tag, ..))` or `just(T(kind: tag))`) binds through layout `clVariantArm` (the tag a literal per arm, the `oneOf` index the steering variable, the untaken arms from fresh variables); the model and native values flatten as tag, common fields, then the selected arm's fields. It bound free (`paramsConcretized`) before. Verdicts change in the concolic assist only; no key bytes change.
## - RFC-0016 slice 114ac' (964->965): a `for` over a Table's `pairs`/`keys`/`values` whose body cannot write the table (`bodyKeepsContainer`: the table is reached from a variable and `mayWriteRoot` finds no write of that root in the body) no longer emits the iterator's length-assert check or the key-removal check (both false on every path); the removal check's decline is no longer a parse record of such a loop. A concolic follow records two fewer decisions per iteration, so a decision after the loop is within the bridge's attempt bound. Key bytes unchanged.
## - RFC-0016 slice 114ac''' (965->966): a `for` over a Table/OrderedTable lowers to a counted `while` (`IRStmt.wCounted`), which the concrete follow unwinds past `maxLoopUnwind` while the run's pins decide every guard: a table of five or more entries is followed to its exit, and the decisions after the loop are flippable instead of cut (`ckLoopUnwindFollow`). `maxLoopUnwind` still cuts every other loop and an open guard on the tail walk. A flip's optimistic relaxation never drops a counted loop's exit fact (`ConcolicBranchRecord.relaxFloor`): every term after the loop was computed for the replay's trip count, so a model past the exit is off-path by construction, and such a flip is not attempted through relaxation. The table's key facts are spelled for every position of a table built by stores from the empty one (`max(maxLoopUnwind, domain length)`).
## - RFC-0016 slice 114ac^5 (966->967): the concrete follow's havoc for an unbound module-level global is a value of its declared type (`vGlobalTy`), not an `int`; an `add` to a module-level seq on a replay no longer reports `weInternalWalkerFault`.
## - RFC-0016 slice 114ac'' (967->968): `OrderedSet[T]` is walked as an OrderedTable of element->true (`tabOrdSet`), keyed `:ordset`; incl/excl/contains/len/card/items and `toOrderedSet` are modelled in insertion order.
## - RFC-0016 slice 114dq (968->969): `emitIRType` threads `isChar`, `itArray.lo` and `seqDeque` across the macro round trip; a char / array[lo..hi] / Deque parameter now keys `:c` / `:lo=` / `:deque` at runtime instead of colliding with uint8 / array[N] / seq.
## - RFC-0016 slice 114ab10' (969->970): an `Option[T]` field of a derived object over a float or string `T` binds as `(val, has)` with `val` the payload's own float or string draw (none: `(0.0 | "", false)`), and `Option[ref T]` as the one-field `(val: ref T)` (none: nil; some: the fresh live cell the derived constructor allocates; no `has`, as in `std/options`). An Option `oneOf` is flippable when every arm the trace did not take is fresh-bindable (the recorded arm binds from its draws): some->none flips for every payload; none->some flips for an int, int-field ref, or fresh-bindable float or string payload (the last two arrived in 971). It declined the whole parameter before. Verdicts change in the concolic assist only; no key bytes change.
## - RFC-0016 slice 114ab10' (970->971): a fresh (not recorded) float or string `Option` payload binds as its own `mkFloat64Var` / `mkStringVar`, constrained to the payload strategy's domain (one closed-arg `floats(..)` / `strings(..)` draw recorded at layout build, ASCII alphabets only) in both the path condition and the unrepairable set, so none->some flips for those payloads and the replayed model emits as a `floatChoice` / `stringChoice` inside that domain. A mapped, filtered, or binder-dependent payload has no recorded domain and still declines fresh binding. Verdicts change in the concolic assist only; no key bytes change.
## - RFC-0016 slice 114mt (971->972): a deref read whose every leaf is the value the heap's last store wrote at that address (`cellStoredAt`) asserts no well-formedness of the input cell there; the facts constrained a cell the read never sees (a ref the program built), and their byte-string regex membership slowed every query of the K8c ref string suite 5-16x. Verdicts unchanged; no key bytes change.
## - RFC-0016 slice 114mt (972->973): the product of a zero numeral and a float converted from a machine integer lowers to the signed zero the IEEE sign rule gives (`ite(src < 0, ...)`), not an `fp.mul` over `to_fp`; the same values, and Z3 no longer bit-blasts a multiplier for it (the HRV-13h zero-key pin's flips timed out on it). No key bytes change.
## - RFC-0016 slice 114mt' (973->974): the variant reads of a ref cell -- the whole read `p[]`, the arm field read, and the carry of a same-branch discriminator move -- assert the input cell's well-formedness only where the read is not of the value the heap's last store wrote there (`cellStoredAt`), as 114mt made the plain deref. Verdicts unchanged; no key bytes change.
## - RFC-0016 slice 114mt'' (974->975): `checkExact`'s uncapped route asks a query that mentions a string / seq but has no leaf to cap theory-free first (`groundFactsFirst`: no sequence theory plus `seqRangeFacts`, under `factsFirstRLimit`), returning its UNSAT before the sequence search. An unknown can become UNSAT. No key bytes change.
## - RFC-0016 HRV-13e item 2 (975->976, a placeholder number): the value-level `if` join (`mergeValueIf`, with the `elif` and `case` forms) is the concolic follow walk's only. The whole-run gate's tail walk (`tailGate`) follows the witness's own arm, which its pins decide, as it did before the join: the join built both arms' terms (`ite(k > 0, "pos", "neg" ++ str.from_int(k))`), spent the run's tail budget and failed a replay-confirmed sat closed (`ubTailUnverified`). Verdicts change (a trusted sat where the tail was unverified); key bytes unchanged.
## - RFC-0016 K9d-wit1 (976->980): a `ptr` witness whose pointee is a container (`seq`, `array`, `Table`, `HashSet`, `distinct`) or an `UncheckedArray[T]` renders a real allocated pointee (the model's contents, or for an `UncheckedArray` one zeroed element: the walker models none) where it rendered `nil` and a path through the non-nil case replayed as a miss; a trusted `sxSat` now replays natively. Verdicts change (replay outcomes of `ptr` to container witnesses); key bytes unchanged.
## - RFC-0016 K9d-gN (976->977): a candidate whose path read the entry value of a module-level global no write on it set (`feGlobalHavoc` from an unwritten global, `scAmbient`) and whose replay confirms the hit settles `rsAmbient`, not `rsConfirmed`: the replay child is forked from the host, so it ran under the host's globals, which the witness does not carry (`pinFind`, a fresh process, failed on the same witness). Not a `{.noinit.}` local, a variant's bytes or an opaque call's havoc, which the replay reproduces. Such candidates are replayed after the others, so a trusted claim on another path still wins; an `rsAmbient` claim is never stored (`cacheable`), and the verdict encoding is version 5 (`scAmbient`, `rsAmbient`). Verdicts change: such claims go from trusted `rsConfirmed` to untrusted `rsAmbient`, with status `sxSat` unchanged; key bytes unchanged.
## - RFC-0016 K9d-gN5a (977->978): a read of the entry value of a module-level `ref`/`ptr` global the witness carries (`entryGlobals` in `replay_emit`, marked `IRGlobal.carried` by `entry_parse`: a `var`, or a `let` bound to an allocation, of a faithfully rendered type) is not ambient: the replay child sets it from the witness, so its hit stays a trusted `rsConfirmed` (`unwrittenAmbient` consults the part's `glPartHavoc` kind). Every other global's entry value stays ambient. Verdicts change: those claims return to trusted; key bytes change for a program with a carried global (`!ca`).
## - RFC-0016 K9d-gN5b (978->979): the carried set widens from `ref`/`ptr` globals to every module-level `var` whose entry value rides in the witness as leaves and the replay assigns back (`entryValueCarriable` in `replay_emit`: a bool, int, float, string, a seq or array of those, a plain tuple or object of those). `entryGlobalPositions` extracts such a global's leaves like a parameter's (`RawWitness.entryNames` marks the read), and the replay child and the native judge assign it (`g = typeof(g)(v)` where the reader renders a carrier). A read of its entry value is not ambient: a hit stays a trusted `rsConfirmed`, and is cached. A global of any other type (a `distinct`, enum-less carrier, table, set, variant, one holding a `ref`) stays ambient (`rsAmbient`, never trusted or cached). Verdicts change: those claims return to trusted; key bytes change for a program with a carried global (`!ca`).
## - RFC-0016 K9d-gN8 (979->981, 980 is held by wit1): a routine's `{.global.}` is carried only when its owner is a top-level `proc`/`func` (`routineGlobalOwnerForceable`), which the emitted entry assignment names first (`forceRoutineGlobalOwners`) so the backend defines the global before any reference: a carried routine global used to fail to link. A global of any other owner (a nested routine, method) is no longer carried and its entry read is ambient (`rsAmbient`). Verdicts change for those; key bytes change (`!ca` no longer names them).
## - RFC-0016 K9d integration (980 + 981 -> 982): the merge of K9d-wit1 (980) and K9d-gN..gN8 (977..981), each bumped from 976 on its own lane; the merged walker carries both changes, so it is renumbered past either. No semantics beyond the two lanes; key bytes as gN8.
## - RFC-0016 K9d-gN9 (982->984, 983 is held by another lane): a module-level `var` of a case-object (variant) type is carried by the witness when every plain and arm field is (`entryValueCarriable`, `itVariant`): the witness renders the discriminator and the active arm as a variant parameter's, and the replay child assigns the whole object. A read of its entry value is not ambient: the hit stays a trusted `rsConfirmed` and is cached. A variant with an uncarriable field (a `ref`), a layout pragma or an inheritance chain, and a multi-axis variant, stay ambient. Verdicts change for those claims; key bytes change for a program with a carried variant global (`!ca`).
## - RFC-0016 PRC-55f (984->985, the PRC-55f lane renumbered past the K9d integration): an aggregate `{.cursor.}` (`cursorAggReason`) over a value-object field path (`w.o`: each shared leaf is proved as the longer path of the same root), over a built value (a call or constructor: a plain local, as for a seq), or over a by-value formal (`cursorAggFormalLeafReason`, seq and ref leaves, nothing writes the caller's storage in scope) is exact; an element source keeps its decline
## - RFC-0016 K9d-gN10 (985->986): a module-level `let` of a by-value type `entryValueCarriable` names is carried by the witness exactly as a `var` is (`entryGlobals`, the one predicate; `entry_parse` marks the same names `IRGlobal.carried`): the replay child and the native judge cannot assign a `let`, so they write the entry value through its address (`entryAssign`). A read of its entry value is not ambient: the hit stays a trusted `rsConfirmed`. Verdicts change: those claims go from `rsAmbient` to trusted; key bytes change for a program with a carried `let` global (`!ca`).
## - RFC-0016 HRV-85g (986->987): a table store observes nothing of the table it stores into: no branch or raise depends on it, and its parts flow into the stored table, where a later read observes them. `iekTableSet` lowers its receiver as a receiver (a bare global `g[k] = v`), and the read that carries a positional tuple element's old value into a store (`g[0][k] = v`, `tupleElemTarget`) is a copy (`vCopy`) over a field-only chain. A routine that writes an unwritten global's table without reading it no longer taints the path (`feGlobalHavoc` and `scAmbient`, or `feGlobalReadUnmodelled`): a hit that never reads the global stays trusted. Verdicts change: such claims go from `rsAmbient` (or a decline) to trusted; key bytes change for a program with such a tuple-element store (`:copy`).
## - RFC-0016 HRV-85e-b (987->988, renumbered past HRV-85g at the landing merge): a witness renders a table iterated in the free, replay-gated order (`feTableIterOrder`; a parameter `OrderedTable` or `OrderedSet`, nested or top-level) with its keys in the order the model visited them: the free enumeration records its presence array, size and position array (`ContainerCardRegistry.tabFreeOrders`, the `__tabKeyPos` array), `extractTableEntries` orders the keys of a table whose model keys sit at the distinct positions `0 ..< len` of one, and `readOrderedTableAs` / `readOrderedSetAs` insert them in that order (`readCellOrderedTable` already did), so the native replay iterates as the walk did. It inserted them in Nim's hash order, which refuted every free order but that one (`sxUnknown`). The order stays free and replay-gated, not an input. Verdicts change (`sxUnknown` -> `sxSat`); no key bytes change.
## - RFC-0016 HRV-85g, the remainder (988->989): every mutation that observes nothing of its receiver's old value (no branch, no raise, no value escaping into another location depends on it) lowers its receiver as a receiver, as the table store did at 987: a Table `del` (`iekTableDel`; an absent key is a no-op), a seq `add` (`iekSeqAdd`) and an `openArray` add (`iekSeqConcat.scAppend`), and a HashSet `incl`/`excl` (`iekSetIncl`, `iekSetExcl`). Over a positional tuple element (`tupleElemTarget`) the read that carries the old value into each of these, and into a string `add`, is a copy (`vCopy`, `nonObservingOps`) over a field-only chain. A seq `[]=`, `del` and `insert` (their `IndexDefect` check reads the length) and an int `+=` (its `OverflowDefect` check reads the old value) still observe. A builtin bit set global is untouched: its unmodelled entry value lowers as an integer (`weInternalWalkerFault`), a separate defect. A hit that writes an unwritten global so and never reads it stays trusted. Verdicts change: such claims go from `rsAmbient` to trusted; key bytes change for a program with an `openArray` add (`:app`) or such a tuple-element mutation (`:copy`).
## - RFC-0016 HRV-85g, the table-global remainder (989->990): an unwritten module-level global of a `Table` or `OrderedTable` type (bare, or a part of a tuple or object global) is no longer a decline when read (`feGlobalReadUnmodelled`). Its entry value is the free table a parameter of its type gets (`allocateSym` in `globalInitValue`: free keys, values, length and slot count; an ordered one iterates in the free, replay-gated order, `feTableIterOrder`), its type facts held at entry (`globalEntryFacts`, where the type reaches no heap cell, `tableGlobalFactsSafe`), and its part is `phHavoc`: a read taints the path `feGlobalHavoc` and settles `rsAmbient` (the witness does not carry it), and an infeasible target is a trusted `sxUnsat`. A HashSet global was already modelled (`programGlobal`). A positional element of an unnamed tuple global is registered as Nim prints its access (`gv[0]`, `gv[1]`), not `gv.` shared by every element. Verdicts change: such reads, a decline -> `sxSat` (`rsAmbient`) or trusted `sxUnsat`; the `feGlobalHavoc` part name of a positional tuple element. No key bytes change.
## - RFC-0016 HRV-85g, a builtin bit set (990->991, renumbered past the table-global remainder at the landing merge): an unwritten module-level `set[T]` (`itBitSet`) is a global of a known type (`globalVarTy` admits `ntySet`) whose entry value is modelled (`irTypeRefFree` holds for a bit set: it reaches no heap cell), bare or as an object field or tuple element; its read lowered as an `int` stand-in and its first `incl`/`excl` (or `+`) reported `weInternalWalkerFault`, or a field's read declined `feGlobalReadUnmodelled`. Its `incl`/`excl` (`bsoIncl`, `bsoExcl`) is non-observing: the set is lowered as a receiver (`lowerReceiver`), and over a field-only chain its read is a copy (`vCopy`, `parseBitSetInclExcl`), so a hit that only writes it stays trusted, and a later read stays `rsAmbient` (`feGlobalHavoc`). Verdicts change (`sxUnknown` -> `sxSat`/`sxUnsat`); key bytes change for a program reading a bit-set global (its `iekVar` carries the type) or mutating one's field (`:copy`).
## - RFC-0016 HRV-85g, a bit-set part (991->992): a builtin bit-set (`svBitSet`) part of an unwritten global whose entry value is not modelled (an object field or tuple element beside a `ref`, so `globalInitValue` holds it) is `phHavoc` in `registerUnwritten`, like a scalar part: its read settles `rsAmbient`, untrusted, `feGlobalHavoc` naming the part (`gob.s`, `gv[1]`), and an infeasible target is a trusted `sxUnsat`, where it declined `feGlobalReadUnmodelled`. No type fact is added (the global's entry facts stay withheld where it reaches a heap cell). Verdicts change (`sxUnknown` -> `sxSat`/`sxUnsat`); key bytes do not.
## - RFC-0016 PRC-05u' (992->993): a character store `s[i] = c` at a symbolic `i` unrolls (`strSetAtValue`) whenever `s`'s length is read off its structure (`knownStrLen`: literals, `str.++`, a byte's one-character `str.from_code(ubv_to_int(c))`, `str.substr`/`str.at` at numeral offsets, `ite` arms that agree), not only when `Z3_simplify` folds it; a store into a string an earlier byte store built took `seq.mapi`, which Z3 left undecided (`swap(p[][0], p[][n])` over "ab", `beSolverUndef` at the full `seqQueryRLimit`). Verdicts change (`sxUnknown` -> `sxSat`/`sxUnsat`); query shapes change, key bytes do not.
## - RFC-0016 INT-137 (993->994): a variant constructor's omitted field takes its zero from the field's declared type, not from the `zeroDefault(T)` semantic analysis fills it with: that call is typed as `T`'s underlying object, so an omitted `Table`/`HashSet`/`OrderedTable`/`CountTable`/`OrderedSet` field was a tuple of the container's raw layout, and a `.len` or operation on it declined (`feUnsupportedExprKind`). It is now the empty container the model gives `initTable()`. Verdicts change (`sxUnknown` -> `sxSat`/`sxUnsat`); key bytes do not.
## - RFC-0016 PRC-60 (994->995): the merge walks `lenUntouched` and `tabNoDeletion` (the decline of a `ptr` of unknown origin into a seq held in a heap cell, or into a table value, whose length or entries the path changed) read an if-then-else by its Z3 declaration kind (`Z3_OP_ITE`), not by the name "ite": Z3 prints it `if` on 4.13.4 and 5.1, so the merge fell to the fallback arm, "untouched", and a seq resized (`add` then `pop`) or a table entry deleted and put back on one branch of a merge was not seen: the pointer was modelled as aliasing an element that natively moved, a false `sxSat` / `sxUnsat`. Verdicts change (exact -> `sxUnknown`, `feUnsupportedOp` "may dangle"). Query bytes do not.
## - RFC-0016 PRC-38b (995->996): `getCurrentException() of T` is decided over the handler's in-flight raised type id (`iekInFlightExnOf`, the same `isSubtypeOf` a handler arm runs), so a same-instantiation twin of a generic exception is `sxSat` and another instantiation `sxUnsat`; it declined `heUnresolvedRef`. Out of a handler it declines `eeNotInHandler`. The in-flight type of an abstract raise (an opaque call's declared or scanned type) is only a bound on the object's, so `raiseSplit` also splits such a raise on every type a program's `getCurrentException() of T` names (`SymexProgram.inFlightOfTargets`, as it does on each `try` arm's), the record is marked a bound (`ExnRecord.bound`, `Path.raiseBound`, kept through a re-raise, a `raise e` and a `finally`), and a test against a strict subtype the raise was not split on declines (`heUnresolvedRef`) instead of answering false. Verdicts change (`sxUnknown` -> `sxSat`/`sxUnsat`); key bytes change only for a program with such a test.
## - RFC-0016 PRC-38c (996->997): `e of T` over an `except ... as e` binding is decided over the record the arm caught, held in the arm's slot (`ExceptHandler.bindSlot`, as for `raise e`) and tested by the same `inFlightIsA` as `getCurrentException() of T`, its target joining `raiseSplit`'s; it declined `heUnresolvedRef`. Verdicts change (`sxUnknown` -> `sxSat`/`sxUnsat`); key bytes change only for a handler whose binding is tested with `of`.
## - RFC-0016 PRC-38d (997->998): `f of T` over a `let f = e` copy of an `except ... as e` binding that the arm only tests with `of` reads the record the arm holds for `e` (`handlerAliases`, the same slot and `inFlightIsA` as PRC-38c), and the copy's declaration lowers to nothing; it declined `feGlobalReadUnmodelled`. Verdicts change (`sxUnknown` -> `sxSat`/`sxUnsat`); key bytes change only for a handler with such a copy.
## - RFC-0016 PRC-38e (998->999): a copy of an `except ... as e` binding (`let f = e`, a `var f = e` never written, a copy of a copy) is the binding wherever the binding is supported: `f of T`, `raise f`, `f.msg`. `assignedAfterInit` no longer reads `f of T` as a call handed `f`. Verdicts change (`sxUnknown` -> `sxSat`/`sxUnsat`); key bytes change only for a handler with such a copy.
## - RFC-0016 PRC-38f (999->1000): an `except ... as e` binding the arm uses in a way the record model cannot answer (a `var` copy reassigned, `e` passed to a user routine) is materialized as a heap object: the arm opens with an `isNew` of the handler's static pointee, the run-type tag levels from the slot's record type (`iekInFlightExnOf` with `exnOfExact`, one test per allocation the parse saw, each with its recorded chain) and the record's message; a bound record or a type no allocation names declines by name. A raised `newException(T, ..)` constructor now records its allocation (`recordExnAlloc`), and an `of` over an exception reference joins `inFlightOfTargets`. Verdicts change (sxUnknown -> sxSat/sxUnsat).
## - RFC-0016 PRC-38g (1000->1001): an escaping `as e` arm (PRC-38f) that also raises `e` or a copy, or reads `e.msg`, keeps `e` a heap object for those uses: the raise reads the cell's run-type tags and its message (`exnHeapRaise`), `e.msg` is a field read of the cell. Verdicts change (`sxUnknown` -> `sxSat`/`sxUnsat`); key bytes change for such an arm.
## - RFC-0016 PRC-38h (1001->1002): a conversion of an `except ... as e` binding (held as a record) to another exception ref type no longer lowers the unbound local, whose undrained taint was a debug-build `claimStrayPendingTaint` fault (`weInternalWalkerFault`, present at 0a3ca109); it declines by name (`heUnresolvedRef`). Verdicts change (`weInternalWalkerFault` -> `heUnresolvedRef` decline).
## - RFC-0016 PRC-38h (1002->1003): a raise of an exception type with fields of its own carries the object it built (`isRaise.raiseCell`, `Path.raiseCell`: per path, forked with it, held across a `finally`, taken at the handler into `ExnRecord.cell`), and an escaping `as e` arm binds `e` to it (`iekGetCurrentExnCell`, nil when the raise carried none, then the PRC-38f prologue, which declines for a type with fields of its own). A user field of `e`, a conversion of `e` to its dynamic type and the address of `e` are ordinary heap operations on the raised object, so `e.code` is its value, not a free read. Verdicts change (`sxUnknown` -> `sxSat`/`sxUnsat`); key bytes change for such a raise and for such an arm.
## - RFC-0016 PRC-38j (1003->1004): `addr v` of a `ref`-typed local keeps an address cell as one of a value local does (`walkAddrCell`): the variable's slot holds the heap reference term, `addr v` is a pointer to that slot, a read through it reads the slot and a write through it rebinds `v`; an escaping `as e` arm accepts `addr e`. Verdicts change (`sxUnknown` -> `sxSat`/`sxUnsat`, `feUnsupportedOp` no longer raised for a `ref` local's address); key bytes change for such an arm.
## - RFC-0016 WIN-I4 (1004->1005): a re-executed replay (Windows; `-d:nelliReplayReexec`) is handed what a forked one holds. A non-nil `ptr` to data crosses by value, the child allocating a cell that holds the pointee and every pointer to one cell sharing it (`replaywire`: declined by name only for a pointee that is not data, or memory another value of the wire holds); a global the child already holds byte for byte (a `let` array or tuple of a constant, in read-only memory) is not written again, where the write crashed the child (`sxUnknown`, untrusted, where a forked child settles `rsAmbient`); and a module's hook for one type opens the footprint only of a routine that names that type, not every routine of the module (`replay_footprint`: a ref-to-case-object parameter in a module that declares a hook for another type was `rsRefused`). Verdicts change under re-exec only (`sxUnknown`/untrusted `sxSat` -> the forked verdict); a cached `:unk` that was one of those declines is stale; no key bytes change.
## - RFC-0016 WIN-I5 (1005->1006): a re-executed replay child points a by-value `ptr` global at its own copy of the variable, field or `ref` cell it overlaps, at the same offset (`replaywire`: the wire carries the target and the offset, the child resolves it once every variable and cell exists), so a write through the pointer and a read by the other name agree as a forked child's do. Verdicts change under re-exec only (an untrusted `sxUnknown` from a `replay not marshallable` decline -> the forked verdict); a pointee that straddles the edge of what the child is handed, or sits in a string or seq buffer, still declines by name. A cached `:unk` that was one of those declines is stale; no key bytes change.
## - RFC-0016 WIN-E (1006->1007): a re-executed replay child no longer writes the host's value into a module-level `let` whose own initialiser already made it (`wireGetLet`): a `let` array or tuple with a constant initialiser is read-only data, the write ended the child, and the replay (`-d:nelliReplayReexec`, every Windows build) never confirmed the ambient read it confirms in a fork. Also the replay-run-dependence of an access violation under `-d:useMalloc` on Windows (`signalledFromOutside`).
## - RFC-0016 WIN-F1 (1007->1008): a regex call on a literal subject past `limitReach`'s safe length is read at its value in the no-limit world (`literalPastSafe`, `concreteEntry`), a fresh constant with its defining fact, instead of a `str.in_re` over the whole literal. Z3 4.13.4's simplifier (`guardLiteral`'s `simplify`) took over 600 s on that membership over 100000 bytes and polls no rlimit; Z3 5.1 folded it at once. The limit world is the same site, so the declines are unchanged. Verdicts do not change; the term the query holds does. No key bytes change.
## - RFC-0016 WIN-F1b (1008->1009): a regex search that makes more than `pastSafeAttempts` `match()` attempts over a literal subject past the safe length (`find(<100000 bytes>, re"(a|b)*c")`) is no longer run by the automaton (quadratic: 141 s at 3000 bytes) nor lowered to a `str.in_re`; its value is a bare fresh constant under the same limit site, so the path declines by name. The walker's own `Z3_simplify` calls over such terms run under `simplifyBounded` (`symval.nim`, a 10 s `timeout`). No key bytes change.
## - RFC-0016 WIN-F1c (1009->1010): `bvIntForm` asserts, for each operand multiplied by itself (`x * x`, in a `bvmul` or a signed `bvsmul_noovfl` / `noudfl`), the two integer theorems `0 <= x * x` and `x * x <= hi(w) => |x| <= isqrt(hi(w))` (`squareLemmas`). The exact form of the add side of `x * x + k` is then decided on Z3 4.13.4 and 5.1 (it was `unknown` at its 1M budget on both), where the 4.13.4 bit-vector query spent its whole 250M `queryRLimit` and ended `beSolverUndef` (CRH-10 on 4.13.4). Verdicts change: that decline is exact. No key bytes change.
## - RFC-0016 WIN-F1e (1010->1011): `bvIntForm` states each nonlinear product of two terms as a fresh integer defined equal to the product (`prodAtom`), and, for a square the roots assert does not wrap, the unconditional bounds `|x| <= isqrt(hi(w))` and `x * x <= isqrt(hi(w))^2` (`squareBounds`). A chain of `x = x * x + k` steps then refutes the overflow side of each add by a linear contradiction over the product atoms: on Z3 4.13.4 the second step's exact and wrapped forms were `unknown` at 1M and the bit-vector query spent its whole 250M `queryRLimit` (`beSolverUndef`, CRH-10 on 4.13.4). Verdicts change: that decline is exact. No key bytes change.
## - RFC-0016 WIN-F2 (1011->1012): the sorted model (`lowerHofOrder`) no longer asserts `rank(find(j)) == j` at a read index, a consequence of `find`'s definition that nested the recursive `rank` inside a `find` term and cost 4.7M units on Z3 4.13.4 (the Windows Z3). `sorted(s)[0] < sorted(s)[1]` over strings and the `cmp` lambda form decide there (`sxSat`) where they were `Z3: canceled` past `seqQueryRLimit`, and the tuple-of-string witness `algorithm.sorted/stringTuple/witness` is decided, no longer a named decline.
## - RFC-0016 WIN-F3b (1012->1013): a table key cell's byte-domain membership is dropped (`dropImpliedByteDomains`) when the query holds the key to a set literal of byte strings, or to a disjunction of equations to them, and every copy of a dropped membership goes; and the regex-limit world check (`limitWorldRefuted`) drops them as `checkExact`s steps do. Same models, a different query text. `$` of an `OrderedTable[string, string]` no longer reads as `sxUnknown` on 4.13.4 for its cap check.
## - RFC-0016 WIN-F3b (1013->1014): `fmod` by a ground divisor `my = odd * 2^tz` computes the remainder for an exponent gap `d >= tz` as the residue `2^tz * ((mx mod odd) * (2^(d - tz) mod odd) mod odd)` (the power a ground residue selected by `(d - tz) mod n`, `n` the order of 2 modulo `odd`, when `n < 2^E - 1`) and runs only the restoring steps below `tz`. The same IEEE result, a different circuit: `x > 1e20 and x mod 7.0 == 1.0` decides on Z3 4.13.4.
## - RFC-0016 WIN-F3b (1014->1015): the byte image no longer builds the identity of a whole cell (`lowBytes`, `shlBytes`, `lshrBytes`: no `and` with the all-ones mask, no shift by zero, no `or` with the zero a read starts from; a whole-cell write is the bytes written), and an Int read from a bit-vector whose `ite`s reach an `int2bv(t)` reads that leaf as `t` inside the read's window (`bvTermToZ3Int`). The same values, a different query: `r.x = s.len` moved through a ref's image to `w`, then `r.w != s.len`, decides (`sxUnsat`) on Z3 4.13.4, where `bv2int(int2bv(str.len s))` against `str.len s` was `unknown`.
## - RFC-0016 WIN-F3b (1015->1016): a float or integer `fmt` width (`{x:8}`, `{x:8g}`, `{x:<8}`) is the `fmtPad:` text (`fmtPadTerm`: the fill, `max(0, w - len(body))` bytes, before or after the body) in place of the clamped `substr` of a literal at a symbolic count; a comparison with a literal reads the fill count off the slice the body equals (`catLitCmp`), each split of the literal a ground fact, so `len(body)` is never put to the solver. The same values, a different query: `fmt"{x:8}" == "     1.5"` over a free float decides (`sxSat`) on Z3 4.13.4, where it was `unknown`. `^` keeps the fill terms.
## - RFC-0016 WIN-F3a (1016->1017): a refuted candidate whose path walked past a `{.symexOpaque.}` call is re-solved under the opaque call's samples (`(in == m.in) -> (out == m.out)`, recorded by the replay child) and its new model replayed, so the verdict no longer rests on the solver's first havoc value. Verdicts change (sxUnknown -> sxSat/sxRaised on a model choice the havocked callee did not match).
## - RFC-0016 WIN-F3e (1017->1018): `{.symexOpaque.}` over a bodiless C routine (`importc`) wraps the foreign declaration as a nested proc and the replay child observes its calls, so a hit through it is re-solved under the observed effect; `isBodilessForeign` reads through the wrapper. Verdicts change (sxUnknown -> sxSat/sxRaised for a hit the foreign effect allows).
## - RFC-0016 WIN-F3f (1018->1019): `{.symexOpaque.}` over a bodiless `importcpp` routine (cpp backend) or a `dynlib` import wraps the foreign declaration, pattern and library kept, as the nested proc and the replay child observes its calls (an `importcpp` receiver is an argument); the global-route scan reads a wrapped routine's nested body, not its replay-only observer (whose `OpaqueSample` type made every read of a global past a `symexOpaque` call a `feGlobalRouteUnproved` decline, a WIN-F3a regression that turned the s10 and k9c pins red); verdicts change (sxUnknown -> sxSat for a hit the foreign effect allows).
## - RFC-0016 WIN-F6 (1019->1020): the follow walk of a `while` evaluates its guard once more after the unwind bound, so a run of exactly `maxLoopUnwind` iterations exits there instead of degrading (`beBudgetExhausted`). Verdicts change (a tail that read `ubTailUnverified` for a pad of exactly the bound is verified).
## - RFC-0016 WIN-F6 (1020->1021): a guard or a `signbit(a mod b)` leaf is simplified with a float `fmod` circuit over non-ground operands held as an opaque term (`simplifyAbstracted`), where Z3's `simplify` expanded the 2047-step circuit to a 314k-term goal that decided nothing (55 to 170 s per call on Z3 4.13.4). A guard that is a literal for every value of the circuit folds; one that is not is left undecided as before. Verdicts change (a guard undecided -> literal).
## - RFC-0016 INT-43 s5 (1021->1022): replay child scrubs its own stack before the call; replay verdicts on unwritten reads change (`sxUnknown` -> `sxSat`). Key bytes do not.
## - RFC-0016 W-71h (1022->1023): a bool nested discriminator (c byte image, `--fieldChecks:off`) whose bytes an out-of-arm write or a move left at a byte other than 0 and 1 is no longer declined on its own path (`discFromImage`, the old `feUnsupportedOp` "C `bool`" side). The store is a plain store natively (defined; nothing reads the byte), so the path is exact and the discriminator is `byte == 1`; the raw byte's badness rides the axis (`VariantAxisSym.badByte`) and every READ of the discriminator (a direct field read, `ord`, `not`, `$`, a `case`: the lowered read, an `isVariantField` read, a ref read) forks there: the path where the byte is neither 0 nor 1 halts `ubIndeterminateRead` (`haltUndefined`, `decideUndefined`; the lowered read deposits an `ArithTrap`), the rest continues exact. A discriminator write resets the badness. Verdicts change: those shapes were `sxUnknown`/declined; a hit not reading the bool is `sxSat` (or `sxUnsat` by its twin) and a hit reading it on the bad byte is the undefined verdict. A `case` over an enum with no `else` whose scrutinee holds a byte no tag has (the `$` of an object, whose inlined `tupleObjectDollar` is one, or a user's: natively `default: __builtin_unreachable()`) is no longer a decline: its fall-through is `ubIndeterminateRead` reachable only under the scrutinee being outside the tags' range (`closeUnmatchedCases`, tags that are every ordinal of `lo .. hi`; a holed set keeps it unconditional), so a scrutinee that is a tag (a byte of 0 or 1 for a `$` twin) takes no fall-through and keeps an exact verdict. The source-file special case for `$` is gone. The halt of an `isUndefined` statement (`decideUndefined`, `cond` true) now asks whether its path is feasible, as every other undefined side does; it skipped the query, so a fall-through under an infeasible guard was a halt.
## - RFC-0016 PRC-41b, the binade refinement (1023->1024): `familyAbstractionCheck`'s round, when the point its abstract model chose is refuted, asks the exact query on the point's neighbourhood before blocking it: a site family with a refinement (`AbstractionSite.refine`; `fmod`'s `fmodRefine`) gives a cheaper term that equals the site's at every operand value under its conditions (the `fmod` loop with exactly the `d = ex - ey` restoring-division steps the model's exponent fields fix, under `x` and `y` keeping those fields: 64 steps at `1e20 mod 7.0` for the `2047` the general circuit selects among), and the query with the terms so replaced is solved under those conditions on the bit-level pipeline. SAT there is a model of the query; UNSAT blocks the whole binade pair in the abstraction (the point's block is implied). The `fmod` lemmas say nothing that steers `x` towards a given remainder, so `x > 1e20 and x mod 7.0 == 1.0` spent its three rounds on spurious points and then the full circuit's clock in Z3 4.13.4's rewriter (`sxUnknown`, `beSolverUndef` at 60 s); it is now decided in the hook's first round on both Z3s. Verdicts change (`sxUnknown` -> trusted `sxSat`); no key bytes change. No `z3Version` branch, no parameter, clock or bound moved.
## - RFC-0016 INT-43 (1024->1025): every own-context solver (`querySolver`) is built from `nelliDefaultPipeline` (`nelli/smt/pipeline`), the default tactic written out with every memory- or wall-clock-selected stage deleted (`qfnia`'s `max_memory` arms and `try_for` alternatives, `qfbv`'s `when(memory < 300)`, `qflia`'s two `try_for` alternatives); slice 2c restored `qfnia`'s `nla2bv` SAT arm (Z3's own `max_conflicts = 500`, no invented bound), which gains a Z3 5.1 verdict, and left `qflia`'s ilp, pb, quasi-pb and bounded arms out (measured on the 28 inventory suites under both Z3s: no query reaches ilp or pb, restoring quasi-pb moves no verdict, bounded is reached only after quasi-pb fails), instead of `Z3_mk_solver`'s default strategy; the sequence-theory-off solve is `string_solver = none` on its `smt` stage (the simple solver is gone). A solve's units are a function of the query and the Z3 version, not of the process's Z3 memory. Verdicts and unit counts change; key bytes do not.
## - RFC-0016 INT-43 NIA (1025->1026): `nelliDefaultPipeline` no longer dispatches by a `cond` chain inside the tactic. `nelliSelectArm` puts the query through `simplify` in a context of its own, evaluates the same probes in the same order, and the solver's tactic is `simplify` and the one arm selected (`querySolver`; `ownContextSolver`'s `selectAlso` names what S8k step 2 asserts after the solver is built). A `cond` forwards `updt_params` and `cleanup` to both branches, and the untaken qfbv arm's `bv1-blast` moved the taken qfnia arm: S8bp's wrapped factoring query (int6-bm16 / int6-bun) ran out of its 1M units where `nelliQfnia` alone is SAT at 73,275. Every goal keeps its arm; unit counts change; key bytes do not.
## - RFC-0016 WIN-F1d (1026->1027): the unanchored search calls over a literal subject past the safe length (`contains`, `find`, `findBounds*`) are read in one pass over the subject (`linearEntry`, the search language the encoding is verified against), exact at any length, in place of the `pastSafeAttempts` cut; a non-linear call of more than one attempt stays a bare constant under its limit site. (`simplifyBounded` is unchanged: a `max_steps` bound was measured and rejected, see the handoff.) No key bytes change. a guard the simplifier returned as it went in (a simplify cut at its wall-clock bound returns its input, named by nothing) is decided by two solver checks under an rlimit (`foldedBoolValue`, `guardLiteral`): `not g` unsat is true, `g` unsat is false, a check the limit ends is `beSolverUndef` and the guard open. A guard lighter than `guardSimplifyWeight` (distinct subterms plus string-literal bytes, a quantifier weighed through its body) is simplified with no timeout, so it cannot be cut, and a heavier one the simplifier returned unchanged is decided the same way whether it is ground, free or quantified. Before, the guard was open on a slow host and folded on a fast one. Verdicts do not change on a host fast enough to fold; none depends on the host now. No key bytes change.
## - RFC-0016 WIN-F1f (1027->1028): each regex limit site carries the condition under which the program evaluates the call (`RegexLimitSite.evalCond`: the branch conditions of the path it was lowered on, so the guard of a short-circuit `and`/`or` that lowers the call inside an `if`; `stampLimitSites`). A SAT model whose every over-safe site has that condition false (completed) stands: the call is not run on the witness, so neither its limits nor its value matter (`checkCapped`). Before, `k == 1 or find(<3000 bytes>, re"(a|b)*c") != -1` was `sxUnknown`. A call the witness evaluates (`find(..) != -1 or k == 1`, `k != 1 and find(..)`) declines as before. Verdicts change from `sxUnknown` to `sxSat`; UNSAT is unchanged. No key bytes change.
## - RFC-0016 HRV-79o (1028->1029): an element store beside a closure that shifts or shrinks a captured seq of `string` is exact like an int seq's (the stored string is unread, a regrow reads the empty string; c and cpp agree); an element store whose value holds a call hoisted ahead of it that changed the seq's length no longer raises an `IndexDefect` natively never raised (the store records the entry length, `iaEntryLen`; that side declines by name); an element store past the new length of a seq a closure replaced (a copy shifted or shrunk and assigned back, or a shorter literal) is `ubArrayOutOfBounds` halted through `decideUndefined` where it declined (probed c and cpp, debug, release and ASan: the backends agree); a seq now carries a buffer capacity (`seqCap`, S1: ground from a literal, `newSeq`, `newSeqOfCap`, `&` and a slice, grown by `add` and `insert`, kept by `delete`), so a store past the new length of a replaced seq is defined inside the capacity (a copy shifted and assigned back, x1: the store is written into the spare slot) and halted only beyond it, a `var t = s` or `dst = src` whose copy and sink readings disagree leaves the capacity unknown, and the store declines by name; `setLen` and `pop` keep the capacity (a regrow grows it by Nim's resize policy), a `setLenUninit` regrow of a seq inside its known capacity is exact (the spare slots show through) and declines beyond it, and a join keeps a capacity only when both sides agree; an element store beside a closure that grows the captured seq (an `add`, a `setLen` up, a reassignment to a longer seq: every exit at least as long as the entry, `cmGrown`) lands in the buffer the call left at any index the entry length admitted, c and cpp agreeing for a closure-form call (probed, ASan), while on cpp a DIRECT call in the value of an element store that grows the seq past its known capacity writes freed memory and is `ubArrayOutOfBounds` halted (the capacity fork: the side that stays inside it stores exactly) when the element is hook-free (int, bool, float, a tuple of those: Nim lowers the store to a plain `dest = call` and g++ reads the address first, ccgstmts `genAsgn` and ccgcalls `fixupCall`), while an element with a destructor (a string, a tuple holding one: `=sink(dest, tmp)` after the call) is exact, and any other element type was declined by name, now classified by the compiler's own lifetime rule (`ast.hasDestructor`, read by the parse as `iaElemHook` from `system.supportsCopyMem` probed in the caller's scope): a named all-plain object, a distinct int and an array of ints are hook-free (cpp writes the old buffer, halted), an object with a user `=copy`/`=sink` and a seq are hooked (exact); on c an array and a record over 24 bytes (`sizeof`, probed in the caller's scope) and an object with a base are returned through the destination's address (`isInvalidReturnType`, ccgtypes.nim:255) and write the old buffer too, a record of at most 24 bytes with no type header is exact (the key carries `;eh=p`, `;eh=r` or `;eh=h`; a type whose size cannot be read declines); the grown record is the only one a non-scalar element admits on c (a shrunk one declines); a replaced seq's fit is asked of the solver, not only folded. Verdicts change; key bytes change for a store whose value hoists a call.
## - RFC-0016 HRV-79o S2c (1029->1030): an element store `s[i] = g()` beside a closure that runs `setLen`s on a by-value copy of a parameter (`var s = p`; `s.setLen(1); s.setLen(2)`: the regrow's value is a `lambda` over the shrunk arrays, no `store` chain) is exact when the path proves every length the chain passed through no longer than the entry's: the buffer is the entry buffer (no `setLen` reallocated), so a store at an index the entry length admitted lands in its spare slot (unread, a regrow zeroes it) and the entry length still raises `IndexDefect` natively. A `setLen` of a captured name under an element store's value is a regrow link (`shiftRecs`, `regrow`), the write-back records the exit as `regrown` with its chain (`cmRegrown`), and the store site asks the solver. A chain that may pass a longer length still declines by name. Verdicts change (`ceCaptureByRefUnmodelled` -> exact); no key bytes change.
## - RFC-0016 HRV-79o S4 (1030->1031): a whole seq assignment `dst = t` in a lambda body takes the move analysis the compiler makes where its rule is plain (`lambdaSeqMoves`, a new `isAssign.aMove`): `var t = c` of a capture `c` copied straight back (`c = t`, nothing else mentions `t`) is a cursor and an `=copy` of `c`'s own payload, so `c` keeps its capacity (x2: 4, d8: 3, probed c and cpp, nimcache `t = env.s0; eqcopy`), and the last read of an owning local (bound from a call, or passed by `var`) is an `=sink` that brings its buffer (g1: `eqsink`, capacity 3, a store at 3 is `ubArrayOutOfBounds` halted, ASan heap-buffer-overflow). Any other whole assignment keeps the agreement rule. Verdicts change (declines -> exact or halted); key bytes change for a decided assignment (`;mv=c`, `;mv=s`).
## - RFC-0016 HRV-79p (1031->1032): two declines HRV-79o left are exact. (1) A whole seq assignment `dst = t` of an owning local read after it takes `isLastRead`'s CFG walk where it is plain: the first top-level statement after it that mentions `t` either redefines `t` whole (`t = v`: `=sink`, g1x, capacity 3, ASan overflow at 3) or reads it on a path (a read, a `var` argument, inside a branch arm or a loop body, nothing between leaving: `=copy`, g1r/g1b/g1w, capacity 4, ASan clean; probed c and cpp, debug, release, ASan). An assignment inside a loop (the back-edge) or a `defer` reading `t` stays on the agreement rule. (2) A closure's `setLen` chain that may pass the entry length of the captured seq (`pqu`) is exact when the store happens after the call (a capturing closure call, or a store through a temporary): a `setLen` never lowers the capacity, so the index the entry length admitted is inside the buffer the call left (probed: `=dup` capacity `p.len`, the buffer moves past it, ASan clean on c and cpp). A direct call with a plain `dest = call` store still declines (cpp writes the freed buffer, probed). Verdicts change (declines -> exact or halted); key bytes change for the newly decided assignments (`;mv=c`, `;mv=s`).
## - RFC-0016 INT-138 (1032->1033): an own-context search on the `naQfnia` arm whose S8ci first share (seven eighths of its bound, seed 0) ran out undecided spends the rest as a truncated Luby restart schedule (`restartSlices`, `ownContextCheck`): the assertions translated into a fresh context per slice, slice k under `random_seed` k with `smt.arith.propagate_eqs` off, R/2 then R/2 of the R the first share left (the last slice takes the remainder), every slice's units charged, the total at most the bound; the deciding slice's solver is swapped into the caller's. Under assumptions the rest stays on the same solver. Z3 4.13.4's `bvIntForm` step of `x * y == 1022117` was `zsUnknown` at its 1M bound (the walk fell to the bit-blast, 1,095,223 units) and is SAT in the first slice (43,384). Verdicts change from undecided at a step to decided; unit counts change; no key bytes change.
## - RFC-0016 WIN-F6 (1033->1034): a call's result symbol that is a bit-vector constant (an `int` return) bound to an Int value (a Table's value array) is `lo <= v <= hi and c == int2bv(v)` (`intBridgeEq` in `retBindEq`), the same relation as the `bv2int(c) == v` bridge `reconcileInt` built. On Z3 4.13.4 the signed `bv2int` form cost 6M to 12.6M units per tail check in `tsymex_0016_prc05l_tableview`'s loop pins and spent the run's tail budget (`ubTailUnverified`). Verdicts change (an untrusted `sxSat` is trusted); query bytes change.
const symexWalkerVersion* = "1034"
  ## RFC-0016 W3-z int2: the lanes above were each bumped from their own
  ## base; integration renumbers them into one sequence (311 + one per
  ## lane bump, in merge order), so 340 is the first walker of the merged
  ## tree. A version-floor pin a lane wrote names its lane-local number,
  ## which is at or below 340.
  ## RFC-0016 PRC-02 (309->310): a re-executed replay (Windows) also carries a
  ## proc value naming a routine the replayed code names, a `{.global.}` a
  ## nested routine names, and a runtime hook of that kind, where each
  ## declined; a method declines with a message naming its unlistable
  ## overrides, and `procCall m(...)` scans `m` as a plain routine. A cached
  ## `:unk` that was one of those declines is stale.
  ## RFC-0016 PRC-07 (309, hooks half): the union image is carried only for a
  ## variant type that is plain bits (`IRType.vNoCopyMem`, the compiler's
  ## `not supportsCopyMem(T)` emitted by the parser); a type with lifetime
  ## hooks takes the `dwmHavoc` model for a branch-changing discriminator write.
  ## RFC-0016 PRC-07 (309, ref variants): a heap case object carries the same
  ## union image, in `<id>__@img<i>`/`<id>__@msk<i>` heaps whose active-arm
  ## bytes are the pack of the active arm's field heaps at every read
  ## (`cellImage`); `new(V)` is zero, a constructor naming every field of its
  ## arm (`isNew.nUninit`, `nimNewObjUninit`) leaves the rest indeterminate; a
  ## branch-changing discriminator store fixes the old arm's bytes and reads
  ## the new arm from them. cpp tracks the active member in `<id>__@act`/
  ## `<id>__@acton`. The parser asks `supportsCopyMem` of a `ref`/`ptr`
  ## symbol's pointee.
  ## RFC-0016 PRC-07 (308->309, range half): a `--rangeChecks:off` build is
  ## walked as compiled (range conversions are the plain C cast; a routine's
  ## options no longer decline `feCheckOption` for the build's own bit), and an
  ## array indexed by a value of its own range/enum type is an unchecked access
  ## there (`isIndex.ixUnchecked`): never an `IndexDefect`. PRC-07, definedness
  ## half: that access, and every `s[i]` / `a[i]` / `pop` / `del` / slice bound
  ## of a `--boundChecks:off` build (no `boundChecks` bit in the walker: a
  ## build-level predicate), is `UbKind` `ubArrayOutOfBounds` (row
  ## `index/unchecked`, appended to the `ub*` range): the out-of-container side
  ## halts through `haltUndefined`, so the in-range witness stays exact and a
  ## `boundChecks` build no longer declines every routine (`feCheckOption`).
  ## PRC-07, object and field halves: an `--objChecks:off` build compiles
  ## `Derived(b)` of a `ref` with no display check, so the failing side is
  ## `UbKind` `ubInvalidObjConversion` (row `conv/objDowncast`, the new
  ## `isUndefined` statement the parser puts where it raised
  ## `ObjectConversionDefect`); a `--fieldChecks:off` build compiles a variant
  ## field as a plain union member access, so outside its branch it is
  ## `ubInactiveVariantField` on the cpp backend (row `field/inactiveBranch`)
  ## and, on the c backend, the active arm's bytes: exact when they lie
  ## wholly inside its int/char/bool fields (`variant_layout.nim`, a read
  ## extracts them and a write is a bit-insert into its slots), else declined
  ## path-locally (`fieldChecksOffLayout`, row `field/inactiveBytes`; a cpp
  ## WRITE outside the branch is declined the same way, being defined there), and a
  ## branch-changing discriminator write is the `dwmHavoc` model (slice B
  ## below replaces it on c where the layout is derived). Neither
  ## build declines every routine (`feCheckOption`) any more.
  ## PRC-07 slice B (the checked path is unchanged): under
  ## `--fieldChecks:off` only, a c-backend value variant carries the union's
  ## bytes as one image (`SymVal.vImage`, a 64-bit cell per 8 bytes over
  ## `variant_layout`; a `{.packed.}` object at alignment 1) that every arm
  ## field views: padding and a shorter arm's tail are the zero of the
  ## initialisation (a parameter's are free cells), a float its IEEE bits, an
  ## enum its raw value, so an out-of-branch read or write is exact where it
  ## used to decline; a branch-changing discriminator write keeps the image
  ## (C stores the tag alone) and reads the new arm's fields from it, and a
  ## `range` field of foreign bytes is the raw value under `--rangeChecks:off`.
  ## `field/inactiveBytes` keeps a bool, or a `range` with its checks on,
  ## overwritten with foreign bytes, pointer-payload arms, other layout
  ## pragmas, and the `else` arm. A cpp value variant carries its active member (`vActive`, the arm
  ## last written): a write to any member is exact, and a read through a
  ## member that is not the active one, the discriminator's own branch after a
  ## wrong-branch write included, halts `ubInactiveVariantField`. A build with
  ## field checks on builds neither term (`unionImageGate`,
  ## `activeMemberTracked`): no new term on the checked path.
  ## PRC-07, per routine: the walker's "checks off" for range, bound, field and
  ## object checks is the effective option of the routine being walked, not
  ## the build's alone. In a build with one of them off every routine body is
  ## a scoped block (`IRStmt.blkScoped`/`blkOn`, `withCheckScope`) naming the
  ## checks its own `push` turns back on; the walker keeps them in a stack
  ## beside the arith scopes (`checkedNow`) and the parser in `checkScopes`
  ## (`checkedHere`). A routine pushed back to `checks: on` (or one of the
  ## four) is walked checked (`FieldDefect`, `IndexDefect`,
  ## `ObjectConversionDefect` raise, `RangeDefect` indexes are checked) and no
  ## longer declines `feCheckOption`; it declines only where its options could
  ## not be read (`RoutineChecks.why`). The union image and the cpp active
  ## member stay the build's (representation, not a check).
  ## A routine whose four checks are not one answer (a `{.push rangeChecks:
  ## on.}` inside its body, or a position the scan reads as both pushed on and
  ## off, as a `when defined(x)` push that cannot be decided) is no longer
  ## taken as the build's setting: it declines `feCheckOption`, naming the
  ## option (`check_options.positionUnreadable`). A field-checks-on routine
  ## reads and writes a variant outside its arm, and changes its branch, as a
  ## checked build does (`FieldDefect`) although the byte image is the build's.
  ## RFC-0016 int5 (307->308): `modelPins` pins the heap input arrays of the
  ## winning path's own heaps (`heap_<key>` and its havoc epochs), not every
  ## model constant named `heap_*`, so a havoc'd copy (`@hv`) is not pinned.
  ## RFC-0016 K10b containment (306->307): building the witness's pins
  ## (`modelPins`) and the tail walk no longer leave their in-band lowering
  ## degrades in the sink the explore verdict drains, so a pin the walker could
  ## not build (a variant with an unbacked seq arm) leaves the pins incomplete
  ## instead of tainting the winner `sxUnknown` (`tsymex_r6_n13_reassign_seqarm`).
  ## RFC-0016 K10b pins (305->306): a builtin set parameter is pinned by its
  ## bit-vector in the witness's pins (`modelPins`), so a lossy set winner is
  ## tail-checked and trusted where its tail is defined, not failed closed
  ## (`ubTailUnverified`) for a pin the walker never tried to make.
  ## RFC-0016 K7 (304->305, charge): the walker-side work of each query (its
  ## construction in `ownContextSolver` and the per-query fact passes) is
  ## charged to `walkRLimit` beside the Z3 units, so the budget bounds wall
  ## time on table-heavy shapes too. A walk near the limit now ends in
  ## `ckWalkWork` sooner than before; a cached verdict from before is stale.
  ## RFC-0016 K10b precision (303->304): the tail walk's pins cover each ref
  ## sort's `nil` constant by model completion, also where the explore model
  ## never mentions it (an unconstrained constant takes any value the witness
  ## is consistent with), so a tail branch on it decides instead of failing
  ## closed. A branch the pins genuinely leave open still does.
  ## RFC-0016 K10b (300->301): whole-run definedness (section 9.1 item 3). A
  ## trusted `sxSat` needs the whole run defined: under
  ## `SymexSettings.wholeRunDefinedness` (on by default, keyed) the winner is
  ## checked by a second walk from the entry in concrete-follow mode under the
  ## witness's model pins, past the label; an undefined side the pins do not
  ## rule out, an opaque call whose body may be undefined (the parameterised
  ## `scanOpaqueDefects`, `IRStmt.opaqueUndefined`, in the canonical form as
  ## `;undef=`), a decline, a budget or a lossy witness adds its kind to
  ## `Soundness.witnessUndefined`; `ubTailUnverified` is appended to `UbKind`
  ## (ordinal 6) for the unanswerable ones and row `call/opaqueBody` joins the
  ## definedness axis. The 0.9.2 known gap (an undefined op after the label
  ## did not untrust an `sxSat`) is closed. The tail walk asks a branch the
  ## parameter pins leave open again under the path's `pc` and closure facts
  ## (`followBranchOutcome`; the pins alone left a call's result constant
  ## free, so `$enum` of a call was an "ambiguous" branch and the walk went
  ## on without the arm's bindings: `weInternalWalkerFault`). A branch still
  ## undecided after that ask fails the tail check closed
  ## (`ubTailUnverified`, section 9.1 item 3: an undecided side counts as
  ## undefined), the walk having gone on without either arm and so skipped
  ## whatever an arm holds; a path whose `pc` the pins contradict (the arm of
  ## an earlier fork the witness does not take, `setLen`'s shrink arm of a
  ## grow) is not the replayed run and does not count. The pins also cover each
  ## ref sort's `nil` and the free `heap_*` arrays the model interprets, so a
  ## ref parameter's `p != nil` and `p.v` decide. The fuzzer's replay is
  ## unchanged.
  ## RFC-0016 K10a-axis (299->300; was 293->294 on its branch): the definedness axis
  ## (`smt/definedness`)
  ## answers the arithmetic undefined-behaviour sites (same answers, one
  ## table), and three behaviours are new or renamed: a routine that declares a
  ## `{.noalias.}` parameter beside another pointer-like one declines
  ## (`feUnsupportedOp`, `defined:call/noalias`); the `<` over `ptr` and the
  ## `addr s[i]` after a resize declines name their `defined:` cell; and
  ## `ubFloatToIntRange`, which nothing produced, left `UbKind`, so
  ## `ubIndeterminateRead` and `ubSignedDivZero` are ordinal 3 and 4 in the
  ## persisted `witnessUndefined` (codec 4 is not released; the walker version
  ## is in every cache key).
  ## K10a-concolic (299->300, with K10a-axis): the concolic flip solve carries the
  ## definedness facts (operations on the prefix and in the target's
  ## condition) in every attempt, relaxed ones included, and reports an input
  ## that drives one undefined as `ConcolicFlipResult.undefinedReached`, never
  ## as a seed.
  ## RFC-0016 K10a-float (299->300, with K10a-axis; every undefined finding names its
  ## own source site, a signed negation and a borrowed operator included): a float -> int conversion of NaN, an
  ## infinity or an operand outside the target's range is undefined behaviour
  ## (`ubFloatToIntRange`, appended to `UbKind`; row `convert/floatToInt`), so
  ## `drainConvFloatToIntFresh` decides that side through `haltUndefined`
  ## instead of continuing on a tainted fresh value
  ## (`feConvFloatToIntUndefined`, no longer produced). Verdicts that were an
  ## `sxUnsat` over that taint, or an `sxSat` on a platform-defined native
  ## value (`int(NaN) == low(int)`, `int8(300.0) == 44`), are an untrusted
  ## `sxUnknown` carrying the kind; in-range conversions are unchanged.
  ## K10a-float precision (still 300): the row is keyed by the C lowering. A
  ## signed `int8/16/32(f)` is `(NI8)((NI64)f)` (through int32 for a float32
  ## operand to int8/16), so only NaN, an infinity or a value outside that
  ## INTERMEDIATE is undefined (`convert/floatToIntVia`); inside it the wrap
  ## into the target is defined and exact (`int8(300.0) == 44`), and a verdict
  ## on it is a trusted `sxSat`/`sxUnsat` again. `int64`, `int` and the
  ## unsigned targets are one direct cast (`convert/floatToInt`), unchanged.
  ## RFC-0016 K6a, K6b (298->299): `mayWrite` is an allowlist of read-only
  ## node kinds (`nodeWritesHeap` was a denylist), so a `lent` / `let` loop
  ## whose body casts, emits, or calls an opaque routine declines. K6b: the
  ## hook copy-proof counts a field copy only as a top-level statement and
  ## every other statement must not name the destination, leave the hook or
  ## `mayWrite`, so a `=copy` that copies under an `if`, behind a `return`, or
  ## then lets a callee overwrite the destination declines (it was proved the
  ## plain copy and decided).
  ## RFC-0016 K2c (297->298): `classifyType` reads the type-class axis. A
  ## `c_longdouble` (STY-06) is refused by the `float128` row and declines
  ## (`feUnsupportedParamType`) where it was modelled as an IEEE double
  ## (`sxSat` on a value of the C target's `long double`); `owned T` and
  ## `Atomic[T]` read their `never` rows (STY-04), and as a top-level
  ## parameter they decline `heUnsupportedOwnership` where they were a
  ## compile stop (CRH-01); an omitted variant field reads its HRV-06 row.
  ## Also CRH-01 compile stops that now decline or run: an `openArray`
  ## parameter (the replay splat bound a `var` of it), an object with a
  ## `pointer`/`UncheckedArray` field (the witness reader's `int` placeholder
  ## in that slot; a flexible array member in a witness tuple), and an inline
  ## iterator formal declared by its default alone (`splitLines`' `keepEol`).
  ## Also K2c (CRH-01 residue, K7): a nonzero `maxFrontierSize` now applies
  ## inside a `while` k-unroll too (its active and exit sets, `ckFrontier`),
  ## not only between statements. Default 0, so only runs that opted in move.
  ## Also K7: `walkRLimit` bounds the SUM of Z3 units every check of one
  ## walk spends; at the limit the walk stops (`ckWalkWork`,
  ## `beBudgetExhaustedPrune`, `sxUnknown` unless a sound witness was already
  ## found). A walk that ran unbounded before (a nested-loop unroll that never
  ## ended) now ends in that halt under a nonzero limit. The default is
  ## 1_000_000_000 units (about 5.7x the largest decided walk in the corpus,
  ## see `walkRLimit`), so an unmodified setting is bounded.
  ## RFC-0016 PRC-01 (295->296): a re-executed replay (Windows) marshals case
  ## objects, in a witness and in a variable the SUT reaches, where it declined
  ## as not marshallable. A cached `:unk` that was that decline is stale.
  ## RFC-0016 K3c (293->294): the pragma axis (`pragmaaxes`). A local,
  ## routine, parameter or type pragma is a row; a local or a callee's formal
  ## or result of a type carrying (or holding) `{.union.}`, `{.packed.}`,
  ## `{.byref.}` or `{.bycopy.}` declines `feUnsupportedOp`; a routine
  ## pragma with no row declines `feUnadmitted` (absent is a decline).
  ## RFC-0016 K10a-target (292->293): `haltUndefined` also files the undefined
  ## side as a finding: under `tUndefined` a listed kind is the target's hit
  ## (`sxSat`, witness, `witnessUndefined`); under any other target it is listed
  ## on `SymexResult.undefined`, and the halt names `tUndefined` as the next
  ## query. `stkUndefined` joins the target key (`Tg<UD:...>`).
  ## RFC-0016 K3a (290->291): `holdsSharedMemory` reads the type x memory-op
  ## axis (`typeaxes`) and looks through a variant's plain fields and arms, a
  ## multi-variant's axes and a distinct base, so `let c = gV` over a case
  ## object holding a seq, string or Table arm declines like the plain-object
  ## twin (B-04) where the walker used to decide it; `typeCopiedByValue` reads
  ## the type-class axis with the same allowlist.
  ## RFC-0016 K2b (291->292): a `float32` <-> `float64` conversion, explicit
  ## or compiler-inserted, is exact (`fp.to_fp` at the target width in
  ## round-nearest-even, an `iekMathCall` `toFloat32` / `toFloat64`); it
  ## declined `feFloatWidth` (W1-e), which nothing produces now.
  ## RFC-0016 K7b (289->290): `feUnadmitted` is `dcOmitted` and its sites
  ## halt (the `isUnsupported` arm, now `walkUnsupported`, and the
  ## missing-callee arm drop the path), so a target reachable only past an
  ## unadmitted cell is not claimed and no clean `sxSat` rides past it. W-16:
  ## a `Defect` raise suppressed by `defectExclusions` on a feasible path
  ## records `feDefectExcluded` (`dcOmitted`), so a search it could have
  ## answered is `sxUnknown`, not a trusted `sxUnsat`. W-11: `svWithRaw` on a
  ## composite asserts (unreachable today).
  ## RFC-0016 K5a-2 (288->289): the cache key's build and host half is one
  ## `buildSegment` (`|bs=`, every field of `BuildSemantics` and
  ## `HostSemantics` by `fieldPairs`) in place of `|z3=`, `|pcre=` and `|bf=`,
  ## and `canonicalize(SymexSettings)` keys every settings field but the two in
  ## `symexSettingsNeutral`. Every cache key changes; no verdict does. A host
  ## whose Z3 is not 4.13.4 or 5.1 declines the run (`feHostUnadmitted`).
  ## RFC-0016 K5a (287->288): a `-d:nelliFwrapv` build (`-fwrapv`) defines
  ## signed `+`, `-`, `*` and negation as a wrap at 32 and 64 bits, so the
  ## overflow side no longer halts `ubSignedOverflow` there; the result wraps.
  ## `low(T) div -1` and `mod -1` stay undefined. No other build changes.
  ## RFC-0016 CR-A (286->287): a generic exception type (`G[ValueError]`)
  ## is no longer identified by its last type argument; `typeIdOf` declines
  ## it (`eeUnknownExnType`), so `except ValueError` no longer "catches" it.
  ## RFC-0016 W1-d1a (278->279): `low(T) mod -1` (and `low(T) div -1` with
  ## the overflow checks off) at 32 and 64 bits ends the path through
  ## `haltUndefined` (`ubIntMinModMinusOne`) where it confined the survivor.
  ## RFC-0016 W1-f (277->278): `case` takes `elif` arms; a bracket typed
  ## `seq[T]` (a seq field default `@[]`, `@[1, 2]`) is a seq literal.
  ## RFC-0016 W1-e (276->277): a `float32` <-> `float64` conversion, explicit
  ## or compiler-inserted, declines `feFloatWidth` (was a pass-through).
  ## RFC-0016 W1-g (275->276): `x in a .. b` / `x notin a .. b` over an
  ## ordinal lowers to `a <= x and x <= b` (read a, b, x) where it declined.
  ## RFC-0016 W1-b (274->275): a local pragma outside the allowlist
  ## (`cursor`, ...) declines `feLocalPragma`.
  ## RFC-0016 W1-a (272->273): one exception type id (`typeIdOf`) for the
  ## raise sites and the handlers; `except T as e` matches, `raise e` is
  ## its static type.
  ## RFC-0005 code review, round 1 fixes for 0.9.1 (269), on 268:
  ## - R1-01: an `elif` condition's preamble (a bounds fork, a hoisted call)
  ##   runs only on the path that tests that condition, not ahead of the whole
  ##   `if` (statement, value-position and iterator-body forms). Preamble-free
  ##   chains lower to the same IR.
  ## - R1-02: `succ`/`pred` fork `OverflowDefect` at the operand's base-type
  ##   bounds; `inc`/`dec` (and `+=`/`-=` on a range) at the variable's own
  ##   type, where they raised `RangeDefect` before, which native contradicts.
  ## - R1-04: a variant constructor's plain fields and a `Table` key lower on
  ##   the path they bind, and each statement owns the pending lowering taint,
  ##   so a degrade can no longer leave the path that produced it clean.
  ## - R1-13: a dropped variant field write is `feUnsupportedOp`.
  ## - R1-03, R1-05, R1-22: the regex reader models PCRE's nesting limit
  ##   exactly and declines a pattern near its size limits.
  ## - R1-07: run-dependence travels on `Soundness.runDependence`; the cache
  ##   metadata gains an optional sixth field.
  ##
  ## Earlier:
  ## RFC-0005 0.9.1 wiring, merged (268): W1 (265), W2 (266) and W3 (267)
  ## stacked on 264. Each slice's change is described below.
  ##
  ## RFC-0005 W1 (0.9.1 wiring, 265; merged with W3 as 267) -- entry-point parity. Not a walker
  ## change: the cache's key and value moved, which this segment orphans.
  ## `symexFindAllWitnesses` (and so `symexForAll`) now builds its program with
  ## the user exception hierarchy `symexFind` always passed, so a user exception
  ## type is no longer `eeUnknownExnType` there; `canonicalize(SymexProgram)`
  ## keys the hierarchy (`;uxh=[...]`, absent when empty), so a changed parent
  ## type is a new key. The `:raised:<type>` sentinel now holds the raise's
  ## witness and its defect-ness (it held `@[]`), and a `:notes` record holds
  ## the run's hints and non-winning diagnostics, so a cache hit serves what the
  ## cold run reported.
  ##
  ## RFC-0005 0.9.1 wiring slice W2 (2026-11-03), provisional 266 on 264 --
  ## the replay settle and the verdict cache. WA-9: a clean winner whose
  ## witness renders lossily (`wfLossy`, `feExtractionFailed`) is replayed, and
  ## is `trusted()` only when the replay confirms it (`rsConfirmed`); any other
  ## outcome, or replay off, leaves it `rsUnconfirmed` with a hint. WA-2: a
  ## confirming replay whose child then exited, was signalled or ran past its
  ## bound sets `Soundness.witnessUnsafe` (stored, encoding version 2), with a
  ## hint, and no consumer runs that witness in the host. WA-7: an `:unk` a
  ## replay left undecided for a reason of the run is not cached. WA-8: the key
  ## carries how the build replays (`replayModeSegment`).
  ##
  ## RFC-0005 S8cs (260 on batch 10's 252, renumbered 262 by batch 11) -- the stores the walk
  ## does not see. A program's globals carry `hiddenRoute` from the macro-time
  ## route analysis (lifetime hooks, code it cannot list), and a read of such a
  ## global declines (`feGlobalRouteUnproved`). `!hidden` is in the global's key.
  ##
  ## RFC-0005 S8ct (2026-11-02) -- no replay runs in the host process.
  ## Provisional 261 (S8cs and S8cu held 260), renumbered 262 by batch 11;
  ## batch 10 (252) merged under it.
  ## A replay that reaches `quit`, a raw C `exit`, a nil dereference or unbounded
  ## recursion ended the host's whole run (it declined on main). Each replay now
  ## runs in a child: `fork` on POSIX, a re-execution of the program on Windows,
  ## which is handed the witness and the variables the SUT reaches and declines
  ## the replay when it cannot be (`feReplayDeclined`). A child that ends before
  ## reaching the target is `sxUnknown` with `feReplayCrashed`, not a refutation;
  ## a label hit before it ended is a confirmed `sxSat`. A child's writes do not
  ## reach the host. A symbolic array access that may name more than
  ## `termWalkMaxDepth` positions declines. 252 -> 261.
  ##
  ## RFC-0005 S8cu (provisional 260, renumbered 262 by batch 11). A routine
  ## compiled without a check the walker models, or with a float check it does not, declines by name
  ## (`check_options.nim`, `feCheckOption`, `feOverflowCheckOption`) where the
  ## walk reported a raise that never happens. SOUNDNESS. 252 -> 260 (245 -> 260
  ## before batch 10). The follow-ups, still at 260: `mitems` and `Table` length
  ## checks decline in a module that may compile `assert` out, a pop with no seen
  ## push marks the calls before it, the import graph finds an importer the
  ## walk never enters, and a nil dereference is a crash no handler or
  ## `finally` sees (`crashRaise`).
  ##
  ## RFC-0005 S8bv (2026-10-03) — S8bq's remainder. `for x in s` over a
  ## builtin set is unrolled over the base type's domain in ascending order
  ## (it declined). An enum subrange (`range[a1..a2]`) is the enum narrowed
  ## to its bounds (`IRType.enumRange`): as a parameter, field or set base it
  ## was unsupported, and an assignment / conversion / argument out of the
  ## subrange went unchecked (a false sxSat and false sxUnsats). The
  ## unreachable cross-domain set conversion arm is gone (Nim has none). A
  ## query relating two `card` terms carries their part identities, so a
  ## pigeonhole count decides; a signed bit-vector overflow obligation its
  ## operands' structural intervals rule out is not forked. `newSeqUninit`:
  ## an inline map/filter forks on its unwritten reads, a composite call
  ## result keeps its seqs' written-ness, and a slice, heap cell or mapped
  ## array reads its base's. Provisional 253 (250 on batch 9). 252 -> 253.
  ## (S8bv provisional 253, renumbered 262 by batch 11.)
  ##
  ## RFC-0005 S8bz (provisional 249 on S8cb and batch 9, renumbered 262 by
  ## batch 11) -- S8bw's remainder. See the "As landed (S8bz)" notes in the RFC.
  ## A computed index into a module-level array, or a module-level or `var`
  ## parameter seq, is S8ax's alias (item 5). A `ptr` addresses a part of a
  ## seq's aggregate element and of a table's string, float or aggregate value,
  ## which a table now holds and a witness renders (items 1, 2); `xs[i].x = v`
  ## and `t[k].x = v` store; written-ness is per scalar part, for a partial
  ## write, a dereference's candidate, and a `{.noinit.}` local (items 3, 4, 7);
  ## a dereference reaching an inactive branch reads and writes the active
  ## field's bytes where a same-size scalar overlaps under both layouts (item 6).
  ## SOUNDNESS: a `ptr` of a whole aggregate, and a `ptr` into a by-value part of
  ## a `ref object`, addressed nothing the walk held, a clean false `sxUnsat`:
  ## the first now declines, the second is a target. A store through a pointer
  ## before the path holds its location reaches it (`ptrApplyMissed`; was a
  ## false `sxSat`). Verdicts move, so cached entries rotate.
  ##
  ## RFC-0005 S8cq, argument order (2026-11-03), 252->263 (provisional, above
  ## the 253..262 queued slices hold). SOUNDNESS: a call's argument is read
  ## where the C backend reads it (`nimArgTemps`, after `ccgcalls.genParams`):
  ## one naming a root a later argument may write (under `addr`, a `var`
  ## actual, a mutating magic) is copied where it stands, so `k(r.x, set(r.x))`
  ## reads `r.x` before `set` writes it (a false `sxUnsat` and a false `sxSat`
  ## before); any other is read at the call. A temporary of a type whose bits
  ## are not its value, two captured variables (one environment after lambda
  ## lifting), a later `sink` formal, and a `var` actual whose cell a later
  ## argument may move decline (`feEvalOrderUnmodelled`).
  ## RFC-0005 S8cq (2026-11-02), 251->252: a by-value call is decided only when
  ## the type is on an allowlist Nim copies or the callee is proved to write
  ## nothing the actual could be; a lowering that evaluates a target twice
  ## declines unless the target is proved free of a call. The walk of a shape
  ## that declined is unchanged, and a shape that was decided may decline.
  ## RFC-0005 S8cn (2026-11-02), 245->251 (provisional), past the numbers
  ## queued slices hold. Verdicts change: step 1e (a bounded concrete search
  ## after 1b, `checkCappedSteps`) answers `sxSat` on queries both searches ran
  ## out on; an `mpairs` view and its Table in a callee decide a non-literal
  ## key's presence, a removed key on a one-entry table, and a holder object;
  ## the view's write past a raise reaches the Table; `let f = proc` is the
  ## direct call (`devirtProcLets`); `f(s[i], s)` has one location
  ## (`seqViewPeer`, `cViewAliases`). Newly declined, each a wrong verdict
  ## before: a pointer to the view with a call receiving the Table; a callee
  ## holding the container in a local or a loop (`bindsViewWhole`); a write to
  ## the view past a key added (a rehash the walk cannot see).
  ## Also newly declined, clean false verdicts on the channel: a `lent` loop
  ## (`items`, `values`, `keys`) whose body may write the container
  ## (`lentLoopDecline`); `let` over a seq, string or Table written during its
  ## life, which varies with the memory manager (`letCursorDecline`); a by-value
  ## actual the callee reaches by name (`byValueTouch`); a call returning `var T`
  ## as a `var` actual. A declined call's decline now stands before its body,
  ## not after it. A closure body starts with the calling path's taint and the
  ## call's decline, and a hit in it is solved under the calling path's pc: a
  ## target there was a false sxSat (`closureBodyCallerPc`).
  ## (S8cq with S8cn, provisional 263, renumbered 264 by batch 11.)
  ##
  ## RFC-0005 S8cf: PCRE's own limits are read (`runtime.checkCapped`): a
  ## call past `pcre_select.limitReach`'s safe length no longer has a definite
  ## verdict unless the query holds with it stopped at a limit too.
  ## Also S8bt's remainder: the JIT's LIMIT count is modelled (`jitCost`), the
  ## interpreter's limit gaps closed (`buildNfa`'s `concrete`), SKIP:NAME reads
  ## past 7 by concrete calls (`execArgCap`), the JIT's UTF scan and POSIX
  ## classes on 8.37 follow the library, a call Z3 cannot search and a pattern
  ## past the regex cap are read at points (`pointCheck`), `replace`'s facts
  ## cover verbs, limits, UTF and two bytes, and `strutils.count` lowers
  ## (`iekStrCount`). Provisional 242.
  ## RFC-0005 S8cd (249; batch 9's 245 before it) -- precision over proc-value results and
  ## globals, and one soundness fix. A call through a proc value with no
  ## resolved target carries its return type (`ccRetTy`, in the key as
  ## `;ret=`), so `f(k).len` lowers over a stand-in of that type and the path
  ## declines on the unknown callee rather than on the receiver's kind; a
  ## `for` over a call binds it once. A `Table`, `HashSet` or `set` result is
  ## structured. A variable of a case-object type is entry-modelled
  ## (`irTypeRefFree`). SOUNDNESS: `ptrTargets` binds a global the path has
  ## only read to its entry value, so `let a = g; p[] = 7; if g != a` is no
  ## longer a false `sxUnsat`. `isEagerIR` covers `iekBitSet`, by size as
  ## measured, and a set operator's operands are ordered (`parseOperandPair`).
  ## `recvValue` reads a receiver as one; each arm observes what it reads.
  ## `seqLenCaps` leaves a leaf equated to a literal uncapped.
  ##
  ## RFC-0005 batch 9 (2026-11-02) -- S8ce, S8ca, S8by and S8cc land stacked on
  ## batch 8 as one integration branch under ONE walker number; their bullets
  ## follow, each naming its provisional number. The stack's own changes: S8ce
  ## removes batch 8's `solveRaiseHook` with S8bx's hook (batch 8's
  ## `checkCappedSteps` was removed; its steps are `checkCapped` again; a
  ## lifecycle hook no longer loses a raise). S8ca's
  ## `parseSwap` is dropped for S8bl's `parseVarMagicStmt`. SOUNDNESS: S8ca item
  ## 5 gives a proc value's domain a sort for a seq, table, set or array, which
  ## lifted the only decline in front of three aliasing shapes: a view and its
  ## Table in one call (`closureTakesView`, a false sxSat), a by-value location
  ## the body also reaches (`byValueTouch`, a false sxUnsat), a call returning
  ## `var T` as a `var` actual (a false sxSat). Each declines. 241 -> 245.
  ## RFC-0005 S8cl (2026-11-02, provisional) -- S8ca's remainder. A bodiless
  ## magic is modelled or declines, never a no-op. `unsafeNew` allocates
  ## (S8bl declined it, before that it was dropped: `p != nil` a clean false
  ## sxUnsat). `ensureMove` and `procCall`, whose bodies are empty and which
  ## returned the zero value, decline. `setLen` evaluates its length before
  ## it reads the old value, and declines when that length's call writes
  ## what the place reads. `newString` and `newStringOfCap` are modelled as
  ## fresh memory (`slFresh`, a string the path owns), where they were
  ## opaque calls. Stacked on batch 9. 245 -> 248 (246 and 247 are taken).
  ##
  ## RFC-0005 batch 8 (2026-11-02) -- S8bx and S8bt land stacked on batch 7 as
  ## one integration branch under ONE walker number; their bullets follow the
  ## batch 7 block, each naming its provisional number. The stack's own
  ## changes: S8bx's view / Table sync is S8bs's (`AddrCellEntry.slot`,
  ## `syncAddrCells`), so it runs after every statement. S8bt's step 0 is one
  ## `ownContextSolver`, as every `checkCapped` step: a translated query keeps
  ## its recursive definitions. SOUNDNESS: a callee of one statement holding
  ## the view and its Table was never synced; a write through the Table was
  ## not seen through the view (`mutViewWriteBack`'s reload); a callee holding
  ## the view and reaching the Table by a global's name or a capture had two
  ## copies (`cGuardRoots`); a raise in an own-context solve was lost on C, a
  ## false sxUnsat (`solveRaiseHook`). An element of `mitems` passed on to a
  ## `var` formal no longer aborts the compile. `checkCapped` step 1d: caps the
  ## query itself implies do not leave step 1's UNSAT to step 2's core, which
  ## is not minimal (Z3 4.13.4). 237 -> 241.
  ## RFC-0005 S8cc (237->238): S8as's write summary counts a callee's global
  ## only where the callee may write it, and an index call with no `result`
  ## symbol is bound once. Verdicts change from a decline to exact.
  ##
  ## RFC-0005 S8cp (2026-11-02) — S8cb's remainder, items 1 and 2. Provisional
  ## 253. A discriminator written under `{.cast(uncheckedAssign).}` raises
  ## nothing (a false `sxRaised`), zeroes the case on an object known to have a
  ## destructor (a false `sxUnsat` of the kept field) and holds fresh bytes
  ## (`feUncheckedDiscBytes`) on any other; the key of a reassign carries the mode.
  ## Its item 1 (an abandoned replay's footprint) is not in batch 11: S8ct's
  ## replay child leaves nothing running for a later replay to meet.
  ## (S8cp provisional 253, renumbered 262 by batch 11.)
  ##
  ## RFC-0005 S8cb (2026-11-02) — S8bo onto batch 7, and S8bo's remainder.
  ## Provisional (S8bz holds 241, S8cf 242). S8bo's items, each as landed on
  ## this base: S8bs's `objectCellValue` is the object's cell (S8bo's second
  ## copy dropped) and S8ar's parse of `p[]` its whole read and write; S8bl
  ## models `swap`, `wasMoved` and `move`, S8bo's guard declines every other
  ## bodiless magic; `addr s[i]` of a seq of objects is a live element cell
  ## over S8bc's leaf-split element (`withElem` stores every leaf). 237 -> 243.
  ## S8bo's remainder. (1), (4) `newSeq[T](n)` in a callee and a whole `p[]`
  ## read were already exact on this base, and are pinned. (2) `addr t[i]` of a
  ## positional tuple, and a field of a tuple or plain object, is a field cell
  ## (`fieldCellOf`, it was `heUnsafeCast`). (3) So is an arm field of a
  ## multi-axis case object, which dies only when the axis declaring it changes
  ## arm (`fieldMemorySame`); `addr o` of one is a cell, and `sameSymVal` has
  ## its arm. (5) The magics a walk can reach, each checked against native Nim:
  ## `$` of bool, char, enum and int (a false `sxUnsat` on `$char`, `$enum` and
  ## a negative `$x`), `ensureMove` (a false `sxUnsat` and `sxRaised`), unsigned
  ## operators by name, `ashr`, `ord(bool)`, `chr`, `=dup` of a plain value,
  ## `quit` in an expression, order on bool (a fresh symbol) and on string,
  ## `@` of an open array, `high`/`low` of a value. (6) A replay's stack is the
  ## calling thread's on any thread of Linux, macOS, FreeBSD, NetBSD and
  ## DragonFly. (7) An abandoned replay contends only a replay whose footprint
  ## meets its own (`replayFootprint`). `threadvarsReached` read only the first
  ## routine of each signature (`routineKey`).
  ## RFC-0005 S8bo (2026-10-02) — S8be's remainder. Provisional 216.
  ## (1) `isNil(x)` lowers to `x == nil`; a nil comparison sees through a
  ## conversion or cast to `pointer`. A `{.magic.}` routine with no
  ## executable body that reaches the user-call fall-through declines (it
  ## was walked as an empty body: a constant result).
  ## (3) Any write of a seq by name kills its element cells, whatever it
  ## writes (an equal value kept them live).
  ## (4) `addr o.a` of a case object's arm field whose pointer may escape is
  ## a field cell (`isNew.nAddrField`, `walkFieldCell`), kept equal to the
  ## field until the object may change arm (it was `heUnsafeCast`).
  ## (6) A replay started while an abandoned one still runs is neither
  ## confirmed nor refuted (`roContended`). (7) A replay runs on a stack the
  ## calling thread's size, with the calling thread's values of the
  ## `{.threadvar.}`s the routine reaches, handed back after. A record with
  ## a `when` classifies as an uninterpreted type (it failed the compile).
  ##
  ## RFC-0005 batch 7 (2026-10-04) — S8bp, S8bu and S8br land stacked on
  ## batch 6 as one integration branch under ONE walker number; their
  ## bullets follow, each naming its provisional number. The stack's own
  ## changes: S8bp's own-context search is the one `checkCapped` solve
  ## (`ownContextCheck`), and S8bu's bounded solve (`solveBounded`, the
  ## timeout reason) runs inside it, so every step -- S8bj's step 0, the
  ## facts-first steps, (1) to (3) and the plain query -- is isolated and
  ## bounded; S8bu's inverse facts join S8bp's merged memberships. Every
  ## per-thread kind probe (batch 4's const-array, S8ax's store / ite,
  ## S8bq's uninitialized kinds, S8bu's select / int2bv / eq) builds in
  ## S8bp's `probeContext`. S8bu's openArray view and S8br's index-call
  ## hoist share one normalised call (`varSeqViews`, then
  ## `hoistIndexCalls`). SOUNDNESS: a `var openArray` view of an array or
  ## a slice is copied where the argument stands, while Nim passes the
  ## storage; a later argument's call that wrote it (`fill(a, bump())`) was
  ## overwritten by the write-back -- a false `sxUnsat` at S8bu's tip. It
  ## declines on S8br's frame condition (`laterLeavesLvalue`). 230 -> 237.
  ##
  ## RFC-0005 batch 6 (2026-10-03) — S8bs, S8bn, S8bl, S8bq and S8bw land
  ## stacked on batch 5 as one integration branch under ONE walker number; their
  ## bullets follow, each naming its provisional number. The stack's own
  ## changes: S8bn's `placeLateAddrs` is S8bk's `placeLateAddr`
  ## (`feEvalOrderUnmodelled`), and S8bn's per-site `ifFeasible` is S8bc's
  ## infeasible-path drop, which every decline already gets. A `ptr` into a
  ## seq element reads and writes the data array in its own sort
  ## (`elemTermIn` / `elemValueOf`: S8ax's Int-sorted int heaps beside the
  ## by-value BV arrays). S8bn's `@aim:` targets reach the replay thread
  ## (`ptrAimsSnapshot` / `ptrAimsAdopt`). A static discriminant tag that
  ## S8bn's literal folding made `bool` is an int again (`discTagLit`).
  ## S8bl's magic reader and S8be's are one (`implMagic`), its seq ops sit
  ## on batch 5's `iekSeqNew`, and S8bq's `incl` / `excl` model the builtin
  ## set magics S8bl declined. S8bq's length guard is batch 5's
  ## (`parseNewSeqLen`); its `newSeqUninit` tracking runs in `lowerSeqNew`
  ## for a single-leaf element (a tree element keeps the whole-path taint).
  ## S8bw's initial value of a global and S8as's entry value are one store
  ## (`globalEntryVals`): a read taints only when it OBSERVES a part no
  ## write reached -- `feGlobalHavoc` for a global S8as models, a decline
  ## otherwise (`unwrittenKind`) -- so `g.a = v` then `g.a` is exact. S8be's
  ## `{.global.}` model, arm-field addresses and `elemAddrNode` stand over
  ## S8bw's parse-time decline and `rootMutatedIn`; S8bw's `var`-parameter
  ## root joins them (`addrRootSym`). A table value through a `ptr` is its
  ## 64-bit cell in the data array's sort (`tabValueOf` / `tabTermIn`).
  ## SOUNDNESS: an index assignment, pop or discriminator reassignment on a
  ## global the walk has not written reads its entry value (`recvValue`);
  ## it raised `KeyError` (a dropped path: a false `sxUnsat`) or skipped
  ## the statement (no `FieldDefect` fork). S8bw declined the same
  ## receivers on its own base. 223 -> 230.
  ##
  ## RFC-0005 batch 5 (2026-10-03) — S8bm, S8bk, S8bg, S8bi and S8bj land
  ## stacked on batch 4 as one integration branch under ONE walker number;
  ## their bullets follow, each naming its provisional number. The stack's own
  ## changes: S8bc's `iekSeqNewZero` and S8bi's `iekSeqNew` are one kind
  ## (`iekSeqNew`) with one parser guard (`parseNewSeqLen`: `RangeDefect`
  ## on a negative length, a scoped `feUnsupportedOp` decline above
  ## `maxModelledInitialSize`, for `newSeqOfCap` and `newSeqUninit` too, so
  ## a huge length is never modelled as succeeding) and one lowering
  ## (`lowerSeqNew`, S8bc's leaf-split arrays for every element type: a
  ## `newSeq` of tuples is modelled, not `seNestedSeqUnsupported`). S8bi's
  ## inline `RangeDefect` is dropped (it is the preamble's), so `newSeq` is
  ## a raise site only through its length. S8bk's late address reaches a
  ## call through a proc value (`closureCallIR`): `let f = touch; f(gP.x,
  ## moveP())` read `gP.x` before `moveP` rebound `gP` (a false `sxUnsat`),
  ## and a `var` / `addr` actual reached through a `cast` declines naming
  ## the cast there too (it was a `weInternalWalkerFault`). S8bi's
  ## `keepInlineRaiseOrder` runs inside S8ax's `parseOperandPair`. S8bh's
  ## unknown-callee `var` havoc logs its facts as `rskClosureExit`. The
  ## threaded replay (S8be) collects the calling thread's ORC cycle roots
  ## first (a SIGSEGV in `unregisterCycle`). A size or length argument
  ## (`parseNewSeqLen`, `parseInitContainer`) is bound once
  ## (`sizeOperandOnce`): in a `while` guard, or as `initTable`'s size, a
  ## closure call in it was applied by each guard branch and by the result
  ## (a false `sxSat` and a false `sxUnsat` on what it writes). S8bj's
  ## step-table `run` (`__regexStep`) carries S8bi's fuel. 217 -> 223.
  ## RFC-0005 S8by (2026-10-03) — S8bp's remainder. After a facts-first
  ## SAT, `checkCapped` no longer repeats (1b) and (1c)'s uncapped half
  ## (known SAT), nor (1c)'s capped half when the facts-first model makes
  ## the caps true: 607,363 units of `lastNl`'s 1,106,184 (Z3 5.1), so a
  ## query near its budget can decide where it declined. Concolic
  ## collection's scratch solves check in contexts of their own, so what the
  ## walk's context holds moves neither their spend nor their outcome.
  ## `mergeMemberships` merges a
  ## membership below the top level (under a disjunction, an `ite`, a
  ## `not`) with those of the same string that hold where it is read: `a
  ## or not s.contains(re"b")` beside `s.endsWith(re"b+")` was `sxUnknown`
  ## on Z3 4.13.4 (8.5M units). And a query's terms are made in its own
  ## context in one order, the query's: that moves wall time and units
  ## (`lastNl` 498,821 to 1,026,624 on 5.1, 1,106,184 before the slice).
  ## Provisional 231 (220 to 230 are held by slices still running). 219 ->
  ## 231.
  ##
  ##
  ## RFC-0005 S8bp (2026-10-03) — no walker search depends on what the
  ## walk, or an earlier walk on the thread, left in Z3's context. Every
  ## `checkCapped` step (not only S8bm's step 1) searches in a fresh
  ## context of its own: with thirty unrelated constants made before each
  ## query, the theory-free steps, (2), (3) and the no-string query all
  ## moved (Z3 5.1: (2) 401,123 units against 231,590). The per-thread
  ## kind probes build their terms in a context of their own, so a
  ## thread's first walk searches as its later ones do (Z3 5.1: a step-3
  ## search took 482,126 units in the first walk and 85,882 in the
  ## second). Both change which search decides a query under a budget.
  ## And a string's regex memberships, one of them negated, are decided as
  ## one membership of the intersection with the complement
  ## (`mergeMemberships`), with `contains` / `match` from a literal 0
  ## reading the string itself: S8ay's unbounded `s.endsWith(re"b+") and
  ## not s.contains(re"b")` was `sxUnknown` on Z3 4.13.4 (11.2M units) and
  ## is UNSAT in 4,733. Provisional 219 (215 to 218 are held by slices
  ## still running). 214 -> 219.
  ##
  ## RFC-0005 S8ca (2026-10-03, provisional) — S8bu's remainder. A call is
  ## not inlined when the native stack left below it is under what one more
  ## level needs (`nativeStackShort`): it declines in-band
  ## (`beBudgetExhaustedUnmodelled`, naming the native stack) whatever
  ## `maxCallDepth` says, where the walk overflowed the stack (SIGSEGV) on
  ## cpp and on a small thread stack. 225 -> 233.
  ##
  ## RFC-0005 S8bu (2026-10-03, provisional) — S8bs's remainder. Every
  ## query is decided beside the inverse of each signed Int view it holds
  ## (`int2bv(sbv2int(x)) == x` for an `int2bv` of a view, `sbv2int(x) ==
  ## sbv2int(y)` implies `x == y`; `bvIntInverseFacts`): an `int` read
  ## across the Int-heap / bit-vector bridge gave Z3 UNSAT queries it never
  ## decided, and `queryRLimit` now defaults to 250M and `queryTimeoutMs`
  ## to 10 minutes, so no query is unbounded under the defaults (an
  ## exhausted one declines). 222 -> 225.
  ## An `openArray[T]` is the seq it views (a seq, an array's elements, a
  ## `toOpenArray` slice, `iekSeqSlice.ssView`, whose bounds take the
  ## signed Int bridge); a `var` one is written back over what it views
  ## (`iekSeqSplice`).
  ## `mitems` / `mpairs` make the loop variable the element itself.
  ## A path into an address-taken variable steps through an array element,
  ## at a constant or a symbolic index.
  ## A by-value seq of an address-taken seq is a `view` of its cell, which
  ## declines once the cell is assigned whole or resized; `p[][i] = v` is
  ## modelled.
  ##
  ## RFC-0005 S8br (provisional 229; 224-228 held by slices still running)
  ## — S8bk's remainder. A call in a by-address actual's index
  ## (`touch(gArr[nextI()], f())`) is evaluated once, where the argument
  ## stands, into a `let` the lvalue then names (`hoistIndexCalls`): the
  ## copy-in, the copy-out and S8an's cell reach the element through it.
  ## Before, the copy-out re-parsed the call: an array element declined
  ## (`unsupported nnkAsgn shape`), and a seq element called it twice (a
  ## false `sxSat` and a false `sxUnsat`). A by-address argument whose index
  ## check no snapshot carries (`gH.s[gi]`) declines only when a later
  ## argument may write a location its lvalue reads (`laterLeavesLvalue`,
  ## S8as/S8ax's write summary); S8bk declined it whenever a later argument
  ## may write anything. 223 -> 229.
  ##
  ## RFC-0005 S8bs (2026-10-03, provisional) — a `var` actual whose
  ## variable has an address cell was copied in and written back, so a
  ## callee's write through the pointer was clobbered; an object's address
  ## cell lived in its whole-pointee heap, not the field heaps its writes
  ## use. A call's `cVarLocs` (canonicalized) name where each copied,
  ## `addr`, by-pointer or memory-sharing argument came from; the callee's
  ## formal is bound to the variable's cell along that path, element cells
  ## are shared with a by-value seq, and anything the walk cannot bind
  ## declines. An inlined iterator's formals name the caller's locations as
  ## Nim's expansion does (they were copies). 217 -> 222.
  ##
  ## RFC-0005 S8bw (2026-10-03) -- S8bn's remainder. Provisional 227. A
  ## module-level global read before any write is a value of its declared
  ## type (`iekVar.vGlobalTy`), never an `int` stand-in, and every receiver
  ## a global, a capture or a heap read reaches declines in-band where it
  ## was a walker fault (`gArr[2] = k`, `gSeq.pop()`, `gSeq.map(f)`); a
  ## discriminator reassignment of an unbound object declines where it was
  ## dropped (a false `sxSat`). Verdicts move and the IR gains a field, so
  ## cached entries rotate.
  ##
  ## RFC-0005 S8bn (2026-10-03) -- S8bh's remainder, all precision.
  ## Provisional 215. A `ptr` witness replays whatever the parameter order
  ## and when aimed at a global or a `var` parameter (`@aim:`); a `var`
  ## formal whose actual is a local never addressed is no pointer's target;
  ## a `ptr` may address a field or element of a by-value aggregate `var`
  ## parameter or global, or an element of a seq held in the heap (S8ax's
  ## identity: root, path, snapshot index), declining once the path
  ## resized the seq; an always-raising void closure is a raise; a call
  ## through a proc field (by value, or a heap field's shadow code over the
  ## procs assigned to it) and a method call (dispatched on the run-type
  ## tag) are walked, and an unknown target havocs the globals; `of` is a
  ## tag test and `nil` parses in every typed position; `{.inheritable.}`,
  ## `of RootRef` and case-object hierarchies share S8bh's address space;
  ## a parameter's run-type tags lie in its static type's subtree; S8bk's
  ## late address on S8bh's indirect-call path. Verdicts move (sxUnknown
  ## to sxSat / sxUnsat) and the IR gains fields (`cVarPtrSafe`,
  ## `ccVarPtrSafe`, the variant hierarchy fields), so
  ## cached entries rotate.
  ##
  ## RFC-0005 S8ce (2026-11-02) — S8bx's remainder; provisional number (the
  ## channel assigns the final one at merge). 228->238. SOUNDNESS: nim-z3's
  ## lifecycle hooks wrapped their bodies in `try/except`, and a hook run on
  ## the raise path with the error flag set (C backend, goto exceptions)
  ## took the in-flight exception as its own and cleared it, so ANY raise
  ## crossing a live Z3 term's destroy was lost and the walk went on to a
  ## false verdict. S8bx had closed extraction alone. The hooks are now
  ## raise-free by construction (nim-z3 `rfc-0005-s8ce`, milpa.lock), so every
  ## raise reaches `runSymexCaught`: a run that was silently decided on C is
  ## `sxUnknown` + `weInternalWalkerFault`, as on C++. S8bx's raise hook
  ## (`extractionRaiseHook`) is removed; its pins stay green.
  ##
  ## RFC-0005 S8bx (2026-10-03) — S8bl's remainder; provisional number (the
  ## channel assigns the final one at merge). 213->228. SOUNDNESS: a raise
  ## inside witness extraction (which runs in the walk since S1c) was lost
  ## on the C backend -- a call's result temporary destroyed on the raise
  ## path without the error flag cleared ran nim-z3's `termDestroy`, whose
  ## `try/except` consumed the in-flight exception -- and the walk went on
  ## to a false `sxUnsat` (or a half-extracted winner). Every raise inside
  ## extraction is now recorded as it is raised (`extractionRaiseHook`),
  ## ends the walk, and makes the run `sxUnknown` + `weInternalWalkerFault`
  ## on both backends.
  ## The seq witness reader and the renderability predicate share one
  ## classifier (`seqWitnessReader`): a placeholder seq of an element no
  ## reader reads crashed the compile. SOUNDNESS: an `mpairs` / `mvalues`
  ## view passed to a call with its Table was two copies of one location
  ## (swapped verdicts); the walker keeps the two formals equal in the
  ## callee (`cViewAliases`, `syncAddrCells`). SOUNDNESS: a key removed
  ## from a Table while iterating it, the length kept, followed the
  ## enumeration taken at loop entry (a false sxUnsat / sxSat for one entry;
  ## Nim's slot walk depends on the hashes): the path declines
  ## (`iekTabRemovedSince`). A string's `setLen` binds a fresh byte leaf
  ## equal to the prefix / extension, so a byte read of a symbolic string's
  ## result decides on both pinned Z3s (was `sxUnknown`).
  ##
  ## RFC-0005 S8bl (2026-10-02) — S8bc's remainder; provisional number (the
  ## channel assigns the final one at merge). 203->213. SOUNDNESS: a system
  ## magic with a `var` parameter was registered with an empty body, so its
  ## write was dropped (`swap`, a string's `setLen`, `s[i].add c`: false
  ## sxSat) or its parse crashed the compile (`wasMoved`, `move`); each is
  ## modelled (`isSetLen` for `setLen`) or declines naming the magic
  ## (`varParamMagics`). `add` to a seq of an unbacked element is a
  ## placeholder decline (was a walker fault); a plain type alias is its
  ## target; `mpairs` / `mvalues` write the table; a Table length change
  ## while iterating raises `AssertionDefect`; a seq element's ref parts
  ## are witness positions, and a nested seq renders up to 2^20 elements.
  ## Every string table key term is a byte string (an unconstrained key of
  ## another path's enumeration crashed witness extraction: a false sxUnsat
  ## on the C backend). An assumed `s == "lit"` binds `s` as the literal, a
  ## ground one-character `indexof` folds, and a clean call result that
  ## folds to literals is bound as them (the unrecognised pair loop over a
  ## pinned string: 640-750 s to under a second). A loop path still active
  ## at the unroll bound whose pc is contradictory is dropped, and an `if`
  ## guard that folds to a literal takes one side only. `seq.delete`
  ## shifts the tail down; `for x in [a, b]` binds the literal; borrow
  ## views reach every parser type query.
  ##
  ## RFC-0005 S8bq (2026-10-03) — S8bi's remainder. A `newSeq` /
  ## `newSeqOfCap` / `newSeqUninit` length above 2^20 is declined, scoped
  ## to its path, as S8bc declines `newSeq`'s (it was modelled as an
  ## allocation that succeeds: a false sxSat); a decline reached only on a
  ## path no execution takes is dropped (S8bc's rule, ported). A `Regex`
  ## built by `re`/`rex` outside a regex call is a constructor call (a
  ## rejected pattern raises `RegexError`). Builtin `set[T]` values are one
  ## bit-vector (`itBitSet` / `iekBitSet`): membership, `incl`, `excl`,
  ## `+ - * <= < ==`, `card` and literals, the literals' elements
  ## non-constant too. `newSeqUninit` taints only a read of an element no
  ## write reached. Provisional 220.
  ##
  ## RFC-0005 batch 4 (2026-10-02) — S8bb (on S8ay), S8bc (on S8at), S8be
  ## (on S8ax) and S8bh (on S8bf) were built on the channel with
  ## provisional numbers and land stacked on batch 3 as one integration
  ## branch under ONE walker number. Their bullets follow, each naming its
  ## provisional number. The stack's own changes: a signed `int` heap leaf
  ## of a leaf-split seq element (`heapLeafTerm`), S8bh's inherit-tag store
  ## and its `ptr`-target family store are in the heap's value sort
  ## (`heapStoreValue`; S8ax's Int-sorted heaps), and `intHeapIsInt` is set
  ## before any parameter is allocated (a `Table` of a tuple parameter was
  ## ill-sorted). S8be's call through a proc-valued expression (`t.f(x)`)
  ## goes through S8bh's `closureCallIR`, so its `var` writes land (they
  ## were dropped: a false `sxSat`), and a closure call emits S8ax's
  ## computed-index alias guard as a direct call does. A closure raise
  ## carries S8as's by-reference writes and S8bh's `var` outs both, logged
  ## in S8bb's `raiseOrder`. A `for` over a table built from the empty one
  ## asserts each key it visits is one of the keys stored
  ## (`constFalseStoreKeys`): `s += k * v` over `pairs` ran Z3 4.13.4 out
  ## of budget once batch 3 moved what its context held. 209 -> 217.
  ##
  ##
  ## RFC-0005 S8bi (2026-10-02) — S8bb's remainder, part A. A call through
  ## a closure, a `map`/`filter` over one, a borrowed arithmetic operator,
  ## every regex call and `newSeq` are raise sites for the short-circuit
  ## guard (`rhsHasInlineDefectFork`): in a `while` guard they were lowered
  ## whether or not the short circuit reached them (a false sxSat; an
  ## undecided pattern tainted a path that never ran it). A closure call's
  ## exit facts are placed in evaluation order (`rskClosureExit`), not on
  ## every raise of the expression: a raise evaluated before the call was
  ## forked under them (a false sxUnsat), and an inline `s[i]` is
  ## evaluated before a later operand's hoisted `let`s. `newSeq[T](n)`,
  ## `newSeq(s, n)`, `newSeqOfCap` and `newSeqUninit` are modelled (they
  ## aborted the compile); `k in {..}` / `notin` over a set literal of
  ## constants is the disjunction of its elements (it declined). The regex
  ## replace recursions carry fuel. Batch 3 is 209, S8bh 208.
  ##
  ## RFC-0005 S8bt (2026-10-03) — S8bj's remainder. SOUNDNESS: the walker
  ## reads a regex only when std/re's libpcre is a build the model is
  ## verified against (`pcre_engine.pcreLibs`, version string and
  ## engine); any other library declines every regex call (S8bj recorded
  ## it in the cache key but read it with 8.45's model). The JIT (8.37,
  ## the Windows legs) is its own engine model (`peJit837`: its prefix
  ## scan, SKIP and SKIP:NAME semantics). A LIMIT between 0 and the default
  ## is modelled by `match()`'s call and depth counts. Mixed (*SKIP:NAME)
  ## carries `ignore_skip_arg` across attempts. UTF mode reads (*UCP),
  ## `\p`, Unicode case folding and (*ANY)'s multi-byte newlines from
  ## generated 8.45 tables (8.37's differing classes decline). Plain UTF
  ## patterns take a lazy Z3-regex route past the automaton caps.
  ## replace gets facts (lengths, sure and first bytes) for every pattern
  ## and `by`.
  ##
  ## (Prior: 211.)
  ##
  ## RFC-0005 S8bj (2026-10-02) — the regex constructs S8bb left
  ## undecided or declined. The backtracking verbs `(*COMMIT)`,
  ## `(*PRUNE)`, `(*SKIP)`, `(*SKIP:NAME)`, `(*THEN)` and the marks follow
  ## pcre_exec.c: the attempt is an ordered agenda (`pcre_select.nim`) in
  ## which a verb's item sits after the continuation it guards and THEN
  ## jumps to the end of the alternative of its innermost multi-way group;
  ## the search runs PCRE's start-of-match scan (first character, line
  ## start, start bits; `pcre_startopt.nim`, pinned against `pcre_fullinfo`)
  ## and its bumpalong with the CRLF start skip (S8bb declined where the
  ## skip was observable: `crlfSkipSeen` is gone). `(*LIMIT_MATCH=0)` /
  ## `(*LIMIT_RECURSION=0)` are the error of the first `match()` call, after
  ## the minimum-length and required-character checks; a limit between 0
  ## and PCRE's default declines. UTF mode reads characters as UTF-8 byte
  ## sequences (code points up to U+00FF are not Nim bytes there; an
  ## invalid subject is PCRE_ERROR_BADUTF8, a start inside a character
  ## PCRE_ERROR_BADUTF8_OFFSET; `replace` returns such a subject as is).
  ## `(?m)` gives `^` / `$` their line meaning under every newline
  ## convention, and `(?X)` its compile-time errors. `replace` for every
  ## pattern S8bb's run does not read is the agenda's step table
  ## (`regex_parser.replaceStepZ3`). Under a JIT-enabled libpcre
  ## (`pcre_engine.nim`, asked at walk time; the cache key records it) the
  ## unanchored calls whose result the JIT computes differently decline.
  ## Provisional 211 (the S8bj slot).
  ##
  ## (Prior: 201.)
  ## RFC-0005 S8bb (2026-10-02) — S8ay's remainder. An expression's raises
  ## drain in evaluation order (`WalkCtx.raiseOrder`), not a fixed sink
  ## order, and an `if` guard that raised on every path (a rejected
  ## pattern) is walked no further: a raise written after another in one
  ## `while` guard, or after a rejected pattern, was a false sxSat.
  ## `findBounds` binds a compound receiver or `start` to a temporary
  ## (it declined). `matchLen`, `endsWith` and `findBounds`' `last` on a
  ## pattern whose match PCRE picks by priority (`a|ab`, `a*b`, `(ab)+`,
  ## an anchor away from the edges) follow PCRE's order through the
  ## languages of `pcre_select.nim` (they declined); `match` and
  ## `startsWith` with an inner anchor too, and `contains`, `find` and
  ## `findBounds` with one through a search automaton (all declined).
  ## The pattern reader reads named groups, inline options (`(?i)`,
  ## `(?s)`, `(?x)`, `(?U)`, `(?J)`), `\p{..}` / `\P{..}`, `(*UCP)` and
  ## the verbs whose meaning does not depend on PCRE's optimizations
  ## (all ⊤ before). The captures overloads (`match` / `matchLen` / `find`
  ## / `contains` / `findBounds` with `matches`, and `=~`) write each group
  ## of PCRE's chosen match by std/re's rule (`iekStrCaptureRe`; they were
  ## ⊤). A string merge (`iteSV`, e.g. any `array[N, string]` element
  ## read) is Z3's `ite`, no longer a fresh symbol. The newline
  ## conventions (`(*CR)`, `(*CRLF)`, `(*ANYCRLF)`, `(*ANY)`, `(*LF)`) set
  ## `$` / `\Z` / `.` and the run's final-newline reading, and `(*ACCEPT)`
  ## ends the match where it is reached (both ⊤ before). `replace(s, re,
  ## by)` for an alternation, an anchor or a pattern that can match empty
  ## is PCRE's priority run with Nim's NOTEMPTY_ATSTART retry
  ## (`regex_parser.replaceRunZ3`; it declined).
  ## Provisional 201 (S8ba holds 200).
  ##
  ## RFC-0005 S8bc (2026-10-02) — S8at's remainder; provisional number (batch
  ## 2 takes 202; the channel assigns the final one at merge).
  ## 193->203. `getOrDefault` is modelled, and a mixed bool/int `and`
  ## declines in-band (was a walker fault). A non-operator `{.borrow.}`
  ## routine is its base routine. A seq of a tuple or object element is
  ## held leaf-split, one data array per leaf (was unbacked in every
  ## position); a recursive value object is unrolled to
  ## `maxRecursiveValueDepth` and declines past it
  ## (`seRecursiveValueDepth`). `insert` on an array element or Table value,
  ## `newSeq` (`iekSeqNew`, batch 5), Table iteration (`isTabKeys`) and
  ## `mgetOrPut` are modelled; `inc`/`dec` on any receiver but a bare int
  ## variable was silently dropped and is now the assignment. A decline on
  ## an infeasible arm is dropped, not tainted. An inlined iterator keeps
  ## its typed parameters, and an int conversion of a constant folds.
  ## Provisional 203; batch 4.
  ##
  ## RFC-0005 S8be (2026-10-02) — S8ax's remainder. Provisional, supersedes
  ## "197" (198..204 are the S8ay..S8bd siblings', landing separately).
  ## (1) An inert opaque call forks a raise of each `Defect` type its body
  ## may raise (`IRStmt.opaqueDefects`, scanned by the parser; `Defect` for
  ## one it cannot name), routed like its listed raises, a `finally`
  ## included. (2) An opaque raise is split into the subtypes the handlers
  ## in scope and a `tRaisedExn` filter name. (3) A routine's `{.global.}`
  ## variable is a module-level one under a scoped name, initialised once.
  ## (4) `int(high(int32))` and every widening of a 64-bit literal of a
  ## narrower type lowers (it faulted). (5) A `seq` or string index read by
  ## an operand is checked where the operand stands and read after a later
  ## operand's call; a read the check no longer covers declines. (6) A
  ## `while` guard orders its operands too, and a call left inline in a
  ## later operand is bound before the earlier operands' reads. (7) An
  ## opaque call that may run a closure havocs every capture cell, and takes
  ## a routine-typed argument. (8) A routine returning a tuple holding
  ## closures binds the tuple the callee built; a call through a proc-valued
  ## expression (`t.f()`) binds the callee first. (9) The call cache keys a
  ## callee threading globals or captures by their values at entry and
  ## caches it when no exit wrote one (`CallCacheEntry.outer`). (10) The
  ## fresh return of a walked or declined call to a signed or narrow int
  ## routine taking an Int-sorted argument is Int-sorted, bounded by its
  ## declared type. (11) `addr s[i]` of a routine's seq is an element cell
  ## (`isNew.nAddrIdx`, `Path.elemCells`): identified by the seq and the
  ## index as `addr` evaluated it, kept equal to the element after every
  ## statement, inherited and carried by `var` formals and captures, dead
  ## once the seq is resized or assigned whole (a dereference or comparison
  ## that may reach it declines). `addr o` of a case object is a cell over
  ## its field-split heaps; `addr o.a` of an arm field is an alias that
  ## declines after a statement that may change the arm. (12) A replay runs
  ## on its own thread, abandoned past `replayTimeoutMs`
  ## (`feReplayTimedOut`, never a confirmed `sxSat`). Provisional 205;
  ## batch 4.
  ##
  ## RFC-0005 S8bh (2026-10-02) — S8bf's remainder. (1) A call through a
  ## proc value applies the call's effects as a direct call does: a `var`
  ## formal's exit value is written to its actual (by name, through a
  ## temporary written back on return and on raise, or an `addr` cell),
  ## one location passed twice runs a body specialised to it, and two heap
  ## peers branch on their refs' equality (`closureVarOuts`,
  ## `lambdaAliasBodies`); the writes were dropped, a false `sxSat`. (2) A
  ## `ptr` of unknown origin addresses its own cell or a target chosen by
  ## the free input arrays `<T>__@ptrsel` / `<T>__@ptrobj__<K>`: a field
  ## family the path materialised, a global, or a root `var` parameter. It
  ## was assumed disjoint from them, a false `sxUnsat`. (3) A ref hierarchy
  ## names one address space: the sort keys on the root, a field's heap on
  ## its declaring type, a derived type carries its ancestors' fields, an
  ## up-conversion is the operand and a down-conversion checks the run-type
  ## tag (`ObjectConversionDefect`). Provisional 208; batch 4.
  ##
  ## RFC-0005 S8bm (2026-10-02) — step 1's search no longer depends on the
  ## walk's context. Z3's search on a walker query followed what the
  ## walk's shared context already held: S8ay's facts-first check, run
  ## before step 1, moved B1-1's target query from 172,215 units to
  ## 3,365,417 (Z3 5.1), and one unrelated constant created before it
  ## moved it to 5,280,185. `checkCapped`'s step 1 now searches in a fresh
  ## context of its own (the query translated in, a model translated
  ## back), so its cost is a function of the query alone; and a byte
  ## test on an element of a `str.substr` of a byte leaf (a slice's
  ## element) takes its character form, as one on the leaf does (B1-1:
  ## 5,711,742 units lowered against 24,467). Both change which search
  ## decides a query, and so the walk's outcomes under a budget.
  ## Provisional 214 (210 to 213 are held by slices still running).
  ## 209 -> 214.
  ##
  ## RFC-0005 S8bk (2026-10-02) — address-of-argument timing. Nim takes a
  ## `var` / `addr` actual's address at the call, after every later
  ## argument (`T1_ = moveP(); touch(&(*gP).x, T1_)`); the walk copied the
  ## value in (and filled S8an's cell, and read S8bd's element base) where
  ## the argument stood and wrote it back through the late address: a false
  ## `sxSat` when a later argument's call rebinds the lvalue's ref, moves
  ## its index or writes the cell. The lvalue is now read at the call
  ## (`placeLateAddr`); an index check stays where it stands and a path on
  ## which a later call changed what it read declines
  ## (`feEvalOrderUnmodelled`). Provisional 212 (210, 211 held). 209 -> 212.
  ##
  ## RFC-0005 S8bg (2026-10-02) — S8bd's remainder. (1) `byRefSub` accepts
  ## a representation-preserving conversion (`distinct` unwrap/rewrap,
  ## `range` to base) wrapping a by-reference lvalue as a whole
  ## (`int(b.m)`) -- modeled through, not declined; a `ref`/`ptr`
  ## inheritance up/downcast is deliberately left declining (the heap model gives
  ## every declared ref/ptr type its own Z3 sort, so substituting through
  ## one is a sort mismatch at walk time, a safe `weInternalWalkerFault`
  ## taint, not a working case). (2) A `var`/`addr` actual reached through
  ## a `cast` (`cast[ptr T](p)[]`) gets its own scoped decline naming the
  ## cast, in place of a crash the generic read machinery hit for it
  ## (`lowerLeafInExpr`'s container-kind assert, given a declined cast's
  ## dummy value). (3) `geDistinctBijectivitySkipped` walks the whole
  ## `distinct` chain (`baseIsDecidable`, already recursive) before judging
  ## non-decidability, instead of `isBijectivityBaseSym` on the immediate
  ## base's own representative (a nested `svDistinct` for a distinct of a
  ## distinct, never a bijectivity-primitive kind regardless of the real
  ## base): a `seq[Km]` (`Km = distinct Meters`, `Meters = distinct int`)
  ## no longer wrongly claims a non-decidable base. Provisional 218 (base
  ## walker 209; 210-217 held by slices still running).
  ##
  ## RFC-0005 batch 3 (2026-10-02) — S8ax (on S8as), and S8ba, S8bd and
  ## S8bf (one chain on S8au) were built on the channel with provisional
  ## numbers and land stacked as one integration branch under ONE walker
  ## number; 205 to 208 are held by slices still running. Their bullets
  ## follow, newest work first; each names its provisional number. The
  ## stack keeps S8ar's and S8bd's heap-depth measures both (the deeper
  ## decides, `heapDepthExhausted`). 202 -> 209.
  ##
  ## RFC-0005 S8bf (2026-10-02) — S8bd's soundness finding. Two `var` /
  ## `addr` heap actuals of one call that may be one cell through DIFFERENT
  ## refs (`let q = p; setBoth(p.x, q.x)`; a
  ## let chain, a tuple, a field of another ref, two parameters) were
  ## copied in and out in argument order, not the callee's write order: a
  ## false `sxSat`. They are passed by reference (S8ba's specialisation),
  ## so the writes land on the heap in the callee's order; one that cannot
  ## be passed so declines (`varActualMayAlias`, `heapCellsMayMeet`).
  ## Provisional 206; batch 3.
  ##
  ## RFC-0005 S8bd (2026-10-02) — S8ba's remainder.
  ## (1) A bit-vector `i` whose Int views `bv2int(i)` and `bv2int(i +- c)`
  ## both meet a length is linked by the exact two's-complement wrap
  ## (`bvOffsetLinks`): `i < s.len and i + 1 > s.len` went from ~41M units
  ## and `sxUnknown` to a decided `sxUnsat`. (2) A `seq` of a distinct
  ## type has a witness (rendered and replayed); it was a scoped
  ## `feUnsupportedWitnessType` decline. (3) `maxHeapDepth` bounds the depth
  ## of a dereference chain (`heapChainDepth`), not the count of every
  ## dereference on a path, which is held to `heapDerefsPerPathCap`: a SUT
  ## that read one object nine times declined `heDepthExhausted` at the
  ## default 8. (4) S8ba's by-reference specialisation takes an element's
  ## ref (`a[i].x`, the index read once, before the call), a user call's
  ## result (`getBox().x`, called once) and a generic callee (specialised
  ## per instantiation); each was S8au's `feUnsupportedOp` decline. A
  ## by-reference actual is lowered once, as its base. Provisional 204;
  ## batch 3.
  ##
  ## RFC-0005 S8ba (2026-10-02) — S8au's remainder.
  ## (1) Every declining arm that owns a result binds it (a seq index or
  ## pop on an unsupported receiver, a variant construct): the unbound
  ## compiler temporary was read as an unmodelled global
  ## (`feGlobalReadUnmodelled` naming `__sym_idx_N`); a parser temporary
  ## read unbound is now `weInternalWalkerFault`. (2) A `seq` of a distinct
  ## type is modelled: the backing array holds the base sort and a read
  ## re-boxes; `.add` stores every backed element kind (it stored an `svInt`
  ## element as the constant 0, a false `sxUnsat`, and declined int32,
  ## string and float elements). (3) Step 1c states `len <= high(int)` for
  ## every string / seq length its caps name. (4) A heap `var` / `addr`
  ## actual a global or capture of the callee also reaches is passed by
  ## reference: the callee is specialised to it (S8au declined). (5) A
  ## split's axioms are built once, at the first query reaching it, in
  ## lowering order. Provisional 200; batch 3.
  ##
  ## RFC-0005 S8ax (2026-10-02) — S8as's remainder.
  ## (1) The call cache is keyed by the actuals themselves (a bucket per
  ## argument-shape hash, compared term for term) and by the drops the
  ## summary's walk decided against its context: a hash collision replayed
  ## another call's return. (2) Outside a recursion an `if` arm holding a
  ## loop or a call is feasibility-checked, adaptively per site; an arm
  ## that only declines always is. (3) Past `maxCallDepth` a recursion its
  ## arguments bound is followed up to `maxRecursionDepth` (default 24); a
  ## call past it declines naming both budgets; a body that may recurse
  ## twice on one execution is not extended, nor is anything under an
  ## extension once it reached the hard budget. (4) A signed `int` heap
  ## under Int semantics has Int-sorted cells (any width, ranged too); a
  ## bit-vector stored and read back is the same term (a conversion memo
  ## and read-over-write). (5) An inert opaque call havocs the heap cells
  ## its arguments, globals and captures reach (any cell for a cast, asm,
  ## a method or foreign code) and forks the raises it may make;
  ## `feOpaqueEffectHavoc` (`dcFreshSymbol`). (6) A closure's by-reference
  ## captures live in an env cell (`capCellName`), threaded as a global, so
  ## a closure applied away from the frame that built it reads and writes
  ## the variable as it stands. (7) Operands are read where Nim reads them:
  ## a constructor element and an eager argument before a later call, an
  ## inline read after it; a checked inline read a later call changes
  ## declines (`feEvalOrderUnmodelled`). (8) `addr x` of a routine's
  ## variable is an address cell (`addrCellName`, `isNew.nAddrOf`): a `ptr`
  ## that holds `x` for the frame's lifetime, kept equal to `x` after every
  ## statement, inherited by a callee through a capture or a `var` formal
  ## and carried back; a dereference or comparison of a pointer that may
  ## name a returned frame's cell declines (`feUnsupportedOp`). `let p =
  ## addr` of a computed index or a seq element is an alias checked where
  ## `addr` takes it; a use after a statement that may resize the seq
  ## declines. (9) Two by-address arguments on paths that part only at
  ## computed indices decline only on the paths where the indices may be
  ## equal; two fields of a variant arm are two locations. Provisional 197;
  ## batch 3.
  ##
  ## RFC-0005 batch 2 (2026-10-02) — S8ar, S8at, S8as, S8au, S8av, S8az,
  ## S8aw and S8ay were built in parallel on the channel tip (S8at on S8ar,
  ## S8az on S8av, S8ay on S8aw), each with a provisional number, and land
  ## stacked as one integration branch under ONE walker number. Their
  ## bullets follow, newest work first; each names its provisional number.
  ## 190 -> 202.
  ##
  ## RFC-0005 S8ay (2026-10-02) — the `std/re` entry points get their own
  ## formulas (`regex_parser.lowerRegexEntry`) over a PCRE-faithful byte
  ## reader (`pcre_syntax.nim`): `contains` is an occurrence in
  ## `s[start..]`, `match` a prefix match there (both were full-string
  ## membership with `start` dropped -- false sxSat and sxUnsat both),
  ## `start` past the end is PCRE_ERROR_BADOFFSET (`match` true, `find`
  ## -24), `startsWith` / `endsWith` / `find` / `matchLen` / `findBounds`
  ## are lowered (leftmost and PCRE-chosen matches via definitional
  ## constraints), `start` outside int32 forks RangeDefect. `.` excludes
  ## `\n`; `\D \W \S` are complements; `\s \h \v`, POSIX classes, anchors `^
  ## $ \A \z \Z` read as PCRE does. `re` vs `rex` rides in the IR (`strOp`
  ## is `<entry>:<re|rex|?>:<pattern>`). A pattern PCRE rejects raises
  ## `RegexError` with Nim's exact message (new `regexRaiseMsgs` sink, the
  ## last `drainScalarRaiseForks` stage). findAll / split / replacef /
  ## multiReplace / captures decline instead of aborting the compile. Regex
  ## replace over a receiver of unknown length is an exact recursive
  ## function past the 16-byte unroll (no fresh arm). `checkCapped` runs
  ## step 1c's uncapped half first (step 0, `factsFirstRLimit`), so a query
  ## only it refutes no longer runs out step 1's budget first (the same
  ## UNSATs (1b) / (1c) reached after step 1, at a fraction of the cost).
  ## Provisional 198; batch 2.
  ##
  ## RFC-0005 S8aw (2026-10-02) — regex `replace(s, re"p", by)` is lowered
  ## by the walker (`runtime_strings.nim`, `regexReplaceShape` /
  ## `regexReplaceUnrolled`) for a literal, a one-byte class and a class
  ## under `+`: every leftmost non-overlapping PCRE match, unrolled per
  ## position (exact for a receiver of known length, `ite(len <= 16, exact,
  ## fresh)` plus `seZ3StringIncomplete` otherwise). It was a
  ## `seZ3VersionMissing` fresh stand-in on every build (the gated
  ## `str.replace_re` is first- and shortest-match, and Z3 leaves it
  ## `unknown`); other shapes decline `seZ3StringIncomplete`, naming the
  ## construct. Verdicts change: a concrete-receiver claim is now decided.
  ## And `seqRangeFacts` emits the join "`seq.last_indexof(s, t)` is at
  ## least every found `str.indexof(s, t, i)`", which S8aq declined because
  ## Z3 cannot refute its negation: links are held to S8ai's bar, their
  ## truth enumerated exhaustively. A first index past the last is now
  ## `sxUnsat` (was `sxUnknown`). Provisional 196; batch 2.
  ##
  ## RFC-0005 S8az (2026-10-02) — S8av's own remainder. The cache VALUE is
  ## widened a third time: the `:sat` witness entry (`CachedWitness`) and
  ## each `:raised:<type>` sentinel (`CachedRaised`) now ALSO carry their
  ## `seq[FindingGap]` in the entry's metadata, the same way S8av widened
  ## the `:unsat`/`:unk` verdict sentinel below — so a served `sfSat` or
  ## `sfRaised` cache hit reports the SAME per-cause `gaps()` view a cold
  ## run would (`symex.nim`'s `saveSymexWitnessImpl`/
  ## `loadSymexWitnessesImpl`/`saveSymexRaisedImpl`/`loadSymexRaisedImpl`,
  ## sharing S8av's `gapsMeta`/`storedGaps` encode/decode pair rather than
  ## each growing its own). No solving semantics changed. Same convention as
  ## S8av: the bump orphans every pre-S8az `:sat`/`:raised` entry (the next
  ## miss re-derives with gaps attached), and an entry under the current key
  ## that still lacks gaps metadata (e.g. a hand-built test double or
  ## third-party writer) degrades to a hit with empty `gaps` rather than a
  ## second miss — soundness remains the load-bearing field; gaps is
  ## best-effort detail on top of it. Provisional 199; batch 2.
  ##
  ## RFC-0005 S8av (2026-10-02) — S8am's and S11's remainder, item 3. The
  ## cache VALUE is widened again: a persisted `:unsat` / `:unk` verdict
  ## sentinel now also carries its `seq[FindingGap]` (S11's `gaps()`,
  ## already Z3-free) in the entry's metadata, so a served `sfUnknown` (or
  ## `sfUnsat`) cache hit reports the SAME per-cause view a cold run would
  ## (`symex.nim`'s `CachedVerdict`/`saveSymexVerdictImpl`/
  ## `loadSymexVerdictImpl`). No solving semantics changed — this is the
  ## same "cache value grew a field" shape as S11's own soundness bump
  ## below, and follows its convention: the bump orphans every pre-S8av
  ## verdict entry (so the NEXT miss re-derives with gaps attached), and an
  ## entry under the current key that still lacks the gaps metadata (e.g. a
  ## third-party writer) degrades to a hit with empty `gaps` rather than a
  ## second miss — soundness remains the load-bearing field; gaps is
  ## best-effort detail on top of it. Provisional 195; batch 2.
  ##
  ## RFC-0005 S8au (2026-10-02) — the S8an / S8ag remainder. (3) A
  ## copy-in/copy-out `var` actual, or an `addr` actual, whose heap cell a
  ## global or a capture the callee reaches (directly or through the user
  ## routines it calls) can also hold, is a scoped `feUnsupportedOp`
  ## decline: the callee's write through that global was lost to the
  ## write-back (a false `sxSat`). A `var ptr` formal passed a local `p =
  ## addr x` is S8an's local pointer, modelled (was `heUnsafeCast`). (4)
  ## Every `find` needle -- a literal of any length, a computed one (the
  ## empty needle by a `len(c) = 0` case split) -- and every `rfind` lower
  ## to the S8ag index split, not Z3's `str.indexof` / `seq.last_indexof`;
  ## an rfind split is linked to each find split of its haystack and needle
  ## (a found index is at most the last one), and a literal needle of 2..16
  ## characters states its characters at the match. S8aq's "declined"
  ## `foundExceedsLast` label is now `sxUnsat`. (5) The split chain facts
  ## link consecutive splits of a haystack, not every pair. (6) `c notin t`
  ## takes the cheaper form for the linked Z3 (`notInFormFor`: 5.x the
  ## regex, 4.x `not contains`). Items 1 and 2 (local distinct values, the
  ## negative `div` fixed point) were closed by S8ad (walker 175) and are
  ## pinned again in `tsymex_rfc0005_s8au_remainder`.
  ## Provisional 194; batch 2.
  ##
  ## RFC-0005 S8as (2026-10-02) — S8an's remainder. Inside a recursive frame
  ## an `if` arm (or else path) whose query is UNSAT is dropped before it is
  ## walked. An inert opaque call carries an effect summary
  ## (`IRStmt.opaqueHavoc`: the module-level `var`s and nested captures its
  ## routine may write, transitively; `*` for a method or a bodiless foreign
  ## routine) and every name in it holds a fresh value afterwards
  ## (`feGlobalHavoc`, `dcFreshSymbol`). A global read before the walk
  ## writes it holds its entry value (`SymexProgram.globals`): a `let` with
  ## a literal initialiser exactly, anything else a fresh value
  ## (`feGlobalHavoc`). A closure body's write to a global, or to a capture
  ## of a closure applied in the frame that built it, is written back to the
  ## caller (`closureEnvWrites`, raise exits included); a closure call in a
  ## short-circuit operand forks as an inline defect would. `let p = addr
  ## a[2]`, several pointers in one section and a re-point by a statement of
  ## the list are modelled, and the argument alias check is by path. The
  ## 64-bit `int` heap is Int-sorted. Provisional 192; batch 2.
  ##
  ## RFC-0005 S8at (2026-10-02) — S8ar's remainder. An anonymous-tuple
  ## pointee's `new` zeroes it (a false sxSat); a by-value case-object field
  ## is a tree-valued heap cell, and a whole-pointee read of a ref case
  ## object reads the same heaps its fields do; a symbolic index into an
  ## array of seqs merges the elements exactly; a `distinct` over a
  ## composite base is lowered through its base (index, `len`, field);
  ## `a[i].add x` on an array element and `t[k].add x` on a Table value
  ## mutate in place; a Table's absent-key `[]` raises `KeyError` (the
  ## handler was dead: a false sxUnsat); Table keys may be floats (`-0.0`
  ## and `0.0` one key, a NaN never found) and values may be a backed seq,
  ## HashSet or Table (one data array per leaf); a 2^32-cell key domain no
  ## longer faults; an inlined iterator parameter's conversion declines
  ## instead of failing the compile. Provisional 193; batch 2.
  ##
  ## RFC-0005 S8ar (2026-10-01) — S8ap's remainder. A seq of the object's
  ## own ref type classifies; `seq[string]` elements and `insert` are
  ## modelled; value field chains rooted at a ref object's field
  ## (`p.inner.s.add v`) write the field back; tuple / object / array /
  ## scalar-distinct fields are tree-valued heap cells, zeroed by `new` and
  ## constructors; a Table of any backed key (string or integer-like) and
  ## value (integer-like, string, float) type is modelled and rendered; a
  ## ref pointee's unrenderable container no longer demotes the parameter;
  ## the heap-depth budget counts heap steps; a constant array index selects
  ## without a merge; a distinct-over-composite store declines instead of
  ## building an ill-sorted term. Provisional 191; batch 2.
  ##
  ## RFC-0005 batch 1 (2026-10-01) — S8ag, S8am, S8an, S8ap, S8aq and S11
  ## were built in parallel on the channel tip, each with a provisional
  ## number, and land stacked as one integration branch under ONE walker
  ## number. Their bullets follow, newest work first; each names its
  ## provisional number. 182 -> 190.
  ##
  ## RFC-0005 S11 (2026-10-01) — the public surface. The cache VALUE is
  ## widened: every persisted verdict (`:sat` witness, `:unsat` / `:unk`
  ## sentinel, `:raised:<type>` sentinel) carries its `Soundness` in the
  ## entry's metadata, and a hit serves it unchanged (`symex.nim`); an entry
  ## without it is a miss. The bump orphans every pre-S11 entry, whose
  ## absent soundness would otherwise read as a miss forever. Walker side:
  ## the Invariant-7 backstop fires on an `sxUnknown` whose errors taint
  ## nothing (was: whose error list is empty), so `soundness.runTaint` is
  ## never `{}` on an `sxUnknown`. Provisional 188; batch 1.
  ##
  ## RFC-0005 S8aq (2026-10-01) — S8ai's remainder. Three independent
  ## `checkCapped`/`seqRangeFacts` fixes, none changing an existing
  ## verdict (each closes a gap that previously fell through to the
  ## slower, still-correct uncapped steps, or was never reachable at
  ## all): (1) step 1c (the facts-based decision) no longer requires step
  ## 1's capped solve to have reached `zsUnsat` — a cancelled step 1
  ## (`zsUnknown`, out of budget) now takes the SAME budget-independent
  ## 1b/1c checks, since both are sound regardless of why step 1 did not
  ## return SAT. (2) The dropped link "L (`seq.last_indexof`) is at least
  ## every found `str.indexof`" is reformulated as a ground fact over a
  ## fresh `str.indexof(s, t, L)` term (searching from `L` finds `L`
  ## exactly when `L` is a real occurrence) — it validates within budget
  ## and, folded into the existing `indexOfs` collection, reuses S8ai's
  ## own pairwise ordering facts for the link. (3) `str.replace_all` is
  ## reachable under this project's own opt-in `-d:z3WithSeqReplaceAll`
  ## (a per-test-file `.nim.cfg`, `symexQueryStats`/`nelliVmAliasAudit`'s
  ## precedent; nim-z3 already ships the binding and its `Available()`
  ## guard unchanged) — the chokepoint now also catches nim-z3's own
  ## `Z3FeatureUnavailableError`, so a Z3 build with the define on but the
  ## symbol absent (below 4.16) still degrades honestly instead of
  ## raising uncaught. A fourth item (equality classes over the query's
  ## roots are syntactic, not closed under equalities the query only
  ## IMPLIES) is shown, not fixed: a missed implied equality costs step
  ## 1c a decision, never the walker a wrong one, since steps 2/3 still
  ## see the full theory. Provisional 187; batch 1.
  ##
  ## RFC-0005 S8ap (2026-10-01) — S8ao's remainder. A seq / Table /
  ## HashSet field (or bare pointee) of a `ref`/`ptr` object is held in the
  ## logical heap LEAF-SPLIT (one array per leaf of the value -- a seq's data
  ## and length, a table's data, presence and size, a set's members and
  ## size -- all indexed by the object's `Ref_T` address; `heapCellArrays`/
  ## `heapCellSelect`/`heapCellStore`, `runtime_heap.nim`), and a `string`
  ## field is read as well as written. Each read asserts the INPUT cell's
  ## well-formedness (`heapCellWfConds`), `new`/a constructor zero-writes
  ## such a field, and the witness renders it from the input heap. Before:
  ## `seUnsupportedCompoundSortLeaf` + `heUnsupportedPointeeRead` on any
  ## access, `heNewFieldZeroUnsupported` on every constructor. `del`/
  ## `insert`/`incl`/`excl`/`[]=` and `<field>[i] = v` on a dotted field,
  ## and `add` on a dotted string field, take the bare-symbol arm's IR over
  ## the field-write primitive (were N49 / "unsupported nnkAsgn shape").
  ## An uninitialised `var` of an `itUninterp` placeholder declines with the
  ## placeholder's own kind. Provisional 183; batch 1.
  ##
  ## RFC-0005 S8an (2026-10-01) — S8ac's remainder. A routine declared
  ## inside the code under test is walked (its declaration was
  ## `feUnsupportedStmtKind`): a direct call threads its captures -- the
  ## enclosing variables and parameters it names, transitively through the
  ## nested routines it calls (`ProcSig.captures`) -- into the callee's env
  ## and back out on every exit, a raise included; used as a value it is a
  ## closure over them. Module-level globals are named `__gl:<module>.<x>`
  ## and threaded the same way through every walked call (a callee's write
  ## was dropped, a silent false verdict), and the call cache skips a call
  ## that reaches one. A `var`/`addr` actual rooted at a global or a capture
  ## the callee can reach directly (`IRStmt.cGuardRoots`) is withheld from
  ## it and declines when touched; a closure body's write to a global
  ## declines (`ceCaptureByRefUnmodelled`). `addr lv` passed to a `ptr T`
  ## formal that keeps its pointer local is a heap cell for the call
  ## (`dCell`/`dwCell`, not counted by `heapDepth`), shared by every `addr`
  ## of one lvalue in the call and read back on every exit; `let p = addr
  ## x` whose uses are `p[]` and such arguments IS `x`; `p[] += v` is
  ## modelled. Provisional 183; batch 1.
  ##
  ## RFC-0005 S8am (2026-10-01) — S8z's remainder. Five closed gaps that
  ## change reachable VERDICTS (a program that previously forked a scoped
  ## decline, `sxUnknown`, can now report `sxSat`/`sxUnsat` through the
  ## newly-modelled path) — see `renderAsChoicesVersion`'s own "12" bullet
  ## above for the SIBLING rendering-only fixes this same slice made,
  ## which do not change any verdict and so do not belong here. (1) `s[i]
  ## += v`/`-=`/`*=`/`&=` on a SEQ ELEMENT, previously a scoped decline
  ## (`valueFieldTy`/`fieldStep` had no `itSeq` case). (2) `s[i] = f()` on
  ## a seq now checks the index bound BEFORE evaluating `f()`, matching
  ## Nim (probed against a compiled binary: an OOB `s[i] = raiser()` never
  ## runs `raiser`'s side effect, raising `IndexDefect` immediately) —
  ## A-normalisation (`userCallStmt`) hoisted `f()`'s call into the
  ## preamble ahead of the `isIndexAssign` statement's own WALK-time bounds
  ## check, so the call ran first regardless of the index; the array write
  ## arm already had the correct order (S8z's `valueFieldChecked`), but a
  ## bare seq element assignment did not. Both (1) and (2) force a
  ## discarded bounds-check read (`mkIndexStmt`) before the RHS/operand is
  ## parsed, reusing the SAME parsed index IR for the check and the real
  ## write (never re-parsing the raw index node, which would
  ## double-evaluate an impure one). (3) `low(a)`/`high(a)` on an ARRAY
  ## VALUE now fold to the array's declared first/last index, mirroring
  ## the pre-existing `isStringLow` carve-out; previously `calleeSym.strVal
  ## in ["low","high"]`'s non-int-family branch declined any array
  ## receiver (`feUnsupportedExprKind`). (4) `array[bool, T]` -- the index
  ## coerces `svBool` to `svInt` (0/1) at the two walker sites that read
  ## one (`isIndex`/`isIndexAssign`), not inside the shared
  ## `arrayIndexConds`/`arraySelect`/`arrayStore` helpers, which only ever
  ## took an int-family index and are also the `itSeq` index path's
  ## helpers (where a bool index cannot arrive); `arrayIndexBounds` now
  ## admits `itBool` (`lo=0, hi=1`) instead of declining it, and
  ## `fieldStep` admits an `itBool` symbolic index alongside `itInt` for
  ## the value-field-chain write path. (5) `Table[string, V]`/`HashSet[V]`
  ## witness PARAMETERS where `V` is `char`/`byte`/`uint8` are no longer
  ## routed to the `__unsupported_witness:` placeholder at `parseProc*`
  ## classification time (`isRenderableTableTy`/`isRenderableSetElemTy`'s
  ## `isCharAmbiguous` exclusion is gone, superseded by `IRType.isChar`
  ## resolving the render-site ambiguity it existed to avoid, below) — the
  ## placeholder forced every property over such a parameter to degrade
  ## `sxUnknown` regardless of the property, so admitting the real
  ## parameter type is verdict-affecting, not merely cosmetic. Provisional
  ## 183; batch 1.
  ##
  ## RFC-0005 S8ag (2026-10-01) — S8y's remainder. `str.indexof(s, c, i)`
  ## with a one-character literal needle (every closed form of the scan
  ## idiom, Q1/B3/B4, and a caller's `s.find(':')`) lowers to a fresh Int
  ## with the split axioms `s = pre ++ x ++ c ++ post`, `len(pre) = i`, `ix
  ## = i + len(x)`, `c notin x` (or -1 with no `c` in `s[i ..]` or `i` out
  ## of range), plus chain facts between two splits of one haystack
  ## (`indexSplitRoots`). The same value in every model, a different query
  ## text: N36's five-iteration exit solves, out of 20M before, find a
  ## model. A tainted target hit SAT only after half its budget (step 1
  ## out, step 3 SAT) now records its depths as a budget-out does, so a
  ## later tainted hit as deep is declined. Provisional 183; batch 1.
  ##
  ## (Prior: 182.)
  ## RFC-0005 S8ai (2026-10-01) — S8ae's remainder. `seqRangeFacts`' links
  ## are semantic: terms are matched by the query's equality classes (a
  ## sequence equality joins its sides, a term joins what the simplifier
  ## folds it to), each link guarded by the equality it rests on. New valid
  ## facts: `str.replace_all` (unchanged without an occurrence, lengths),
  ## `str.in_re` (the regex's word lengths), `str.from_int` (its digit
  ## count, `str.to_int` of it), two `str.indexof` from ordered starts and a
  ## suffix's (the converse direction), word equations (`h = a ++ b` with a
  ## part holding the needle), and `seq.last_indexof`'s contains / prefix /
  ## suffix / piece links. A query holding a `seq.last_indexof` now takes
  ## step 1c's uncapped half before the uncapped step 3, so one refuted
  ## through those links is decided without the long-string search; its
  ## capped half is skipped, so one SAT only past the cap still reaches
  ## step 3. 181 -> 182.
  ##
  ## (Prior: 181.)
  ## RFC-0005 S8ao (2026-10-01) — S8aj's remainder. `add` on a dotted SEQ
  ## field (`o.s.add v`, a nested `a.b.s.add v`, a ref/ptr object's
  ## `p.s.add v`) is modelled through the field path instead of declining
  ## (N49 `feUnsupportedOp`): reuses the SAME field-write primitive the
  ## plain assignment `<fieldPath> = v` already uses for the lvalue shape
  ## (S8p's value-field rebuild, or the R6 ref-object field-deref-write),
  ## applied after reading the field and appending (`mkSeqAdd`) —
  ## `dottedSeqAddShape`/`dottedFieldAdd`, `dsl_parser.nim`. `del`/
  ## `insert`/`incl`/`excl`/`[]=` on a dotted field are unchanged (still
  ## decline; S8aj's remainder named `add` only). `zeroValueForType`
  ## (`dsl_parser.nim`) keeps declining for `itUninterp`: every value that
  ## reaches it is a sort the walker never gave a real Z3 representation
  ## to in the first place (`__ownership:*`, `__closure`, or
  ## `__unsupported:<X>` for an `X` whose real shape is unknown here), so
  ## there is no sound zero to fabricate — a classified decline stays the
  ## only sound answer; that half of this slice is comment-and-pin only
  ## (the `add`-through-field-path half above is what earns the bump).
  ## 179 -> 181.
  ##
  ## (Prior: 179.)
  ## RFC-0005 S8aj (2026-10-01) — S8ad's remainder. An uninitialised local
  ## array, object or seq (`var a: array[3, int]`, `var h: H` holding an
  ## array or a seq field, `var s: seq[int]`) takes Nim's `default(T)`
  ## (`zeroValueForType` -> `mkZeroValue`, lowered by `defaultZero`), where
  ## the parser declined the zero-init and left the name unbound: the first
  ## element write bound it to a scalar and the next read faulted the
  ## walker ("iekIndex on non-array kind=svBV64"). `iteSV` merges a
  ## width-stamped Int with a bitvector through `reconcileInt`, where an
  ## array element fold after a loop faulted ("iteSV: kind mismatch svBV64
  ## vs svInt"). `divRangeFacts` states the Int `div`/`mod` pair one window
  ## past `|a| < |b|` (`|b| <= a < 2|b|`), where an overflowing unchecked
  ## sum's `wrapIntToWidth` lands, so `start + (y + 1) == start` decides
  ## instead of exhausting `seqQueryRLimit`. `zeroValueForType` grew the
  ## same array/object/seq/variant zero S8z had already given the
  ## uninitialised-`var` call site directly (`mkZeroValue`); that call site
  ## now just calls `zeroValueForType`, which covers it (plus `itSeq`,
  ## which S8z's call-site special-case had not). 178 -> 179.
  ##
  ## (Prior: 178.)
  ## RFC-0005 S8ac (2026-09-30) — S8aa's remainder. A callee that writes
  ## through a `var` parameter whose actual is not a plain local (a ref,
  ## a field, an element, `p[]`) writes back to that location
  ## (`userCallStmt`), also on a raise and past the call cache, and a
  ## `var` ref parameter is the variable, not a dereference; an inner
  ## `finally` runs when an OUTER `except` catches (`routeRaise`). A shift
  ## count is masked to the operand width as Nim's C output does. An
  ## unchecked signed `div` on a stamped Int selects the one wrapping
  ## quotient instead of reducing the nonlinear quotient `mod 2^w`. The
  ## short-circuit join merges operands that allocate and table, set,
  ## distinct, variant and opaque-ref state. 177 -> 178.
  ##
  ## (Prior: 177.)
  ## RFC-0005 S8z (2026-09-30) — S8u's remainder. An array index read or
  ## write honours the array's low bound (`isIndex.ixLo` /
  ## `isIndexAssign.iaLo`): `a[1]` of an `array[1..3, int]` read its second
  ## element, a false `sxUnsat`. An array element write at a symbolic index
  ## is modelled, with its `IndexDefect` checked before the value is
  ## evaluated (was `feUnsupportedStmtKind`). An array type alias, and an
  ## array indexed by an enum, a `char` or a range, classifies as the array
  ## (was uninterpreted). An inline `range` discriminator, and a `lo..hi`
  ## arm label, compile and are modelled. An enum's zero value is ordinal
  ## 0 even when no member has it, and a call result may hold it (an
  ## untouched enum result read `sxUnsat`). A callee returning a closure
  ## hands the caller the closure its body built (was
  ## `weInternalWalkerFault`); any other closure value is a scoped
  ## `ceUnsupportedHof`. A `Table[string, V]` value and a `HashSet[T]`
  ## element of any fixed-width int type are modelled (were declines).
  ## `for i, x in pairs(c)` binds `i` to the index (it was bound to the
  ## element: a false `sxSat` for a label reading `i`). An uninitialised
  ## array, object or variant local is Nim's zero value (was a decline that
  ## left the name unbound, then `weInternalWalkerFault`).
  ## 176 -> 177.
  ##
  ## (Prior: 176.)
  ## RFC-0005 S8y (2026-09-30) — the floor under n36_raise_degrade and
  ## s1c_verdict. (1) `checkCapped` drops a string's byte-domain constraint
  ## when the query defines the string over byte strings
  ## (`dropImpliedByteDomains`; same models, a different query text). (2) A
  ## tainted target hit at least as deep in every loop as an earlier
  ## tainted hit whose solve ran out of budget is declined unsolved
  ## (`beSolverUndef`), where it used to be solved: a candidate the walk
  ## found before can now be missing, and an unknown can now be recorded
  ## where the solve would have found a model. 175 -> 176.
  ##
  ## (Prior: 175.)
  ## RFC-0005 S8ad (2026-09-30) — S8ac's remainder. A borrowed arithmetic
  ## result of a distinct type no parameter carries (`var m = Meters(0);
  ## m = m + Meters(1)`) allocates the distinct sort itself
  ## (`ensureDistinctSort`; the borrow node carries the distinct TYPE,
  ## `IRExpr.borrowDistinctTy`), where it faulted the walker. Every query is
  ## decided with the linear bounds of its Int quotients beside it
  ## (`divRangeFacts`), so `start < 0 and y > 1 and start div y == start`
  ## over a scan offset is refuted instead of running out of
  ## `seqQueryRLimit`. 174 -> 175.
  ##
  ## (Prior: 174.)
  ## RFC-0005 S8ae (2026-09-30) — S8v's remainder. `seqRangeFacts` (step
  ## 1c) also links the theory's functions over one haystack and needle:
  ## `str.indexof >= 0` implies `str.contains` (and from 0 the converse),
  ## a prefix is first found at 0, a prefix or suffix is contained, and a
  ## slice or byte of `s` equal to the needle is contained and bounds its
  ## first index; and it ranges
  ## `str.at`, `str.substr`, `str.to_code` (0..255 on a byte leaf),
  ## `str.to_int` and the length of equal sequences. Each is valid in the
  ## theory. Queries refuted only through such a relation, which step 1c
  ## declined on the cap since S8r (`s.find(':') > 200 and ':' notin s`),
  ## are UNSAT again, with no sequence-theory search. 173 -> 174.
  ##
  ## (Prior: 173.)
  ## RFC-0005 S8v (2026-09-30) — S8r's termination remainder.
  ## `checkCapped`'s step 1c checks the query with no sequence theory with
  ## the range the theory gives each `str.len` / `str.indexof` /
  ## `seq.last_indexof` term (`seqRangeFacts`), each valid in the theory:
  ## first alone, where an UNSAT is the query's own, then beside the caps.
  ## The capped check now declines a cap-only refutation of that shape
  ## without step 2's string search (58 s and 1.2 GB on Z3 4.13.4 for S8r's
  ## range-checked search), where step 2's core could decide such a query
  ## UNSAT on its own. That verdict can move on every Z3 build, so the key
  ## moves. 172 -> 173.
  ##
  ## (Prior: 172.)
  ## RFC-0005 S8aa (2026-09-30) — S8w's remainder. With overflow checks off
  ## Nim emits no zero-divisor check, so `x div 0`/`x mod 0` reach the C
  ## division, which traps (SIGFPE): a zero divisor is now a survivor-only
  ## trap (`arithTrapConds`) whenever `acOverflow` is off, never a
  ## `DivByZeroDefect` raise nor a continuation on Z3's `x div 0` value.
  ## (`low(T) div/mod -1` already trapped at 32/64 bits since S8i.) The
  ## short-circuit join (`mergeJoinPaths`) now merges string, seq, heap
  ## cell and ref state (`joinSV`, ite over the store/array terms) and
  ## operands that leave more than one surviving path. B6's option-region
  ## member test requires a non-negative start (Z3's `str.substr` at a
  ## negative offset is "", a member), so the first scan's `IndexDefect`
  ## is walked. A same-width signedness reinterpret of an Int-sorted value
  ## (`data.len.uint`, `s.find(c).uint`) is modelled (mod 2^w into the
  ## target window) instead of declining.
  ## RFC-0005 S8w (2026-09-30) — S8t's remainder. An alternating `and`/`or`
  ## chain's synthesized guard `if`s carry `ifJoin` (`IRStmt.ifJoin`), and
  ## the walker joins the guarded and skipped paths back into one
  ## (`mergeJoinPaths`, `runtime.nim`) when they differ only in scalars,
  ## so a chain of m alternating pairs is linear in paths rather than 2^m
  ## (6 pairs: 133 Z3 calls, now at most 16). A `while` guard whose first
  ## operand hoists (R14 Case 2), or an `or` guard with a preamble (Case
  ## 3), in a body that uses `continue`, is rotated with the body in a
  ## labelled block its `continue`s break out of (`mkRotatedContinueWhile`,
  ## `dsl_parser.nim`), so the guard is re-evaluated -- it declined. An
  ## `isIntOffset` param that `promoteSound` turns down (ban scan,
  ## unsigned, `isExact` with unchecked arithmetic) is width-stamped over
  ## its type's window; unchecked signed and all unsigned arithmetic on a
  ## stamped Int wraps (`wrapIntToWidth`), and a bit operation or shift on
  ## it bridges at its own width and signedness (`stampedIntToBV`). Path
  ## counts, query shapes, IR canonical forms (`St<Ij:`) and verdicts (a
  ## wrapped offset's `sxUnsat` becomes `sxSat`) change: 169 -> 171
  ## (170 was reserved for S8v, which landed as 173).
  ##
  ## (Prior: 169.)
  ## RFC-0005 S8u (2026-09-29) — S8s's precision remainder. A variant
  ## constructor naming a tag only an `else` arm covers builds the variant
  ## (was `feUnsupportedExprKind`). An uninitialised local `Table[string,
  ## int]` / `HashSet[int]` is the empty container (`iekZeroValue`; the
  ## first write hit `lower`'s receiver assertion, `weInternalWalkerFault`).
  ## `new(x)` allocates, as `x = new T` does (a callee's `new(result)` was
  ## `weInternalWalkerFault`). A callee's `ref` / `ptr` / table / set result
  ## binds (`retBindEq`; was `feUnsupportedOpHavoc`), and the call cache no
  ## longer admits a callee that allocated or wrote the heap. A
  ## multi-variant `bool` axis allocates, constructs and reassigns (was
  ## `weInternalWalkerFault`). The zero value of a `distinct` (its base's),
  ## a `ref` (`nil`) and a backed table / set (empty) is modelled (was
  ## `feUnsupportedOpHavoc`). An array element at a constant index is
  ## written in place, `=` and `op=` (was `feUnsupportedStmtKind`). 168 ->
  ## 169.
  ##
  ## (Prior: 168.)
  ## RFC-0005 S8t (2026-09-29) — S8q's termination remainder. A boolean
  ## `and`/`or` chain is lowered with ONE guard temporary whose guards nest
  ## (`lowerShortCircuitParts`, `dsl_parser.nim`): D1c's chained
  ## temporaries forked 2^(n-1) paths over n operands with raising reads in
  ## `if`, `while`, `symexAssert` and `let` (12 operands: 2049 Z3 calls,
  ## now 13). A `while` guard's `and` chain splits at its longest plain
  ## prefix, and a guard whose first operand hoists is rotated with the
  ## whole chain nested (it ran later operands' reads unguarded). A Q1/B0
  ## skip-while or B6 pair-loop offset (`IRParam.isScanOffset`, renamed
  ## from `isScanPairOffset`) and a B4 accumulating-scan offset
  ## (`isIntOffset`, was an unstamped Int with no overflow obligation) are
  ## width-stamped Ints over their type's range, under `isExact` as well
  ## as `isOptimised`. Path counts, query shapes and verdicts (a B4
  ## offset's `OverflowDefect`) change: 167 -> 168.
  ##
  ## (Prior: 167.)
  ## RFC-0005 S8s (2026-09-29) — S8p's precision remainder. A seq literal's
  ## elements lower at the element type (`@[x, 1'u8]` was
  ## `weInternalWalkerFault`: a 64-bit element stored into a `seq[uint8]`).
  ## A multi-variant axis's discriminator ranges over the ordinals its
  ## `else` arm covers (`allocateSym` admitted the else arm's -1 sentinel
  ## and none of them: a false `sxUnsat`), so a multi-variant whose
  ## ordinal 0 is in an `else` arm has a zero value (was
  ## `feUnsupportedOpHavoc`), and an input one renders as a witness (was a
  ## compile error). A variant's `else`-arm fields bind across a call
  ## (`retBindEq` guarded them by `disc == -1`: a false `sxSat`). A callee or
  ## closure returning an `array` binds element-wise (was
  ## `feUnsupportedOpHavoc` / `feUnsupportedOp`). A write to a value variant
  ## field (`iekVariantFieldSet`, after the field's `FieldDefect` check) and
  ## a positional tuple-element write (`q[0] += b`) are modelled (was
  ## `feUnsupportedStmtKind`). 165 -> 167 (166 is reserved for S8r).
  ##
  ## (Prior: 165.)
  ## RFC-0005 S8q (2026-09-29) — S8o's termination remainder. An entry
  ## `int` param traced to a B3 scan-pair's loop index
  ## (`IRParam.isScanPairOffset`, S8t: `isScanOffset`) is a Z3 Int stamped with its width and
  ## bounded by its type's range (was a bit-vector whose signed `bv2int`
  ## bridge into the string query Z3 did not bound: B7R-3 ran past 300 s
  ## under a 10M `rlimit`). `symexAssume(a and b ...)` parses as one assume
  ## per conjunct, in order (D1c's guard temporaries forked 2^(n-1) paths
  ## for n conjuncts). Query shapes and path counts change: 164 -> 165.
  ##
  ## (Prior: 164.)
  ## RFC-0005 S8p (2026-09-29) — S8n's precision remainder. A callee
  ## assigning a `distinct` or multi-variant result binds it (was
  ## `weInternalWalkerFault`, "retBindEq: kind mismatch"): `retBindEq`
  ## compares a distinct by its base value and a multi-variant per axis, and
  ## a multi-variant constructor is modelled (`iekMultiVariantLit`). A
  ## multi-variant whose every axis has an explicit ordinal-0 arm has a zero
  ## value (was `feUnsupportedOpHavoc`). The SUT's own `result` read before
  ## any write is its return type's zero value (`SymexProgram.retTy`; was
  ## `feGlobalReadUnmodelled`), and the canonical program form carries that
  ## type. A field write or `+=`/`-=`/`*=`/`&=` on a value tuple or object
  ## field is modelled as a rebuilt-root assignment (was
  ## `feUnsupportedStmtKind`). `s.add(c)` with a `char` appends its byte
  ## (was `seUnsupportedStringOp`). A closure returning a tuple, `string`
  ## or `seq` gets a fresh structured result bound by its ground axioms
  ## (was `feUnsupportedOp`). 163 -> 164.
  ##
  ## (Prior: 163.)
  ## RFC-0005 S8o (2026-09-29) — S8k's termination remainder. The
  ## character form of a byte test matches Z3's operators by decl kind, not
  ## by printed name (S8k matched `int_to_bv`, Z3 5.x's spelling; on the
  ## Windows leg's Z3 4.13.4, `int2bv`, it never fired, and three B7 checks
  ## went `sxUnknown`), and now also covers a byte against a byte and a
  ## byte against an 8-bit input. A constant bit-vector reaches Z3 as an Int
  ## numeral (a constant string index was an unevaluated signed `bv2int`).
  ## The concolic `pcSatByConcreteInputs` check runs under
  ## `concreteBranchRLimit` (it was unbounded; exhausted is `false`).
  ## Query shapes and verdicts change: 162 -> 163.
  ##
  ## (Prior: 162.)
  ## RFC-0005 S8n (2026-09-29) — the precision remainder. The concolic
  ## scratch solves (`concreteBranchOutcome`, `concretelyInfeasible`)
  ## assert the run-wide pools every walker query asserts (`globalRoots`,
  ## split out of `pathRoots`), so an `if` on a closure call that returns
  ## normally is decided, not ambiguous. A callee (or closure) reading
  ## `result` before any write reads its return type's zero value (was
  ## `feGlobalReadUnmodelled`). `defaultZero` builds a single-case
  ## variant's zero value (discriminator ordinal 0, every field zero) where
  ## that is a legal value of the type, so an untouched variant result is
  ## that value (was `feUnsupportedOpHavoc`). A variant-returning closure's
  ## result is a fresh variant bound by the ground axioms (was
  ## `seUnsupportedCompoundSortLeaf` + `feUnsupportedOp`).
  ## `renderAsChoices` gains a `ref` / `ptr` arm; `renderAsChoicesVersion`
  ## does not move: no ref witness could render (or persist) before.
  ##
  ## (Prior: 161.)
  ## RFC-0005 S8k (2026-09-28) — termination and resources. Every query
  ## caps each uninterpreted string / seq term at `maxSeqLen` (default 128)
  ## (`checkCapped`): an UNSAT the cap took part in is `beSolverUndef`, not
  ## a verdict (a query whose witness needed a
  ## 1001-byte string never returned: Z3's length search stops polling
  ## `rlimit` and `timeout` alike past ~250 elements), and runs under
  ## `seqQueryRLimit` (default 20M; within the cap the sequence solver polls
  ## the counter but spends it slowly). The `while` k-unroll
  ## walks an arm only if it is not provably infeasible, and faces the
  ## guard once more after the last unrolled body, so a dead label after a
  ## concretely bounded loop is `sxUnsat` (was `sxUnknown`
  ## [beBudgetExhausted]) and nested loops stay linear in their trip
  ## counts. Replay never executes a candidate whose path took the nil
  ## dereference edge (a real SIGSEGV). 160 -> 161.
  ## RFC-0005 S8m (2026-09-28) — S8l's remainder. `break` and `continue`
  ## leave through every enclosing `finally` and `defer` innermost first
  ## (they skipped them: a label there was a false `sxUnsat`); a `break` in
  ## a `finally` on a raised exit is a recorded decline,
  ## `eeFinallyJumpOnRaise` (the backends disagree). A labelled `break`
  ## leaves its `block` (blocks were flattened: `break outer` left only the
  ## innermost loop, a false `sxSat`), `continue` in a `for` loop still
  ## advances it, `break`/`continue` in an unrolled array loop are modelled,
  ## and an `except` arm's `break` targets the loop around its `try`. A Z3
  ## store/select/ite/eq over mismatched sorts is a recorded walker fault,
  ## and any Z3 API error of a run voids its verdict (the C backend lost the
  ## raise: a silent `sxUnsat`). A `ref` local, an uninitialised one (nil),
  ## and a same-type `cast` keep heap identity (were
  ## `weInternalWalkerFault`/declines). A closure's bare `return` binds the
  ## zero value (its last branch condition had become a ground axiom of the
  ## run). `heRefVariantUnsupported` is retired. Verdicts change: a cache
  ## entry keyed under "159" must not be replayed.
  ## RFC-0005 S8l (2026-09-28) — S8j's exit remainder. A `finally` runs on a
  ## `return` exit (in a callee, at top level, from an `except` arm) and
  ## sees `result`; a raise in it replaces the return, nested ones unwind
  ## innermost first, and a `return` in it overrides (a `return` in a
  ## `finally` on a RAISED exit is a recorded decline,
  ## `eeFinallyReturnOnRaise`: the c and cpp backends disagree). `defer:`
  ## is the `finally` of the rest of its block (was a decline). A named
  ## `ref object` case type and a `ref VObj` alias are heap variants (were
  ## value-modelled: `p != nil` faulted, construction declined), a
  ## discriminator write through a ref forks `FieldDefect` on a branch
  ## change (was a plain store), and an inline `ref` to a multi-variant is
  ## modelled per axis (was `heRefVariantUnsupported`, or a Z3 sort error
  ## for a field). Verdicts change: a cache entry keyed under "158" must not
  ## be replayed.
  ## RFC-0005 S8j (2026-09-28) — S8i's unlowered exits. The SUT's own
  ## `return <expr>` is lowered and its raises drained (a `return 100 div x`
  ## raises `DivByZeroDefect`, a `return x` from a `Natural` proc
  ## `RangeDefect`; both were a false `sxUnsat`). An inline `ref <case
  ## object>` field keys the same `Ref_<id>` sort as every other `ref` to
  ## that variant (`vNominalId`; was a Z3 sort error). A narrowing integer
  ## conversion range-checks into a signed or `char` target (and at the
  ## same width from unsigned) and truncates into an unsigned one (was a
  ## recorded decline, or the unchecked reinterpret). A store of a value
  ## that already carries its range check (`q = x`, `p.f = x`, `s[i] = x`
  ## into a range) checks once. Verdicts change: a cache entry keyed under
  ## "157" must not be replayed.
  ## RFC-0005 S8i (2026-09-27) — S8g's different-mechanism remainder.
  ## `low(T) div -1` raises `OverflowDefect`; `low(T) mod -1` at 32/64 bits
  ## (and `div` there with overflow checks off) confines the continuation
  ## off the SIGFPE trap; signed `mod` takes the dividend's sign (`bvsrem`)
  ## and the Int-sort `div`/`mod` truncate, as Nim's do. A `uint64` converts
  ## to float as unsigned. An integer conversion to a `range`/enum type,
  ## explicit (`Natural(x)`, `R(x)`, `E(x)`) or implicit (`let q: R = x`, a
  ## `Natural` field), forks `RangeDefect` out of range. Reassigning the
  ## discriminator of a declined construction degrades
  ## (`feUnsupportedOpHavoc`) instead of faulting. The concolic `if` walker
  ## drains its conditions' raises, and a concolic replay routes only the
  ## raises it took. Verdicts change for all of these: a cache entry keyed
  ## under "156" must not be replayed.
  ## RFC-0005 S8h (2026-09-27) — `ref` witnesses that reproduce. A `sxSat`/
  ## `sxRaised` witness holding a `ref`/`ptr` is now built from the solver
  ## model's INPUT heap: a nil ref renders nil, positions at one model
  ## address render as one object (params, fields, elements), a recursive
  ## field proved live renders its cell (cycles included), and a ref inside a
  ## by-value field renders. A cell's fields are the values the SUT was
  ## called with, not the ones it had written by the end of the path. The
  ## `heapSnapshot` changes with it (input heap, breadth-first naming, an
  ## entry for every position of a param, no `<max-heap-depth>` cut), and a
  ## ref witness of modelled field kinds is now `wfFaithful` to S10's replay,
  ## so a miss on it refutes. A cache entry keyed under "155" carries the old
  ## witnesses and must not be replayed.
  ## RFC-0005 S8g (2026-09-27) — faithful scalar, string and defect models.
  ## Verdicts move in both directions, so a cache entry keyed under "154"
  ## must not be replayed:
  ## - `int(f)` and the fixed-width `intN(f)`/`uintN(f)` never raise (probed:
  ##   `int(NaN)`, `int(1e30)`, `int8(300.0)` all return without a defect).
  ##   In range the value is exact at the target width; out of range it is a
  ##   fresh value that taints the path (`feConvFloatToIntUndefined`,
  ##   `dcFreshSymbol`). A range target (`Natural(f)`) raises RangeDefect.
  ##   Reverses ADR-0011 R16-2. The CFI canonical form now carries width,
  ##   signedness and range.
  ## - Unary `-x` (and `abs`) on a signed int raises OverflowDefect at
  ##   `low(T)`; it was a wrapping negation.
  ## - `split(s, "")` is `@[s]`; it was a byte-wise split.
  ## - `new int` (any non-object pointee) reads the zero value; it was a free
  ##   cell.
  ## - `s[a .. b]` on a seq or string raises IndexDefect only for a
  ##   non-empty out-of-bounds slice and RangeDefect for a negative length;
  ##   the string form was a clamp. `substr` clamps. `del(i)` raises
  ##   RangeDefect for `i < 0`, IndexDefect for `i >= len`.
  ##   A `^k` bound of a string slice (either end) and the low `^k` bound of
  ##   a seq slice are `len - k`; they read as `k`.
  ## - A symbolic discriminator reassignment forks the `else:` arm too, with
  ##   the symbolic RHS as the new discriminator.
  ## - Scalar raises deposited by a deref-write RHS are drained; each raise
  ##   sink now forks on every survivor of an earlier stage, and `if`,
  ##   `assert` and `assume` walk every drain continuation.
  ## RFC-0005 S8f (2026-09-27) — a clean `sxSat` whose witness reproduces.
  ## `Table`'s and `HashSet`'s `len` was a free integer never tied to the
  ## present/member array: `t.len == 0 and t.hasKey("a")` was a false
  ## `sxSat`, and a `t.len == 2` witness rendered `{:}`. Every check now
  ## asserts each allocated table's/set's size is at least its number of
  ## distinct present key terms (`ContainerCardRegistry`, `runtime.nim`), a
  ## fact of every real table; the extractors render those keys plus fresh
  ## fill up to `len` (symbolic keys and tables in object fields included,
  ## where the literal scan rendered nothing), and a seq renders all `len`
  ## elements (was cut at 64). Verdicts move sxSat -> sxUnsat where only an
  ## unrealizable table/set reached the target. A discriminator assignment
  ## that changes the object's source branch now forks `FieldDefect` (Nim
  ## raises it; the walker modelled the pre-2.0 zero-initialising
  ## transition), and a same-branch one keeps the branch's fields: a
  ## reassignment reached from the wrong branch moves sxSat -> sxRaised /
  ## sxUnsat, and the reassignment IR carries the branch grouping
  ## (`vrBranches`/`vrsBranches`), so its cache keys change. A runtime-
  ## discriminator constructor's arm fields are each type's `default(T)`
  ## (were fresh: `p.rq == 777` was a false `sxSat`); an arm field with no
  ## modelled default declines the construction. `defaultZero` gains its
  ## float arm (0.0), so an untouched `float` result binds 0.0 where it was
  ## havocked. Witness side
  ## (no key change): a range discriminator's `else:` arm renders its tag and
  ## fields, and a `seq`/`array` of `ref T` renders each element's own cell
  ## (nil, element aliasing, observed fields) instead of a fresh default.
  ## RFC-0005 S8e (2026-09-26) — names keyed by symbol. Two distinct locals
  ## of one spelling (a shadowing `var k` in a block, an `if` arm, a loop
  ## body, a for-variable, a closure body, an inlined iterator body) shared
  ## one env slot, so a write through either was read through both (a
  ## silent false `sxSat`/`sxUnsat`); the parser now claims each routine's
  ## declarations per naming scope (`smt/scoped_names.nim`) and a later
  ## symbol of a taken spelling gets `name__scN`. The `case`-narrowing stack
  ## keys its scrutinee by symbol (`scopedRepr`). A generic callee is
  ## monomorphized with its node types kept and its formals read from the
  ## instance, so it is walked where it used to abort the compile. IR names
  ## and so cache keys change for any routine with a shadowed local.
  ## RFC-0005 S9 (2026-09-26) — both blanket vetoes deleted (§2.5).
  ## `capForcedUnknown` (any parse-time `sevError`) and
  ## `closureForcedUnknown` (any closure-sink `sevError`) no longer force
  ## `sxUnknown` on the whole run; each decline answers "was I reached?"
  ## through its S8 anchor instead. A parse-time decline no walked path
  ## reached (no walk record at its marker / callee key) is kept as a
  ## `sevHint` diagnostic and leaves the run coordinate; a reached one is
  ## the walk record's `sevError` twin. A decline with no anchor
  ## (`dskUnplaced`, §2.5 point 4) blocks `sxSat` and `sxUnsat` both. The
  ## walk-sink dedup keys on message AND anchor, so twin declines keep one
  ## walk record each. Capture by reference: a closure reads a captured
  ## `var` from the CURRENT env when applied in its defining frame (was the
  ## construction snapshot -- a false `sxSat`/`sxUnsat` with nothing
  ## recorded), and declines with `ceCaptureByRefUnmodelled` when applied in
  ## another frame or when its body writes such a capture. Verdicts move
  ## (clean `sxSat` off a declined path; `sxUnsat` behind an unreached
  ## decline; the capture fixes), hence the bump.
  ## RFC-0005 S8d (2026-09-26) — silent substitution by NAME-classified type
  ## heads (§2.2's class, the type-level sibling of S8c). `classifyType` and
  ## the parser's type-dependent arms recognised `seq`/`Table`/`HashSet`/
  ## `range`/`array`/`sink`/`lent`/`owned`/`Atomic`, the scalar
  ## spellings (`int8`, `bool`, `Natural`, `byte`, ...) and the
  ## `unicode.Rune` intercept by the type's NAME, so a user type spelled the
  ## same way (a user generic `Table[K, V]`, an alias `Natural = int` or
  ## `int8 = int`, a user `Rune`) was modelled as the stdlib type -- false
  ## `sxSat`/`sxUnsat` with nothing recorded. Every such site now checks the
  ## head's symbol (`isStdlibTypeSym`/`isBuiltinTypeHead`/`typeSpelling`/
  ## `isStdlibRuneSym`, `dsl_typebridge.nim`): a compiler builtin or a type
  ## declared under Nim's lib dir. A user type of the same name is
  ## classified by its structure (a user enum named `bool` is that enum) or
  ## reaches the existing recorded `feUnsupportedParamType` (a user generic
  ## instance or plain alias, as for every other name); `low`/`high` of one
  ## is the recorded A0 decline, and a conversion to one is not a builtin
  ## int/float conversion. The `WeakRef` ownership arm is removed: Nim's
  ## lib declares no `WeakRef`, so it only ever matched a user type.
  ## RFC-0005 S8c (2026-09-26) — silent substitution by name-resolved
  ## builtins (§2.2's class). The parser recognised operators and builtins by
  ## NAME, so a user overload (`+`/`<`/`==` on a distinct or object type, a
  ## non-generic `contains`/`len`/`items`/`add` that beats the stdlib
  ## generic, a string-receiver `find`, a proc merely named `symexAssume`)
  ## was modelled as the builtin -- false `sxSat`/`sxUnsat` with nothing
  ## recorded. Every name-dispatch site now checks the resolved symbol
  ## (`isUserCallee`/`isBuiltinNamed`, `dsl_parser.nim`; `isStdlibDecl`,
  ## `dsl_typebridge.nim`): a builtin model applies only when the callee is
  ## declared under Nim's lib dir, and a user routine is walked as an
  ## ordinary user call (call/infix/prefix/hidden-conv, statement calls and
  ## aug-assign, for-loop iterators), falling to the existing opaque/decline
  ## arms when its body cannot be walked. User `converter`s now walk (re-treed
  ## like `func`); `method` stays a recorded callee decline (dynamic
  ## dispatch); `{.borrow.}` keeps the base model. The DSL markers match by
  ## declaring module (`nelli/engine/markers.nim`), not by name. Three models
  ## were reachable ONLY through a user routine sharing a builtin's name and
  ## are removed: the `replaceAll` entry (no stdlib `replaceAll`) -- and the
  ## resolved `strutils.replace`, modelled FIRST-occurrence (a false verdict:
  ## `"foofoo".replace("foo","bar")` is `"barbar"`), now reaches the
  ## all-occurrence `iekStrReplaceAll` (version-gated -> `seZ3VersionMissing`;
  ## an empty literal `sub` returns `s` exactly), `iekStrReplace` deleted; the
  ## `bytes(s)` model (`iekStrBytes`, `maxBytesEncodingLen`, retired
  ## `seBytesSymbolicLength`/`seBytesLengthTooLarge`; no stdlib `bytes`); and
  ## the R8 `inc`/`dec(ptr)` guard (retired `hePtrArith`; `system.inc` takes
  ## an Ordinal, real pointer arithmetic is a `cast` -> `heUnsafeCast`).
  ## The settings key drops its `;mbel=` segment with the field.
  ## RFC-0005 S8b (2026-09-26) — three silent substitutions (§2.2's class:
  ## a site substituted behaviour and recorded nothing). (1) A call to a
  ## bodiless foreign callee (`{.importc.}`/`importcpp`/`dynlib`/...) was
  ## registered and walked as an EMPTY body, returning the zero default --
  ## a false `sxUnsat` with no error; it now takes the opaque-call arm
  ## (fresh result, `feOpaqueCallUnmodelled` path taint; statement-position
  ## value-argument calls stay inert no-ops per #163). (2) `parseInt` now
  ## follows `rawParseInt` for every `_`-free string: a `+` sign parses
  ## (the digits continuation dropped every `"+5"`, a false `sxUnsat`; S10's
  ## refuted lax raise on it is now simply absent), and a value outside
  ## `int` raises `ValueError` (it parsed to an unbounded Int); a `_`-string
  ## continues on a tainted fresh value instead of being dropped. (3)
  ## `exnTypeTable` follows Nim's real tree: `ArithmeticDefect` over
  ## `DivByZeroDefect`/`OverflowDefect` (`except ArithmeticDefect` caught
  ## neither -- a false `sxRaised`), the `FloatingPointDefect` family, and
  ## the remaining direct `Defect` children. A pre-S8b cached `:unsat` /
  ## `:raised` for any of these shapes is stale. 148->149.
  ##
  ## Previous bump (148):
  ## RFC-0005 S8 (2026-09-26) — decline scope + the i3 annotation channel.
  ## Every run-tainting `SymexErrorInfo` now carries a `DeclineScope`; the
  ## parser records each Class-A decline together with its marker
  ## (`declineAtSite`), the walker records the same anchor on reach
  ## (`isUnsupported`, and newly `isUnsafeCast`, whose halt now records a
  ## walk-sink `heUnsafeCast`), and `geConceptViolation` is decided before
  ## registration so its callee is never registered (the walk now reaches it
  ## through the missing-callee arm). Verdict change: a false
  ## `{.symexTransparent.}` claim is no longer a `sevError` parse error
  ## (`feTransparentResultUsed`/`feTransparentArgNotInert`, retired) but an
  ## `AnnotationViolation`, so it no longer trips the cap veto -- a run
  ## whose only parse record was one of those can leave `sxUnknown`. A
  ## pre-S8 cached `:unk` for such a program is stale.
  ##
  ## Previous bump (147):
  ## RFC-0005 S10 (2026-09-25) — the SAT relaxation: §2.3 rule 3. A run whose
  ## only SAT lies on an `scSpurious` path no longer stays `sxUnknown`
  ## unconditionally: `runSymex` hands its solved candidates out as
  ## `SatCandidate` (no witness branch; the model is private), and both entry
  ## macros replay them against the real `fn` (`emitRunSymexReplayed`,
  ## `symex.nim`) -- a `roConfirmed` replay reports `sxSat`/`sxRaised`, a
  ## refuted one stays `sxUnknown` with a `feReplayRefuted` hint. Walker
  ## side: `parseInt`'s raise predicate is split (`ParseIntRaise`) -- the
  ## inputs where Z3's `str.to_int` and Nim's `parseInt` agree fork a CLEAN
  ## raise as before, while a `+` prefix or `_` separator (which Nim accepts
  ## and `str.to_int` rejects) forks an `seParseIntLaxSyntax`-tainted raise:
  ## what was a clean, possibly FALSE `sxRaised` (`parseInt("+5")`) is now a
  ## replay-gated candidate. A pre-S10 cached `:raised` / `:unk` entry was
  ## produced without the replay settle (an `sxRaised` over `"+5"`, an
  ## `sfUnknown` a confirmed candidate now turns into `sfSat`) and must not
  ## be served. 146->147.
  ##
  ## RFC-0005 S7 (2026-09-25) — cross-path sinks and closure / HOF decline
  ## path taint, the precondition for S9 deleting the closure veto. Every
  ## value-substituting closure / HOF decline records through
  ## `closureDegrade`, which joins its path coordinate onto the consuming
  ## path (was: the closure sink only, which only the veto read) -- including
  ## the symbolic-length `mapArray` path, which recorded nothing and reported
  ## a clean false `sxSat`. `ceUnsupportedHof` / `ceClosureUnknownCallee` are
  ## `dcSubstituted`, `ceClosureBodyUncertain` `dcFreshSymbol`,
  ## `ceClosureBodyDiverged` a halt (`dcOmitted`). Closure descent: the
  ## result is a fresh constant per call occurrence (was the funcSym applied
  ## to the arguments, which the global ground axioms equated across a heap
  ## write -- a false `sxUnsat`); the body's escaped raises are routed from
  ## the calling path (were dropped at `popFrame`); an exit-coverage fact
  ## confines the caller continuation to the body's value-bearing exits (a
  ## body that always raised reached the label -- a false `sxSat`); exit
  ## taint joins the calling path; and the calling expression's pending
  ## lowering effects survive the descent (an argument's raise predicate was
  ## wiped). The parseInt digits-gate pool (asserted into every check) is
  ## deleted: `"-<non-digit>"` now raises `ValueError` on its own path
  ## instead of pruning every path's models. Verdicts flip: see
  ## `tests/tsymex_rfc0005_s7_closure.nim`. 145->146.
  ## RFC-0005 S6b (2026-09-25) — `feUnsupportedOp`, the heap/halt sites,
  ## `eeUnknownExnType` and the kinds still at the default classified
  ## (`types.nim`'s `classOf` rows marked S6b). `feUnsupportedOp` spanned
  ## three classes; §3.2 split it: the fresh-symbol sites (iteSV
  ## string/table/set/seq/uninterp merges, the Int-sorted reinterpret, bool
  ## ordering, the closure-env leaf conjunct, and the three composite
  ## call-result bindings that leave the per-call `retSym` free) became
  ## `feUnsupportedOpHavoc` (`dcFreshSymbol`), the `runSymex` boundary abort
  ## became `feUnsupportedOpAborted` (`dcNoAnswer`), and the rest -- forwarded
  ## operands, dropped writes / forks, by-name composite comparisons that
  ## drop a user overload's raise -- keep the kind as `dcSubstituted`.
  ## `heNewFieldZeroUnsupported` is `dcFreshSymbol` (an untouched heap cell
  ## at a fresh address). So a run whose only degrades are those two kinds
  ## and which proves the target unreachable now reports `sxUnsat`. Every
  ## halt kind (`heDepthExhausted`, `heUnsafeCast`, `weBreakOutsideLoop`,
  ## `seVariantFieldOnDeclinedCtor`, `eeRaiseOutsideHandler`,
  ## `eeHandlerReraiseUnmodelled`) is `dcOmitted`. The walk-level `iteSV`
  ## folds (`isIndex`'s array arm, `isVariantField`, the heap variant-field
  ## deref) now drain the merge's pending taint onto the binding path.
  ## `eeUnknownExnType` is `dcSubstituted` and TAINTS: recorded once through
  ## `degrade` (`dsUnknownExn`, still `sevWarning`, counted by `taintsRun`),
  ## its token joined where a named handler is skipped on the unknown type
  ## and at the boundary -- a false `sxUnsat` (caught by the skipped named
  ## handler) and a false `sxSat` (a bare `except:` past it) before. 144->145.
  ## RFC-0005 S6a (2026-09-25) — the BUDGET family classified
  ## (`types.nim`'s `classOf` rows marked S6a). `beBudgetExhausted` was one
  ## kind at six walk sites spanning three substitution classes; §3.2 split
  ## it by tail-appending one sibling per minority class: the `maxLoopUnwind`
  ## k-unroll survivor keeps `beBudgetExhausted` (`dcFabricated`, as does
  ## `beBudgetExhaustedAssumedBound`), the `maxFrontierSize` prune is
  ## `beBudgetExhaustedPrune` (`dcOmitted`, a halt), and the `maxCallDepth`
  ## bail plus the two `isVariantConstructSym` budgets are
  ## `beBudgetExhaustedUnmodelled` (`dcSubstituted`: havoc/unbound result,
  ## callee or operand effects dropped). `ceInlineBudgetExceeded` is
  ## `dcSubstituted`. Every class carries `scIncomplete` on the run and every
  ## forked site keeps `scSpurious` on the path, so no verdict changes; the
  ## bump is for the renamed kinds a cached/compared `errors` seq now carries
  ## at the split sites. 143->144.
  ## RFC-0005 S5 (2026-09-25) — the `degradeStrArm` funnel and the R1
  ## placeholder funnel audited site by site (`types.nim`'s `classOf` rows
  ## marked S5). `seBytesLengthTooLarge`, `seBytesSymbolicLength`,
  ## `seZ3VersionMissing` and `seZ3StringIncomplete` become `dcFreshSymbol`
  ## (`degradeStrArm` already substitutes a fresh per-read symbol of the
  ## result sort), so a run whose only degrades are those declines and which
  ## proves the target unreachable now reports `sxUnsat`. To make that
  ## sound, the `bytes`/`replaceAll`/regex-`replace`/`split` declines now
  ## lower their operands BEFORE raising (`runtime_strings.nim`): raising
  ## first dropped every raise fork an operand deposits, a false `sxUnsat`
  ## for a caught `DivByZeroDefect` under the new class. The parse-time
  ## rune-decode sites (`runeLen(s)` forced to 0, `for r in s.runes`
  ## dropped) split off `seZ3StringIncomplete` as the tail-appended
  ## `seRuneDecodeSymbolic` (`dcSubstituted`). `seUnsupportedStringOp`,
  ## `seUnsupportedRegex` and the R1 funnel's `seNestedSeqUnsupported`
  ## audit as substituting and stay ⊤. A pre-S5 cached `sfUnknown` sentinel
  ## for such a SUT is a stale verdict and must not be served. 142->143.
  ## RFC-0005 S4 (2026-09-25) — the FIRST verdict-changing classification
  ## slice: the `allocDegrade` funnel audited site by site against §3.1's
  ## substitution rule (`types.nim`'s `classOf` rows marked S4).
  ## `liftHeapValue`'s unsupported-pointee read (a `string`/`seq`/... field
  ## or pointee through a `ref`/`ptr`) is split off `heUnresolvedRef` as
  ## `heUnsupportedPointeeRead` and classified `dcFreshSymbol`, so a run
  ## whose ONLY degrade is that read, and which proves the target
  ## unreachable, now reports `sxUnsat` instead of `sxUnknown` (the S0
  ## exhibit's flip). The site also stops naming every occurrence
  ## identically (`degradeAlloc` + `freshDegradeName`): two reads of two
  ## different cells were one Z3 constant, an equality reality does not
  ## impose -- harmless under ⊤, a false `sxUnsat` under `dcFreshSymbol`.
  ## `seUnsupportedCompoundSortLeaf` is relabelled `dcSubstituted` (same
  ## coordinates). A pre-S4 cached `sfUnknown` sentinel for such a SUT is a
  ## stale verdict and must not be served. 141->142.
  ## RFC-0005 S1c (2026-09-25) — the verdict rule (§2.3). `isTargetLabel`
  ## and `routeRaise` now SOLVE a tainted path instead of skipping it (a SAT
  ## on an `scSpurious` path becomes a CANDIDATE in `w.candidates`, never a
  ## winner, never halting the walk); `routeRaise` routes a tainted raise
  ## through its handlers instead of killing the path (§2.6); the verdict is
  ## the ordered procedure `decideVerdict` (a candidate blocks `sxUnsat`;
  ## `sxUnsat` needs only `scIncomplete notin runTaint`); the kindless ⊤ run
  ## mark is deleted. Under the all-⊤ `classOf` default no status moves, but
  ## the walk explores more (handler bodies of tainted raises), records more
  ## (`beSolverUndef` on a tainted path's solver unknown, the handler body's
  ## own degrades) and the N40-4 heap-write pending-taint leak no longer
  ## stamps `weInternalWalkerFault` — so a pre-S1c cached `sfUnknown`/`sfUnsat`
  ## sentinel was produced by different walker semantics and must not be
  ## served. 140->141.
  ## `/code-review` round 9 (2026-09-18) — two more members of the
  ## WIDTH-TRUNCATION FAMILY, both false SATs. The family's root shape: a value
  ## carrying a NARROWER width than its expression's declared type, so an
  ## oversized literal truncates mod 2^n and wraps into range. Four instances
  ## now, and `tests/tsymex_163rev_int_literal_width.nim` is the flagship pin
  ## for all of them — a fifth belongs there too.
  ##
  ## * **`c74c04b`** — v139's widening fix (`678c6ce`) engaged only when BOTH
  ##   sides passed `isIntFamilyName`, a closed set of plain int spellings.
  ##   `valueTypeName` reads `getTypeInst`, which for a NAMED range alias or an
  ##   enum reports that alias/enum name, so the gate fell through to the old
  ##   blind identity pass-through. v139's own doc claimed the class was
  ##   closed; it was not. Now reads width/signedness off the `outerTy`/
  ##   `innerTy` `IRType`s `classifyType` already computes (`rangeBaseType`,
  ##   `enumOrdBitsNeeded`) rather than a second name-based rule.
  ##   NOTE the position matters and the originally-proposed repro was WRONG:
  ##   a signed proven-range TOP-LEVEL PARAM is already sound, because #161's
  ##   `promoteSound` lifts it to Z3's unbounded Int theory at allocation. The
  ##   live bug was at OBJECT-FIELD and LOCAL positions (`r.f: range[0'i32..
  ##   100'i32]` vs an oversized literal returned `sxSat`, witness `f = 0`).
  ##   `isPromoteSoundEligibleParam` keeps the promoted-param shape on the
  ##   untouched path — found empirically: routing it through `mkConvIntWidth`
  ##   regressed a correct `sxUnsat` to `sxUnknown`, since `lowerConvIntWidth`
  ##   hard-asserts a raw-BV operand.
  ## * **`710e9dc`** — `ord()`'s magic intercept re-derived its result width
  ##   from the ARGUMENT (an enum at its narrow `enumOrdBitsNeeded` width)
  ##   instead of from the `Call` node's own correct native-`int`
  ##   classification, discarding the right answer one level up. Subtle
  ##   because the enclosing `HiddenStdConv` and the `Call` node's types
  ##   already AGREE at native width, so the widening arm above saw no
  ##   mismatch and recursed straight past it. `ord(c) > 3_000_000_000` on a
  ##   3-member enum returned `sxSat` with witness `cGreen`
  ##   (real `ord(cGreen) == 1`). Confirmed and fixed across six positions:
  ##   param, local, object field, `char`, non-comparison binding, arithmetic.
  ##   `isPromoteSoundEligibleParam` was factored into ONE shared proc for this
  ##   site and `c74c04b`'s, rather than duplicating the carve-out.
  ## `/code-review` round 8 (2026-09-18) — the "fix everything" sweep, after
  ## Corey pushed back on round 7 having closed the review's own findings and
  ## then reclassified the remainder as filing material and a withheld flag.
  ## Seven verdict-affecting fixes, bumped together for the usual reason: a
  ## cache entry written under any one of them can replay a wrong verdict
  ## under the others.
  ##
  ## * **R22 sites 1-3** (`runtime_heap.nim` plain-field and variant-arm
  ##   writes; `runtime.nim`'s `isIndexAssign`) — R22 had modelled Nim's
  ##   assignment-time `RangeDefect` at ONE site, a plain local. The ref-object
  ##   field write, the variant-arm field write and the seq-element write all
  ##   still let an out-of-range store vanish. Each now forks via
  ##   `forkAssignRangeCheck`, discharging statically against `#161`'s `ziIvl`
  ##   interval first. `sxUnsat` -> `sxRaised`. Site 4 (a `var`/`out` param
  ##   reassignment) needed NO code change: R27's parse-time `aty` resolution
  ##   is indifferent to whether the target symbol came from an `isLet`, a
  ##   `var` local or a formal, so it was already covered.
  ## * **`storeSeqElem` (prerequisite, found while building R22 site 3's
  ##   precision test)** — its `itInt` arm read `val.bv8/16/32/64` with no
  ##   `svInt` handling. Under the DEFAULT `isOptimised` semantics a ranged
  ##   param promotes to `svInt` for #161's machinery, so writing that value
  ##   into ANY int-family seq element crashed the walker with
  ##   `weInternalWalkerFault` — ranged or not. Pre-existing.
  ##   `sxUnknown` -> a real verdict.
  ## * **The hidden widening conversion** (`dsl_parser.nim`) — a FALSE-SAT
  ##   soundness bug, and the one this round nearly under-reported. For
  ##   `proc f(a: int32) = (if a > 3_000_000_000: symexTarget("hit"))`, which
  ##   is unsatisfiable for every `int32`, the engine answered `sxSat` with
  ##   witness `a = -1294967295`: the literal was truncated into the narrow
  ##   width and wrapped negative. Real Nim inserts a widening
  ##   `nnkHiddenStdConv`; the engine was not honouring the width change.
  ##   Genuine width changes now route through `mkConvIntWidth`; same-width
  ##   hidden conversions are untouched. `sxSat` -> `sxUnsat`.
  ##
  ##   CORRECTED (issue #163 review round 9, `dsl_parser.nim` only, no bump
  ##   here — see the round's own bump for the fix): "genuine width changes
  ##   now route through `mkConvIntWidth`" overstated what this entry closed.
  ##   The discrimination gate that decided whether to engage `mkConvIntWidth`
  ##   read `valueTypeName` (`getTypeInst`), which reports a NAMED
  ##   `range[lo..hi]` alias's or an `enum`'s own type name, never a plain int
  ##   spelling — so it only ever recognized the closed fixed-width spelling
  ##   set (`int`/`int8..64`/`uint`/`uint8..64`/`byte`/`char`), silently
  ##   falling back to the untouched identity pass-through for a range-alias
  ##   or enum-typed operand instead. Confirmed empirically that this
  ##   remained exploitable for a range-alias/enum value used as an OBJECT
  ##   FIELD or a LOCAL VARIABLE (never for a signed ranged TOP-LEVEL PARAM,
  ##   which issue #161's `promoteSound` already protects by an unrelated
  ##   route) — closed separately by reading the width/signedness directly
  ##   off the `IRType`s `classifyType` already resolves for both sides,
  ##   instead of re-deriving them from a second, name-based lookup.
  ##
  ##   FOLLOW-UP (issue #163, `dsl_parser.nim` only — bump owed to the
  ##   control loop, not landed in this const): the round-9 review also
  ##   recorded, but explicitly left unfixed as out of that fix's scope, a
  ##   THIRD site with the identical false-SAT shape: the `ord()` magic
  ##   intercept (`calleeSym.strVal == "ord"`), not the `nnkHiddenStdConv`
  ##   arm above. `ord`'s declared return type is always native (64-bit
  ##   signed) `int`; the intercept identity-passed its argument at the
  ##   ARGUMENT's own classified width instead — an enum's lifted
  ##   `enumOrdBitsNeeded` width, or `char`'s 8 bits — discarding the correct
  ##   native-`int` answer the `ord(...)` CALL node's own `classifyType`
  ##   already carried. Confirmed empirically: `proc f(c: Color) = (if
  ##   ord(c) > 3_000_000_000: symexTarget("hit"))` for a 3-member `Color`
  ##   enum returned `sxSat` with witness `cGreen` — real Nim's `ord(cGreen)`
  ##   is 1, never close to three billion — reproduced for an enum PARAM,
  ##   LOCAL, and OBJECT FIELD, and for `ord()` bound to a `let` outside any
  ##   comparison. Closed by reading `outerTy` off `classifyType` for the
  ##   `ord(...)` CALL node itself (native `int`) versus `innerTy` off its
  ##   argument, routing a genuine width change through the identical
  ##   `mkConvIntWidth` machinery — including the SAME `promoteSound`
  ##   carve-out, now factored into one shared `isPromoteSoundEligibleParam`
  ##   proc so both call sites answer identically instead of carrying two
  ##   copies of the same rule that could drift.
  ## * **`nnkHiddenCallConv` and `nnkHiddenSubConv`** (`dsl_parser.nim`) —
  ##   `echo(intExpr)` and a char-range comparison (`c > 'm'` for
  ##   `range['a'..'z']`) failed to PARSE AT ALL, so any SUT containing either
  ##   was unanalysable. The `echo` fix reuses the existing `$`-conversion
  ##   lowering rather than blind-unwrapping, since the result sits in a
  ##   string-typed slot. This also revalidates finding R1's original repro,
  ##   which had to be retracted for not parsing.
  ## * **R24/R25** (`runtime.nim`, `runConcolicFlipImpl` /
  ##   `materializeConcolicModel`) — the G2 flip read a solved value off
  ##   `drawVars[i].zi`, but a param R16 binds as BV has `env[p.name]` as a
  ##   fresh BV never bridged to `.zi` (the `int2bv`/`bv2int` non-termination
  ##   hazard). A flip over such a param solved a disconnected variable: a
  ##   `uint8` flip materialised `int(0)` instead of `int(201)`. New
  ##   `drawOverrides` records which variable each binding actually used.
  ## * **R26** (same file) — concolic Z3Int params carried no
  ##   `ziWidth`/`ziSigned` stamp, so `overflowCondInt`'s obligation never
  ##   fired on a concolic path at any width. Now stamped. (The obligation is
  ##   still not OBSERVABLE through `ConcolicCollectResult`, which has no
  ##   raised-verdict channel — recorded as follow-up, not implied closed.)
  ## * **The enum-field witness reader** (`symex.nim`, `types.nim`,
  ##   `dsl_typebridge.nim`) — `symexFind` could not COMPILE for a proc taking
  ##   an object with a plain enum field: the reader emitted `readUInt8` into
  ##   an enum-typed field. `IRType` gained `enumName`, round-tripped via
  ##   `withEnumName` and rendered here as `:e[...]`, excluded from `IRType.==`
  ##   per `nominalId`'s precedent since the walker never reads it. **A new
  ##   canonicalized `IRType` field alone mandates this bump.** Unblocks
  ##   finding R21's object-field position.
  ## * **`maxFrontierSize`'s default** (`types.nim`) — was `0` = unbounded, the
  ##   one incremental per-statement cap, which is what let R22's fork
  ##   multiplicity accumulate on a ranged loop counter. Measured rather than
  ##   guessed: largest frontier observed across ~20 heavy suites was 16, so
  ##   the default is 256. `0` remains the documented opt-out. A runaway can
  ##   now degrade to `sxUnknown` instead of grinding.
  ##
  ## NOT bumped for: the `maxCallDepth` classification (`0c85a13`) — that one
  ## genuinely is pure ATTRIBUTION, adding a classified message next to an
  ## already-present `w.sawUnknown = true`, so the `sxUnknown` had already
  ## happened and only the kind riding it changed.
  ##
  ## CORRECTED by round 9 (finding P6): the module-global decline (`7182801`)
  ## was ALSO listed here as attribution-only. That was self-contradictory and
  ## wrong. The old code was a bare `env[e.vname]`, which RAISES `KeyError` on
  ## a missing key; the fix changes control flow from raise to an in-band
  ## degrade precisely because a raw `raise` unwinding through nested
  ## `walkBlock` frames is silently swallowed by the C-backend goto-exception
  ## unwind (the documented N31/N36 class) — leaving `sawUnknown` UNSET and
  ## enabling a false `sxUnsat`. Closing a false-`sxUnsat` hazard is
  ## verdict-affecting by definition, so it belongs in the bumped set above,
  ## not in the exclusions. It is covered by this same 138 -> 139 bump, so no
  ## stale entry can be replayed; the error was in the stated reasoning, which
  ## would have shipped a verdict-changing fix unbumped had it landed alone.
  ## `/code-review` round 6 (2026-09-18) — **R28**, a narrowing that R27
  ## introduced and that round 6 caught.
  ##
  ## Three scan-idiom recognizers (`tryRecognizeScanIdiom`,
  ## `tryRecognizeScanPairIdiom`, `tryRecognizeAccumulatingScan`) replace a
  ## whole `while` loop with a synthesized closed form and call `mkAssign`
  ## DIRECTLY, bypassing the normal assignment dispatch that R27 wired `aty`
  ## into. Their closed-form counter write therefore carried `aty = nil` and
  ## never reached `forkAssignRangeCheck`. Under R22's flat name-keyed table
  ## these sites HAD been covered — the lookup was oblivious to which parser
  ## call site produced the statement — so R27 traded a High for this gap.
  ## `tryRecognizePairLoopIdiom` (B6) was unaffected: its fallback re-parses
  ## the original statements through the ordinary path.
  ##
  ## Fixing it turned out to need a prerequisite the finding did not predict.
  ## Instrumentation showed the recognizers could not match a ranged counter's
  ## loop AT ALL: Nim wraps a `range[lo..hi]` counter in `nnkHiddenStdConv` at
  ## every plain-`int` use (the guard comparison, and the `<i> = <i> + 1`
  ## advance), while the shape matchers' identity checks required a bare
  ## `nnkSym`. So the loop fell through to unrecognized before the `aty` gap
  ## could matter, and the `aty` fix alone would have been dead code. R28
  ## therefore also applies `unwrapHidden` in the three shape matchers' counter
  ## extraction and in `counterAdvancesByOne`'s `<i> = <i> + 1` branch (its
  ## `inc <i>` sibling already did this) — the same identity-preserving peel
  ## `sNode`/`idxExpr` already receive elsewhere in that file. This does not
  ## widen what is recognized; it lets an already-intended ranged `itInt`
  ## counter reach the existing type gate.
  ##
  ## Verdict change: a genuine `RangeDefect` at a recognized scan's final
  ## counter write (`i := s.len` when `s.len` exceeds the declared range) is
  ## now found instead of missed. New true-positive `sxRaised` verdicts for a
  ## previously-invisible shape.
  ## `/code-review` round 5 (2026-09-18) — **R27**, a High introduced by round
  ## 4's own R22 fix, found by two independent lenses and an adversarial
  ## verifier.
  ##
  ## R22 needed the declared type of an assignment's target, which
  ## `IRStmt.isAssign` did not carry, so it kept
  ## `WalkCtx.localRangeTypes: Table[string, IRType]` — keyed by the BARE
  ## SOURCE NAME, on walk-global state, while `Env` is per-`Path`. `isLet`
  ## inserted for a ranged local and DELETED for a same-named non-ranged one
  ## with no scope check, and `walk` shares one `w` across `isIf` arms, across
  ## `walkBlock` statements, and into inlined callee bodies (`pushFrame`/
  ## `popFrame` save only `w.frame`). Two reachable directions:
  ##
  ## * a sibling-branch shadow (`else: var v: int = 0`) deleted the entry, so a
  ##   later assignment to the OUTER ranged `v` skipped the check SILENTLY —
  ##   no fork, no degrade. `sxRaised` -> `sxUnsat`, a false negative.
  ## * a callee's ranged local survived `popFrame`, so a caller's unrelated
  ##   same-named formal was checked against a stale range and Z3 satisfied
  ##   `not inRangeCond`. A phantom `sxRaised` on a program that cannot raise.
  ##
  ## Short names across an inlining boundary (`i`, `n`, `x`, `result`) make
  ## this ordinary rather than exotic.
  ##
  ## Fixed by DELETING the table: `IRStmt.isAssign` gained `aty`, resolved at
  ## PARSE time via `classifyType`/`getTypeInst` on the target's true `nnkSym`
  ## — symbol identity, not printed spelling. This is the idiom the repo had
  ## already established in the N28 fix (`dsl_parser.nim:5964-6000`, "a
  ## nested-scope SHADOW local sharing a formal's printed name collides both
  ## ways") and applied to the int-offset collector but never here.
  ##
  ## Bumped because `aty` is a new SEMANTIC `IRStmt` field now rendered by
  ## `canonicalize`'s `isAssign` arm — two programs differing only in an
  ## assignment target's declared range would otherwise collide on one cache
  ## key — and because both directions above are verdict changes.
  ## `/code-review` round 4 on the combined #161-#163 surface (2026-09-18) —
  ## the deferred Medium/Low set, taken after Corey directed "fix mediums and
  ## lows now too and yes to R11". Five VERDICT-AFFECTING fixes, bumped
  ## together for the same reason 135 was: a cache entry written under any one
  ## of them can replay a wrong verdict under the others.
  ##
  ## * **R7** (`dsl_parser.nim`, statement-position transparent arm) — the
  ##   `{.symexTransparent.}` deletion was unguarded, while its opaque sibling
  ##   eight lines later gated on `isInertOpaqueCall`. A transparent proc
  ##   writing through a `var`/`ref` argument had the write deleted with it:
  ##   `mutateT(m)` then `if m != x` reported `sxUnsat` for a target reachable
  ##   on nearly every input. Now gated on the same predicate; a non-inert
  ##   callee falls through to opaque handling, which taints. Verdict change:
  ##   `sxUnsat` -> `sxUnknown` (fails SAFE).
  ## * **R18** (`dsl_typebridge.nim` + `dsl_parser.nim`, via the new shared
  ##   `enumFieldOrdinals`) — a tuple-valued enum field (`a = (1, "alpha")`)
  ##   failed both loops' `nnkIntLit..nnkUInt64Lit` guard, so BOTH the declared
  ##   domain and the embedded constant fell back to declaration position.
  ##   Domain `0..2` for an enum whose real ordinals are `5..7`. Verdict
  ##   change, plus wrong witnesses.
  ## * **W8** (`runtime.nim`, `allocateSym`'s two `isIntOffset` arms) — open
  ##   since the wiring audit. Instrumentation finally explained two earlier
  ##   failed attempts: `bvRangeConds` dispatches on `v.kind` and silently
  ##   returns `@[]` for `svInt`, which is exactly what these arms allocate,
  ##   so the "obvious" one-line fix would have compiled and done NOTHING.
  ##   Required extending `rangeCondsIfNeeded` with an `svInt` branch.
  ##   LANDED UNPINNED: both scan shapes reaching these arms hang on
  ##   Linux/podman, and the one terminating shape never reaches the path.
  ## * **R16** (`runtime.nim`, `runConcolicCollectImpl` param binding) — every
  ##   concolic-bound scalar was an idealised non-wrapping `Z3Int` regardless
  ##   of declared width/signedness, so `concreteBranchOutcome` evaluated with
  ##   different arithmetic than the real program. `addU8Gate(200, 100)`
  ##   really wraps to 44 and takes the `if`; concolic reported the OPPOSITE
  ##   arm, feeding a wrong `branchTrace` into a `concolicFlip` G2 solve.
  ##   New `concolicScalarPromotesSoundly` — shares `promoteSound`'s core
  ##   argument but carves out width-64 signed, since `promoteSound`'s extra
  ##   range requirement bounds `wmExplore`'s fork cost and is not a soundness
  ##   condition. Affects the CONCOLIC path, i.e. the mode the fuzzer uses.
  ## * **R22** (`runtime.nim`, the `isAssign` arm) — an out-of-range
  ##   assignment into a `range[lo..hi]` local raises `RangeDefect` in real
  ##   Nim; the engine modelled no such fork anywhere (the only `RangeDefect`
  ##   fork in the whole engine was float->int conversion), so a genuine
  ##   defect at an assignment was invisible to a raise-target search. Now
  ##   forks via `forkAssignRangeCheck`, discharging provably-in-range
  ##   assignments against `#161`'s interval machinery first (measured: ~33ms
  ##   vs ~716ms on a 20-deep redundant chain without the discharge).
  ##   Verdict change: `sxUnsat` -> `sxRaised`. Scoped to the local-variable
  ##   site; field and element writes remain unmodelled, enumerated in the
  ##   handoff.
  ##
  ## Not bumped for, and why: R8/R17 change only witness VALUES (a cached
  ## verdict stays correct); R9/R10 are diagnostics; R11/R12 are
  ## behavior-neutral refactors verified against the existing suites.
  ## `/code-review` round 1 on the combined #161-#163 surface (2026-09-18) —
  ## five verdict-changing fixes, bumped together because a cache entry
  ## written under any one of them can replay a wrong verdict under the
  ## others. In ledger order (`docs/issue-0163-opaque-call-taint.handoff.md`,
  ## "Review ledger — /code-review round 1"):
  ##
  ## * **R1** (`runtime.nim`, opaque arm) — the `opaqueInert` fast path
  ##   returned without ever lowering `stmt.cargs`, so an argument's own
  ##   defect obligation was never asserted. `sink(a div b)` reported
  ##   `sxSat` with a witness free to pick `b == 0`, on a program that
  ##   really raises `DivByZeroDefect` before the target. Harmless while
  ##   every opaque call tainted (#137); slice 4 removed the taint and left
  ##   the missing lowering underneath. The inert path now lowers each
  ##   argument for effect and drains the scalar raise forks, while the call
  ##   itself stays a no-op. Verdict change: `sxSat` -> `sxRaised`.
  ## * **R2** (`dsl_typebridge.nim`, enum arm) — the emitted domain floored
  ##   at `0'i64` with no `minOrd` tracked, and sized `bits` from the enum's
  ##   member COUNT rather than its ordinal magnitude. A negative-ordinal
  ##   enum excluded its own legal values, and `bvule(bv8, 300)` truncated
  ##   mod 256 to `<= 44`. Both produced a false `sxUnsat`. Now tracks true
  ##   `[minOrd, maxOrd]`, derives `signed := minOrd < 0`, and sizes the
  ##   width from the magnitude needed. Verdict change: `sxUnsat` -> `sxSat`.
  ## * **R3** (`runtime_heap.nim` `isArmField`; `runtime.nim`
  ##   `extractFromSymVal`'s `itVariant` arm) — a range-typed field inside a
  ##   variant ARM, read through a ref, got neither the path constraint nor
  ##   the witness clamp. W4 fixed the generic deref arm only. False `sxSat`
  ##   on an illegal value, then `RangeDefect` in the caller's own process
  ##   when that witness materialized. Verdict change: `sxSat` -> `sxUnsat`.
  ## * **R4** (`runtime.nim`, `extractTableEntries`) — the Table-value
  ##   sibling of W2: the constraint side was mirrored for tables, the clamp
  ##   side was not. An unread literal key (the key list is a static
  ##   whole-body scan, not gated to the winning path) extracted a
  ##   model-free value and raised `RangeDefect` in the caller. Witness-only,
  ##   but it changes what a cached SAT result hands back.
  ## * **R15** (`dsl_parser.nim`, `parseExpr`'s `nnkSym` arm) — an enum
  ##   constant in expression position embedded its DECLARATION POSITION
  ##   instead of its ordinal, because `n.getType` flattens enum fields to
  ##   bare `nnkSym` and discards explicit values, leaving the branch that
  ##   was meant to read them unreachable. Every arm of a non-dense enum
  ##   shifted by one: false witnesses on two arms, a false `sxUnsat` on the
  ##   third. Now resolves via `getTypeInst` and tracks real ordinals,
  ##   mirroring the classifier. PRE-EXISTING from #141, not a regression of
  ##   this branch. Verdict change: `sxUnsat` -> `sxSat`, and wrong witness
  ##   -> right witness.
  ## Issue #163 wiring audit, W9 — the overflow obligation keyed on the LEFT
  ## operand's stamp alone. `lowerArith`'s two guards read only `a`, and a
  ## width-LESS `svInt` on the left with a stamped operand on the right
  ## (`s.len * x` where `x` is a promoted narrow/range param — `seqLen`
  ## lowers to a bare `mkIntVar` with no stamp) raised no obligation and
  ## built no overflow fork, in either integer mode. Verified false
  ## negative: real Nim raises `OverflowDefect` for
  ## `len(@[1, 2]) * 9_000_000_000_000_000_000` while `symexFind` answered
  ## `sxUnsat`. The stamp is now taken from whichever operand carries one —
  ## a fallback, not a merge, byte-identical when both or neither are
  ## stamped.
  ##
  ## Pre-existing rather than a #161 regression, but a hole in precisely the
  ## invariant #161 declares: the forbidden third state, an obligation
  ## neither discharged nor kept. 133->134, a SEPARATE number from 133
  ## because W9 landed after it and a v133 entry would replay the false
  ## negative.
  ##
  ## (Prior: 133 — the #163 wiring audit's remediation, landed as ONE bump covering five
  ## verdict changes. Deliberately one and not five: they landed in parallel
  ## across `dsl_typebridge.nim`, `runtime.nim` and `runtime_heap.nim`, and a
  ## single increment invalidates a stale entry exactly as completely as five
  ## would, while leaving one coherent story here instead of five interleaved
  ## ones.
  ##
  ## - **W2** — `seq[range[lo..hi]]` elements never received their declared
  ##   bounds. `ty.hasRange` had exactly ONE consumer in the runtime
  ##   (`allocateSym`'s `itInt` arm), and seq data is a Z3 array built by
  ##   `allocateSeqDataRaw`, so elements never passed through it. `s[0] > 100`
  ##   over `seq[range[0..100]]` answered `sxSat`; it answers `sxUnsat` now.
  ##   The read sites assert `bvRangeConds` and witness extraction clamps, so
  ##   an element that is never read cannot render out of range either.
  ## - **W4** — the same hole one heap hop over: a range-typed field of a
  ##   `ref object` is materialised by `heapSelect` at deref, never by
  ##   `allocateSym`'s recursion. This one CRASHED the caller's own test
  ##   process out of `symexFind` (`value out of range: 61 notin 50 .. 60`) —
  ##   the #162-slice-5 class exactly, which is why slice 5's value-object
  ##   tests never caught it.
  ## - **W3** — a char-bounded range ALIAS (`type Letter = range['a'..'z']`)
  ##   fell off the alias arm's literal-kind guard (`nnkCharLit` sorts outside
  ##   `nnkIntLit..nnkUInt64Lit`) into `feUnsupportedParamType`, degrading the
  ##   WHOLE run to `sxUnknown`. The inline spelling always worked — the same
  ##   one-route-fixed-one-route-forgotten shape #162 slice 3 existed to kill.
  ## - **W7** — plain enum params/fields carried no domain constraint, so an
  ##   out-of-domain ordinal was model-reachable (`e != A and e != B` over a
  ##   two-value enum answered `sxSat`). The classifier had been declining to
  ##   attach one for a reason #162 itself retired when `promoteSound` became
  ##   signedness-based. Sparse enums get `[0..maxOrd]`, a sound refinement.
  ## - **W6** — a range-typed (non-enum) variant discriminator has no
  ##   `vDiscTags` for an `else:` arm to fan out over, so both
  ##   discriminator-domain builders narrowed the domain to the explicit
  ##   `of N:` literals and every else-arm value was falsely unreachable.
  ##
  ## 132->133, skipping nothing: 132 is #163 slice 4 and remains the floor
  ## `tsymex_163_opaque_transparent` asserts.)
  ##
  ## (Prior: issue #163, slice 4 — the opaque-call taint was too coarse.) `walk`'s
  ## `#137` opaque-call arm tainted every continuation and set `w.sawUnknown`
  ## unconditionally, so an `echo` (or any other void, value-only-argument
  ## opaque call) placed ahead of the interesting branch degraded the whole
  ## query to `sxUnknown` even though it cannot affect the SUT's symbolic
  ## state: nothing writable was passed in (no `var`/`ref`/`ptr`/`cstring`/
  ## object/seq argument survives the parse-time `isInertOpaqueCall`
  ## allowlist — `dsl_parser.nim`), and no result was bound (statement
  ## position only). The arm now no-ops on `stmt.opaqueInert`, returning the
  ## input paths unchanged.
  ##
  ## A VERDICT change, unlike slice 3's errors-only bump: a target reachable
  ## only past such a call now reports `sxRaised`/`sxSat` where it previously
  ## reported `sxUnknown`. `canonicalize`'s `isCall` arm now encodes
  ## `;inert=` right after `;opaque=`, so a v131 cache entry for a program
  ## containing an inert-eligible opaque call never replays the old
  ## conservative verdict. 131->132.
  ##
  ## Issue #163, second defect (the opaque-call degrade was unclassified).
  ## `walk`'s `#137` opaque-call arm set `w.sawUnknown` BARE, so every
  ## `sxUnknown` it produced reached the Invariant-7 backstop in
  ## `runSymexImpl` and was reported as `weInternalWalkerFault` — "the walker
  ## itself hit a bug here" — for what is an ordinary unmodelled call. The arm
  ## now pushes a classified `feOpaqueCallUnmodelled` (sevError) naming the
  ## callee.
  ##
  ## Not a verdict change: the STATUS an affected query returns is `sxUnknown`
  ## before and after. It is an `r.errors` change, and `r.errors` is part of
  ## the cached result — a v130 cache entry would replay the old
  ## misdiagnosis — so the walker bumps. 130->131.
  ##
  ## Issue #163's FIRST defect (nelli's own instrumentation degrading every
  ## `{.cover.}`'d SUT) deliberately did NOT bump: `{.symexTransparent.}` is a
  ## parse-time drop, so the IR itself differs and `canonicalize(prog)` moves
  ## the key without help.
  ##
  ## Issue #162, second defect (range bounds on non-param positions).
  ## `ClassifiedType.range` was plumbed only into `IRParam`, so a range-typed
  ## object FIELD carried its bounds nowhere: the model was free to pick a
  ## value outside the declared range, and witness construction then raised
  ## `RangeDefect` out of the CALLER'S OWN test process. A crash, not a wrong
  ## verdict. The bounds now live on `IRType` — in Nim `range[lo..hi]` is a
  ## type — so fields, nested fields, array elements and seq elements all
  ## inherit the constraint through `allocateSym`'s existing recursion.
  ##
  ## A VERDICT change and a CANONICAL FORM change. `if b.lo > 100` over a
  ## field declared `range[0..100]` answered `sxSat` at 129 and answers
  ## `sxUnsat` at 130; `canonicalize(IRType)`'s `itInt` arm now encodes the
  ## bounds, so two programs differing only in a field's declared range no
  ## longer share a cache entry. Types WITHOUT bounds encode exactly as
  ## before, so every pre-#162 key is unchanged.
  ##
  ## 129 — Issue #162 (range base type). `classifyType` returned
  ## `tInt(64, signed = true)` for every `range[lo..hi]`, discarding the base
  ## type the bounds are written in. A `range[0'i32..100_000'i32]` is a
  ## subtype of int32 and Nim checks its arithmetic against int32's window;
  ## the walker checked it against a 64-bit window, where 1e10 fits, and lost
  ## a real reachable `OverflowDefect`.
  ##
  ## A VERDICT change, and one that lands UPSTREAM of promotion: `a * b` over
  ## `range[0'i32..100_000'i32]` answered `sxUnsat` under BOTH `isExact` and
  ## `isOptimised` at 128 and answers `sxRaised` at 129. Ranges written over
  ## plain `int` bounds — every such range in the suite before this issue —
  ## classify exactly as before.
  ##
  ## 128 — Issue #161 slice 3 (unchecked arithmetic). With `acOverflow` absent from
  ## `SymexSettings.arithChecks` — the release-like / `-d:danger` setting —
  ## signed overflow wraps rather than raising. The walker suppressed the
  ## raise fork for that setting but kept modelling promoted params as
  ## unbounded `Z3Int`s, which do not wrap, so a path guarded on a wrapped
  ## value was reported unreachable. `isExact` (BV, which wraps by
  ## construction) said otherwise, and two modes contradicting each other is
  ## exactly what ADR-0001 forbids.
  ##
  ## A VERDICT change: `if a*b < 0` over `range[0'i64..4e9]` answered
  ## `sxUnsat` under `isOptimised` at 127 and answers `sxSat` at 128, which
  ## is what `isExact` answered all along. Checked runs are unaffected — the
  ## new promotion ban is gated on the setting.
  ##
  ## 127 — Issue #161 slice 2 (the prune). `lowerArith` tries to DISCHARGE the
  ## overflow obligation statically — composing the operands' intervals and
  ## testing the result against the same `intBounds(width)` the fork
  ## predicate compares to — and emits the fork only when that proof fails.
  ##
  ## Verdicts are unchanged where the solver terminated: a discharged
  ## obligation is exactly one whose `overflowCondInt` is unsatisfiable, so
  ## Z3 would have pruned the same path. It bumps because it can still move
  ## a verdict at the margin — a run that exhausted its budget exploring
  ## those forks answered `sxUnknown` at 126 and can answer `sxUnsat`/`sxSat`
  ## at 127 — and because the run now reports `SymexResult.obligations`,
  ## a new observable.
  ##
  ## 126 — Issue #161 slice 1 (the floor). A `promoteSound`
  ## param is now allocated `svInt` WITH its static Nim `ziWidth`/`ziSigned`,
  ## so `lowerArith` keeps pushing `overflowCondInt` for it. Promotion changes
  ## the ENCODING, never the defect semantics.
  ##
  ## This is a VERDICT change, hence the bump: a reachable `OverflowDefect`
  ## on arithmetic DERIVED from a promoted param answered `sxUnsat` at 125
  ## and answers `sxRaised` at 126. The old answer was a false negative —
  ## promotion proved only that the param's OWN values fit its type, and
  ## silently deleted the obligation for every value derived from it.
  ##
  ## `promoteLoose` (isLoose, documented-unsound by opt-in) and
  ## `isIntOffset`-only promotions are unchanged and stay unstamped.
  ##
  ## Previously (125) — RFC-0010 B4 (config-discipline audit):
  ## `ResourceBudget`'s doc comment
  ## promised "0 = unlimited for every field"; four enforcement sites had no
  ## `cap > 0 and` guard, so an explicit 0 exhausted the budget on the very
  ## FIRST use instead of behaving as unlimited. TWO were fixed:
  ## `maxClosureInlineCount` (`applyClosureGround`'s inline-budget guard) and
  ## `maxBytesEncodingLen` (`runtime_strings.nim`'s `bytes()` length check)
  ## now guard with `cap > 0 and`, matching `maxFrontierSize`/
  ## `maxSplitParts`'s pre-existing house style.
  ##
  ## `maxCallDepth` was fixed and then REVERTED in round 2 of the same
  ## review: `isCall`'s depth check is ordinary NATIVE recursion in `walk`,
  ## so removing the cap does not make the search unlimited, it removes the
  ## only thing between the walker and the host stack — two reviewers
  ## reproduced a SIGSEGV against ordinary linear recursion. It is now a
  ## documented exception alongside `maxLoopUnwind`, whose two k-unroll sites
  ## are likewise UNCHANGED. See `ResourceBudget`'s own doc comment
  ## (`smt/types.nim`) for both rationales. VERDICT-AFFECTING (a SUT whose
  ## target is only reachable through one of the two fixed guards previously
  ## degraded to
  ## `sxUnknown`; it now reports the real verdict — see
  ## `tests/tsymex_configdefaults.nim`'s "RFC-0010 B4" suites), hence the
  ## bump. `renderAsChoicesVersion` does NOT move (see its own pin test,
  ## `tests/tsymex_phase15_CR2_cachekey.nim`, sub-test 6): no new witness
  ## shape or content, only which paths reach a witness at all — the exact
  ## "N37"/Bucket-2-opening no-op precedent already established below.
  ## 124->125.
  ## Prior: N46 audit determinism fix (RFC-chapulin-hardening bucket-2), walker
  ## v123: `mergeClosureExitHeap`'s per-type-key ITE merge (`runtime.nim`,
  ## the closure-exit-heap union for a multi-exit-path closure body) iterated
  ## `ePath.heaps` — a plain `Table[string, Z3AnyAst]` — directly while
  ## calling `Z3_mk_ite`, so the ORDER in which those ITE terms are
  ## registered with Z3 depended on the Table's internal hash-bucket layout
  ## rather than the program's own semantics. Found while auditing the
  ## query-assembly path for N46 (the B5-4 trip-wire's MSVC-vs-mingw walker
  ## wall-time divergence, RFC ledger). Fixed: the type keys are collected
  ## and sorted before the ITE-building loop, so term-construction order is
  ## fixed and build-independent (the `else` arm — the single-exit-path /
  ## unconditional-dominant-branch case — does plain dictionary assignment
  ## with no Z3 builder call, so its iteration order was never query-
  ## affecting and is left as-is). Same constraints reach Z3 either way (no
  ## heap/closure witness or verdict changes on the existing corpus — every
  ## affected SUT's set of asserted ITE terms is identical, only creation
  ## order changes) — behavior-preserving for verdicts, but the query Z3
  ## actually SEES (term IDs, internal ordering) is different, so this is
  ## treated as verdict-affecting per this codebase's own cache-rotation
  ## discipline (a changed query is a changed cache-key domain even when the
  ## decided verdicts happen to be unchanged on every currently-pinned SUT).
  ## AUDIT SCOPE NOTE: this is the only unordered-container-into-Z3-builder
  ## site found reachable from a query-construction path (Env/vArmFields/
  ## armFields already use OrderedTable; canonicalize's cache-key already
  ## sorts Table keys explicitly, see its own `Callees sorted by name`
  ## comment). It is NOT reachable by the B5-4 trip-wire's own SUT (no heap/
  ## ref/closure use there), so this fix, while real, does not by itself
  ## explain N46's specific divergence — see
  ## `tests/tsymex_r6_b5_chained.nim`'s trip-wire comment for the full N46
  ## adjudication (curve measured, CI skip left in place).
  ##
  ## Prior: N49 fix (RFC-chapulin-hardening bucket-2, N7 design round), walker
  ## v122: a dotted-field lvalue mutation (`obj.seqField.add(x)`,
  ## `w.items.del(i)`, etc. — plain OR variant-arm object fields) used to
  ## CRASH AT COMPILE TIME (`dsl_typebridge.nim:413 "node has no type"`,
  ## the A5 hard-crash class) — the `#145 mutations recognised by name +
  ## receiver kind` arm (`parseStmtInner`'s `nnkCall`/`nnkCommand` handling)
  ## only ever matched a BARE-SYMBOL receiver, so a dotted-field receiver
  ## fell through to the generic `ensureProcRegistered` call path, which
  ## then tried to register/classify Nim's own compiler-magic seq/string/
  ## Table/HashSet mutator as an ordinary user proc — its `monomorphize()`d
  ## formal-parameter type carries no resolved type. Adjudicated: a genuine
  ## value-typed field-write REBIND (reconstructing the whole enclosing
  ## record with one field replaced) is a real new engine capability, out
  ## of proportion for this fix; instead the shape is declined HONESTLY at
  ## PARSE TIME via the new `isKnownMutatingReceiverCall` predicate
  ## (`dsl_parser.nim`), mirroring `obj.plainField = value`'s own
  ## pre-existing sibling decline. RED (crash) -> GREEN (classified
  ## `sxUnknown`, never a crash) — a genuine verdict-surface change (a
  ## binary-aborting crash is not any kind of prior verdict), hence the
  ## walker bump. New suite `tests/tsymex_r6_n49_dottedfield_mutation.nim`.
  ##
  ## Prior: N14 modeling slice (RFC-chapulin-hardening bucket-2), walker v121:
  ## three previously-unmodeled seq ops gained real Z3 encodings —
  ## element ASSIGNMENT `xs[i] = v` (new `isIndexAssign` statement, mirrors
  ## `isIndex`'s own OOB `IndexDefect` fork, `store()` via the pre-existing
  ## `storeSeqElem` helper), `.pop()` (new `isSeqPop` statement — needs a
  ## fresh return-value bind ALONGSIDE the receiver rebind, `result =
  ## data[len-1]; len' = len-1`, `IndexDefect` on empty), and `.del(i)`
  ## (Nim's swap-with-last, `data' = store(data, i, data[len-1]); len' =
  ## len-1`, modeled via a NEW raise-fork sink `seqOobConds`/
  ## `drainSeqOobRaises` mirroring `strIndexOobConds`'s SND-4 pattern — `.del`
  ## was already a plain `isAssign`, so the lighter sink route sufficed).
  ## Also fixed, one layer up from N14's own item 5 (`in`/`.contains()` on a
  ## seq): the parse-time `contains(c,k)` recognizer (`dsl_parser.nim`) only
  ## ever routed `itTable`/`itSet` receivers into the (already-safe)
  ## `iekContains` IR node — an `itSeq` receiver fell through to ordinary
  ## callee resolution and CRASHED AT MACRO-EXPANSION TIME walking
  ## `system.contains`'s generic `openArray` body (the A5 hard-crash class).
  ## Widened the gate to `itSeq` (with the same `nnkHiddenStdConv` unwrap the
  ## `[]`-slice arm already needed for the seq->openArray implicit
  ## conversion) — `v in xs` now reaches `iekContains`'s pre-existing
  ## `feUnsupportedOp` classified decline instead of aborting the whole
  ## macro expansion. `.insert(v, i)` and `seq == seq` stay classified-
  ## declined, unchanged (adjudicated: both need either a quantifier or an
  ## unbounded symbolic-length unroll to model soundly — outside this
  ## engine's quantifier-free doctrine; see `tests/tsymex_r6_n14_seqops.nim`'s
  ## header for the full per-op adjudication). VERDICT-AFFECTING (three ops
  ## flip from classified-decline/inert-no-op to real modeling; one crash
  ## site becomes a classified decline), hence the bump. New suite
  ## `tests/tsymex_r6_n14_seqops.nim`.
  ## Same slice, N20 (k-unroll decline misclassification): a plain
  ## while-loop's `beBudgetExhausted` fires even when a `symexAssume` has
  ## already bounded the trip count well under `maxLoopUnwind` (reproduced:
  ## `symexAssume(n < 3)` against the default `maxLoopUnwind = 5` still
  ## exhausts) — a STRUCTURAL k-unroll limitation (no per-iteration
  ## satisfiability check on the continue branch), not a soundness gap; the
  ## verdict itself stays correct either way. A genuine fix (per-iteration
  ## `trySolve`) would be this engine's FIRST mid-loop solver call — every
  ## OTHER solver call is deferred to a path-terminal point — so this slice
  ## improves the CLASSIFICATION instead: a new sibling `SymexErrorKind`,
  ## `beBudgetExhaustedAssumedBound`, reported (never both) when a purely
  ## lexical, zero-solver-cost parse-time check
  ## (`collectAssumedLoopBound`/`collectAssumedBoundVars`, mirroring
  ## `collectIntOffsetParams`'s own proc-scoped pre-pass idiom) finds the
  ## guard references a `symexAssume`-constrained variable. Status/
  ## soundness UNCHANGED — diagnostic-only, technically not verdict-
  ## affecting on its own, but bumped in lockstep since it lands in the same
  ## slice as the N14 modeling above. New suite
  ## `tests/tsymex_r6_n20_boundedloop.nim`. Seeded for a future round: the
  ## per-iteration solver-check design itself (see that suite's own header
  ## for the sketch).
  ## Prior: Bucket-2 opening fix-slice (N29, HOF/seq sort-mismatch class), walker
  ## v120: `lowerSeqLit`'s empty-literal branch (Round-6 B6 rider) built an
  ## inert `Array[Int, Bool]`-sorted placeholder for EVERY empty `@[]`
  ## literal, including BACKED element types (`seq[int]`, `seq[bool]`, ...).
  ## The rider's own soundness argument ("a length-0 seq's data is never
  ## READ") does not extend to a later `.add`/`.insert` MUTATION:
  ## `iekSeqAdd` et al. unconditionally `wrap()` `seqDataRaw` as
  ## `Z3Array[Z3Int, <elemTy's declared sort>]` with no validation, so
  ## `var xs: seq[int] = @[]; xs.add(a)` reinterpreted the Bool-sorted
  ## placeholder as a BitVec64-ranged array and Z3 rejected the resulting
  ## `store()` ("domain sort (_ BitVec 64) and parameter sort Bool do not
  ## match"). This was the true mechanism behind the long-ledgered "N29 HOF
  ## lambda domain-sort mismatch" — confirmed via stack instrumentation
  ## that the crash fires on the FIRST post-`@[]` mutation, before
  ## `buildClosure`/`lowerHofCall` are ever reached; every prior
  ## investigation (N16, N37) observed the failure surface downstream in a
  ## HOF-shaped test file and inferred a closure-funcSym cause without
  ## tracing the actual raise site. Fixed in `lowerSeqLit`: an empty
  ## literal with a BACKED `elemTy` now allocates the real typed empty
  ## backing array (via `allocateSeqDataRaw`, exactly like the non-empty
  ## branch already does — cost-free, since that proc only ever declares a
  ## fresh Z3 array constant) instead of the generic placeholder; the
  ## placeholder itself is UNCHANGED for genuinely unbacked element types
  ## (`seq[(string,string)]` and similar), preserving the rider's original
  ## purpose. VERDICT-AFFECTING (a false `sxUnknown` on `.add`-built seqs
  ## flips to the correct verdict), hence the bump.
  ## Prior: Bucket-1 re-review fix-slice (Critical + High residue), walker
  ## v119:
  ## four VERDICT-AFFECTING fixes (items 1/2/5/7a of the slice) bumped
  ## together.
  ##
  ## Item 1 (Critical): `isStringHigh`'s `n[1]` type-classification touch
  ## (`dsl_parser.nim`'s `nnkCall` arm) ran whenever `calleeSym.strVal ==
  ## "high"`, with no guarantee `n.len == 2` on that path -- a zero-arg user
  ## proc named `high` (`proc high(): int`) reached this with `n.len == 1`,
  ## making `n[1]` an out-of-bounds NimNode index at PARSE (compile) time --
  ## a whole-compile crash for the SUT, not a walk-time decline. Fixed by
  ## folding `n.len == 2` into the condition FIRST (Nim's `and` short-
  ## circuits left to right), before either field-access clause touches
  ## `n[1]`. VERDICT-AFFECTING: a SUT that previously failed to COMPILE at
  ## all now parses and walks normally.
  ##
  ## Item 6 (folded into item 1): `low(s)` on a string receiver used to
  ## decline (non-int-family `typeNodeName` miss) even though it is
  ## trivially the constant 0 (Nim strings/seqs are always 0-indexed) --
  ## symmetric carve-out to the pre-existing `isStringHigh`/`s.high` handling
  ## a few lines below. VERDICT-AFFECTING: a previously-declined `low(s)`
  ## comparison now resolves a real SAT/UNSAT verdict.
  ##
  ## Item 2 (High): `lowerConvIntReinterpret` (`runtime.nim`) had no `svInt`
  ## arm -- raiseAssert for anything but svBV8/16/32/64. A width-64
  ## `isIntOffset`-promoted param (`allocateSym`'s `itInt` arm) allocates
  ## `svInt` (a Z3 Int-sorted value, no bit pattern), so `uint(x)` on such a
  ## param crashed the run. A signedness retag has no sound meaning on a Z3
  ## Int sort (unlike the BV arms' pure tag-flip, which IS sound because a
  ## BV's raw ast is signedness-agnostic), so this is a classified decline
  ## (`degradeAlloc`, item 9), never a faked reinterpret. VERDICT-AFFECTING:
  ## a previously-crashing shape now reports a classified `sxUnknown`.
  ##
  ## Item 5 (Medium): `degradeStrArm`'s `iekStrUnsupported` placeholder used
  ## to key its result TYPE off `e.strOp` (a per-name allow-list -- only
  ## "parseFloat" got a non-string placeholder), which was never total: ANY
  ## unmodeled stdlib string-method call reaching the generic name-lookup
  ## fallback (`getStdlibModelFor` returning `smkUnregistered`) got a
  ## `svString` placeholder regardless of its REAL return type, reproducing
  ## the same type-mismatch crash class `parseFloat` originally surfaced for
  ## any int/bool-returning unmodeled call. Fixed architecturally: a new
  ## `IRExpr.strRetTy` field (`types.nim`, `StrOpKinds`' shared payload, `##
  ## itString` sentinel default) threads the call EXPRESSION's own
  ## classified static type from the parser; `degradeStrArm` now dispatches
  ## on `e.strRetTy.kind` directly instead of the `e.strOp` name lookup (the
  ## `parseFloat` special case is retired, subsumed by the general
  ## mechanism). `emitExpr`'s `StrOpKinds` arm and
  ## `tests/tsymex_r6_r6_emit_roundtrip.nim`'s `fieldwiseEq`/sentinel both
  ## learned the new field. VERDICT-AFFECTING: an unmodeled int/bool/float-
  ## returning string-method call now reports a classified `sxUnknown`
  ## instead of crashing.
  ##
  ## Item 7a (capability gain, verdict-affecting): the A1 same-width
  ## reinterpret fix (9019d90, `iteSV`... -- see the "same-width signedness
  ## reinterpret" entry above) already made `uint32(x)`-from-`int32` resolve
  ## a real `sxSat` verdict; `tests/tsymex_tot1_totality_corpus.nim`'s own
  ## §0 corpus cell for this shape still asserted the PRE-9019d90 `sxUnknown`
  ## decline. Moved out of the generic §0-declines-cleanly table into a
  ## dedicated suite pinning the honest `sxSat` witness plus an UNSAT
  ## soundness companion (mirrors this file's own "EXCLUDED as now-modeled"
  ## precedent for prior capability gains).
  ##
  ## Items 3/4/8/9 (residue, non-verdict-affecting): `storeSeqElem`'s
  ## val-kind-mismatch placeholder and `seqElemAt`'s unsupported-elem-kind
  ## placeholder both used a bare fixed Z3 const name, missing the 2385f84
  ## uniquification sweep -- both now route through `freshDegradeName`.
  ## `placeholderBoolDecline` (the `cmpBV`/`svLeafEq` placeholder-comparison
  ## chokepoint) likewise uniquified. The CR-1c carrier table's `allocDegrade`
  ## row corrected (Path/`w`-scope was never the selector; `walkHeapArm`'s own
  ## sites have `w` in scope and correctly use `allocDegrade` anyway) and a
  ## bolded routing callout added to the `degradeStrArm` row. New
  ## `degradeAlloc(ty, kind, msg, tag)` helper fuses the
  ## `allocDegrade`+`freshDegradeName`-paired idiom into one call, migrated
  ## at 13 of `runtime.nim`'s 25 pre-existing `allocDegrade` call sites; the
  ## remaining 12 are NOT this paired shape at all and stay on bare
  ## `allocDegrade` by design (7 use the `.unalloc`-suffixed `baseName`
  ## pattern for the param/witness/table/set catch-alls, keying off the
  ## allocation's own name rather than a fresh counter; 5 are genuinely
  ## unpaired -- vacuous `mkBool(true)`/forwarded-operand returns, or the one
  ## documented `rawConstOf` exception). `tests/
  ## tsymex_r6_n38_degrade_pairing_audit.nim` is the permanent regression
  ## backstop. Extraction/hygiene only -- no verdict class changes.
  ## 118->119.
  ##
  ## N46-followup-4 (round-6 raise-class-audit follow-on: ref-to-multi-variant
  ## witness-rendering fix), walker v118: fixes the pre-existing, unrelated
  ## crash `tsymex_r6_heap_raise_totality.nim`'s header documented (found
  ## during the heap-raise-totality slice, v113) -- rendering a witness for a
  ## `ref`-to-multi-axis-variant PARAMETER crashed with an unhandled
  ## `KeyError` (`readUInt8`: "key not found: p.kindA") even with ZERO
  ## heap-deref/field-access involved (a bare `if p != nil: symexTarget(...)`
  ## reproduces it). Root cause: `extractFromSymVal`'s `svRef`/`svPtr`
  ## "no observed pointee" arm (`runtime.nim`) has a `case pointee.kind`
  ## covering `itInt`/`itBool`/`itFloat32`/`itFloat64`/`itTuple`/`itVariant`
  ## explicitly, falling through to a generic `else: discard` for everything
  ## else -- `itMultiVariant` landed in that `else`, so NO witness leaf was
  ## ever written for any of the pointee's sub-paths (not even the per-axis
  ## discriminators), while `emitTyAndReader`'s `itMultiVariant` arm
  ## (`symex.nim`) unconditionally reads every axis's discriminator when
  ## rendering ANY SAT witness for the param, regardless of whether the
  ## pointee was ever dereferenced (mirroring how the `itTuple`/`itVariant`
  ## arms beside it always reconstruct the full pointee). Fixed by adding an
  ## `of itMultiVariant:` arm that mirrors the `itTuple` arm's default-only
  ## treatment: materialise a proto multi-variant via `allocateSym` and
  ## extract its default leaves, so every sub-path the reader might query
  ## exists. No observed-value override is possible here (unlike the
  ## `itVariant` arm's own override step) because the walker's own heap-deref
  ## support for a ref-to-multi-variant pointee is itself still declined
  ## (`heRefVariantUnsupported`, N46-followup-2) -- `currentHeapDerefVals`
  ## never carries an entry for this shape, so a replayable default is
  ## exact, not an approximation. WITNESS-CONTENT-AFFECTING (a crash becomes
  ## a render): no verdict changes for any previously-non-crashing SUT.
  ## 117->118.
  ##
  ## N46-followup-3 (round-6 raise-class-audit category-d closure), walker
  ## v117: closes the LAST 6 category-d ("uncertain reachability") entries
  ## `tsymex_r6_n36_raise_class_audit.nim`'s N46 slice (v111) left as an
  ## honest backlog -- `rawAnyAstOf` (1), `coerceIntLit` (3), `lower`'s
  ## `iekField` final `else` (1), `storeSeqElem`'s val-kind mismatch (1), all
  ## `runtime.nim`. Per-site adjudication:
  ##
  ## 1. `rawAnyAstOf`'s `else` (composite `SymVal` kinds -- svSeq/svArray/
  ##    svTuple/svVariant/svMultiVariant/svClosure/svUninterpRef -- with no
  ##    single-leaf Z3 sort): CONFIRMED LIVE by a direct container probe --
  ##    an ordinary `type SeqId = distinct seq[int]` PARAMETER (zero heap/ref
  ##    involvement) reaches `allocDistinctSym`'s composite-base branch
  ##    (`baseIsDecidable` is false for `itSeq`), which calls
  ##    `rawAnyAstOf(baseRep)` on the `svSeq` base representative to derive
  ##    its Z3 sort for the (bijectivity-skipped) inject/eject func-decls --
  ##    pre-fix, `symexFind` on the probe crashed the whole run to
  ##    `weInternalWalkerFault` (`ValueError: rawAnyAstOf: unsupported
  ##    distinct base kind svSeq`) instead of the honest per-path `sxUnknown`
  ##    this class of gap should report. Folded into the SAME `allocDegrade`
  ##    arm `svTable`/`svSet` (N41) already use -- identical "compound value,
  ##    no single-leaf sort" shape, just reached from a different caller
  ##    (`allocDistinctSym` rather than `sortOfTuple`/`heapValueSort`).
  ##    VERDICT-AFFECTING: a `distinct <composite>` value (param, field, or
  ##    return) previously masked EVERY path in the run behind a whole-run
  ##    `weInternalWalkerFault`; now only the path(s) actually touching it
  ##    degrade to `sxUnknown`, and unrelated sibling paths (e.g. an
  ##    unconditional target on a hazard-free branch) resolve correctly.
  ##
  ## 2. `coerceIntLit`'s three non-numeric `proto.kind` arms (svUninterpRef,
  ##    svBool, the composite list): RECLASSIFIED category-c, not converted.
  ##    `symexFind`/`symexFindAllWitnesses` declare their SUT parameter
  ##    `fn: typed` -- Nim fully sem-checks the procedure BEFORE the macro
  ##    body runs, so this DSL only ever classifies an ALREADY TYPE-CHECKED
  ##    AST. Every one of `coerceIntLit`'s 4 call sites supplies a `proto`
  ##    that is the SymVal of whatever Nim expression sits in the SAME
  ##    static position as the integer literal being shaped -- for Nim to
  ##    have accepted that program, the position's type must implicitly
  ##    unify with a bare int literal, which Nim's own conversion rules
  ##    restrict to {int8..int64, uint8..uint64, float32, float64} (floats
  ##    never reach this proc -- they route to `iekFloatLit`) plus a
  ##    `distinct` type whose base resolves through that same family. `bool`,
  ##    any composite, and an uninterpreted-ref value are excluded by the
  ##    compiler pass that runs before this DSL ever sees the AST -- not
  ##    "unobserved", structurally impossible. Full argument on
  ##    `coerceIntLit`'s own doc comment.
  ##
  ## 3. `lower`'s `iekField` final `else` (`recv.kind` outside svTuple/
  ##    svVariant/svMultiVariant) and `storeSeqElem`'s itRef/itPtr val-kind
  ##    mismatch: CONVERTED, defense-in-depth, no independently constructed
  ##    repro for either (matching the precedent N46-followup-2 already set
  ##    for its own four unreproduced `refSV.kind`-mismatch conversions,
  ##    v113). Both sites' STATIC-TYPE argument for unreachability was traced
  ##    and holds (the parser only ever emits `iekField` for a tuple/variant/
  ##    multi-variant-classified receiver; every traced producer of a ref/ptr
  ##    seq element -- env lookup, `allocateSym`'s itRef/itPtr arm, and
  ##    `applyClosureGround`'s N46-hardened `allocateSym` fallback -- is
  ##    kind-consistent by construction) but neither closes off a
  ##    walk-time-only `iteSV`-merge-of-a-degraded-placeholder divergence
  ##    from a variable's STATIC kind, the exact mechanism left open for
  ##    N46-followup-2's own four sites. In-band degrade either way costs
  ##    nothing if truly dead and closes the hazard if not.
  ##
  ## Zero pattern-(B) `runtime.nim` markers remain `category-d`: 78 -> 75
  ## marked (rawAnyAstOf/iekField/storeSeqElem no longer raw raises, not
  ## re-marked), all 75 now `category-c`. 116->117.
  ##
  ## A1 adjudication slice (round-2 seed: S3_strindex/S10b_strconv/A1_bitwise
  ## first-principles review), walker v116, three independent engine fixes:
  ##
  ## 1. S3 `.high` on a string (`dsl_parser.nim`'s `nnkCall` arm): round-6's
  ##    A0 `low(T)`/`high(T)` type-magic fold intercepted ANY `high`/`low`
  ##    call with 2 args, including a VALUE argument (`s.high` desugars to
  ##    `high(s)`) — `typeNodeName(n[1])` on a value symbol returns the
  ##    VARIABLE's name, which is trivially "non-int-family", so A0 always
  ##    `return`ed a classified decline before the S3-specific `.high`
  ##    lowering (`len(s)-1` via `iekStrLen`) further down the same proc
  ##    could ever run — permanent dead code. Carved out exactly the shape
  ##    S3 already models (string receiver, `high`) via a `classifyType`
  ##    check on the ARGUMENT (not the callee), leaving A0's original
  ##    fault-prevention scope (type arguments, and every other value type)
  ##    untouched. VERDICT-AFFECTING: a genuinely-provable `sxSat` was
  ##    reporting `sxUnknown` then crashing (`FieldDefect` on `.witness`).
  ##
  ## 2. S10b `parseFloat` classification (`runtime.nim`'s `degradeStrArm`):
  ##    `iekStrUnsupported`'s degrade placeholder was unconditionally
  ##    `svString` — correct for its string-shaped callers (toOct/toHex/
  ##    $float/case-fold-miss/mutation) but wrong for `parseFloat`, whose
  ##    successful path is a `float`. The mismatch was silent until a
  ##    downstream op touched the placeholder: `parseFloat(s) == 1.5`
  ##    compared the fabricated svString against an svFloat64 RHS, crashing
  ##    inside `cmpString` and escaping to the whole-run catch-all as
  ##    `weInternalWalkerFault` — masking the classified
  ##    `seUnsupportedStringOp` already recorded two lines earlier in the
  ##    same proc. Keyed the placeholder's type on `e.strOp` so `parseFloat`
  ##    gets a float-typed placeholder; every other caller unaffected.
  ##    VERDICT-AFFECTING (error classification): `sxUnknown` now carries
  ##    the intended classified kind instead of an internal-fault kind.
  ##
  ## 3. A1 cell 6 same-width int reinterpret (`iekConvIntReinterpret`, new
  ##    IR kind — `types.nim`/`dsl_parser.nim`/`runtime.nim`): round-6 B2
  ##    recorded `uint32(x)`-from-`int32`-style same-width signedness
  ##    reinterprets as a classified decline ("no reinterpret primitive is
  ##    modeled"), but this was mis-scoped — B2's actual soundness finding
  ##    was that the pre-B2 identity pass-through left a STALE `signed` flag
  ##    on the result, not that the conversion was unrepresentable. Every
  ##    fixed-width Nim int already allocates as an svBV* whose raw Z3 bit
  ##    pattern is signedness-agnostic (only the `signed` tag steers which
  ##    downstream comparison/shift-right variant a later op picks), so a
  ##    same-width reinterpret needs no new Z3 primitive — just a `signed`
  ##    tag correction on the SAME bits, sound for every input (not just the
  ##    cell that found the gap). This was occluding the chronos-faithful
  ##    `slotIndex(pos, cap) = pos and capMask(cap)` twin cell's genuinely
  ##    provable `sxUnsat` (`capMaskD2`'s `uint(cap - 1)`) — reported
  ##    `sxUnknown` instead. `tsymex_r6_b2_intwidth.nim`'s former B2-10
  ##    decline pin retired and replaced with a SAT + soundness-UNSAT proof
  ##    pair (B2-14/B2-15). VERDICT-AFFECTING (the whole reason for the
  ##    bump): a genuinely-provable `sxUnsat` cell reported `sxUnknown`.
  ##
  ## renderAsChoicesVersion unchanged: none of the three fixes change any
  ## already-SAT witness's rendered shape/content (fix 1 adds a new provable
  ## SAT witness on a previously-unreachable-verdict path; fix 2 only
  ## changes an sxUnknown's error CLASSIFICATION, never a witness; fix 3
  ## only affects sxUnsat/sxUnknown-vs-sxUnsat verdicts, never a rendered
  ## witness).
  ##
  ## Round-6 re-review closing slice (iteSV merge-degrade follow-ups),
  ## walker v115:
  ##
  ## Item 1 (re-opened): the v114 entry below claims `svSeq`'s genuine-
  ## (non-placeholder-)merge branch was included in that round's fix — it
  ## was not. `iteSV`'s `svSeq` arm still fell through a shared `t` after
  ## `allocDegrade(...)` for a genuine element merge, the exact collapsed-
  ## concrete-value class v114 closed for every OTHER composite kind. Now
  ## genuinely fixed with the same idiom (`allocateSym(tyOf(t), ...)`);
  ## `tyOf` is faithful for `svSeq` (`tSeq(sv.seqElemTy)` round-trips the
  ## stored elemTy field directly, unlike `svVariant`/`svMultiVariant`'s
  ## live-value reconstruction — see item 2). VERDICT-AFFECTING for the
  ## same reason as v114's fix: a symbolic-index ite-fold over an array of
  ## seq-typed elements could otherwise collapse to the last element,
  ## independent of the index.
  ##
  ## Item 2: `tyOf`'s `svVariant`/`svMultiVariant` arms rebuild the
  ## placeholder `IRType` from the live SymVal but omitted the PLAIN
  ## (shared, always-present) field names/types — even though the SymVal
  ## fully carries them (`vPlainFields`/`vPlainFieldNames`). A degrade-
  ## placeholder allocated from the resulting empty-plain-fields type then
  ## made a later ordinary plain-field read (`iekField`) fall through to a
  ## `raise ValueError` blaming a nonexistent parser bug (caught at top
  ## level as `sxUnknown`, but with a misleading diagnostic). Fixed by
  ## threading `vPlainFields`/`vPlainFieldNames` (and the multi-variant
  ## equivalents) through to `tVariant`/`mkMultiVariant`. Per-arm tag names
  ## and the disc's full ordinal domain remain unrecoverable (never stored
  ## on `SymVal`) but are confirmed inert for `allocateSym`'s own
  ## round-trip. VERDICT-AFFECTING: closes a false-raise path that could
  ## previously fire on an ordinary plain-field read of a merge-degraded
  ## variant.
  ##
  ## Item 3: uniquified `iteSV`'s `__iteSVMergeDegrade`/
  ## `__iteSVUninterpDegrade` fresh-const names (Z3 interns by
  ## `(name, sort)`, so two distinct merge occurrences of the same kind
  ## previously shared one symbol) and `eqBV`/`neBV`'s `__eqBVDegrade`/
  ## `__neBVDegrade` for the same reason, via the established
  ## `currentBorrowReboxCounter`/`currentExnRefCounter` per-run-counter
  ## idiom. Extraction-only (no verdict class changes — a degraded run's
  ## fresh placeholder was always untrusted; this only rules out one fresh
  ## placeholder accidentally aliasing another's Z3 symbol).
  ##
  ## Round-6 re-review (items 1-2), walker v114:
  ##
  ## Item 1 (the priority, #High): `iteSV`'s composite-merge arms
  ## (`svString`/`svTable`/`svSet`/`svVariant`/`svMultiVariant`/
  ## `svUninterpRef`, plus `svSeq`'s genuine-non-placeholder branch) used to
  ## `allocDegrade(...); t` -- returning ONE OPERAND'S CONCRETE VALUE
  ## unconditionally, ignoring both `cond` and the accumulator `e`, so the
  ## symbolic-index ite-fold (`res = arrElems[0]; for k: res = iteSV(cond_k,
  ## arrElems[k], res)`) always collapsed to the LAST array element
  ## regardless of the index. VERIFIED (adversarial container probes, see
  ## `iteSV`'s own doc comment for the full writeup): the expression-level
  ## `iekIndex` call site is dead code (the parser never emits it for
  ## `arr[i]` -- always A-normalises to the `isIndex` statement); the one
  ## live route (`isIndex`) reached `isTargetLabel` with `uncertain == true`
  ## in every constructed probe, so today's collapse is sound in practice
  ## but only via a caller-shape coincidence (a leaked, undrained
  ## `loweringDidDegrade` threadvar racing whatever `lower()`/
  ## `lowerBoolInExpr` call happens to run next on the SAME path), not by
  ## construction. Fixed regardless: the group arm now returns a genuinely
  ## FRESH, unconstrained placeholder of the operand's own kind
  ## (`allocateSym(tyOf(t), ...)`, the `eqBV`/`neBV` idiom); `svUninterpRef`
  ## returns a fresh same-sort const (mirrors the `svRef`/`svPtr` arm,
  ## since `allocateSym`'s `itUninterp` arm hard-raises for a genuine
  ## cluster-E sort name); `svClosure` is left unchanged (a closure's
  ## `closureSite` is not a Z3-modelled value at all, so no fresh
  ## placeholder can be expressed) but is confirmed unreachable from either
  ## live fold today (there is no `itClosure` IRType, so neither an
  ## `array[N, T]` element type nor a variant arm-field type can BE a
  ## closure). VERDICT-AFFECTING: closes a soundness gap that depended on a
  ## coincidence rather than a guarantee -- a future batched-multi-path
  ## caller (e.g. a HOF/closure fold merging several call-return paths)
  ## could otherwise have lost that race and let a collapsed value size a
  ## verdict.
  ##
  ## Item 2: `defaultZero`'s `itSeq` placeholder arm claimed to mirror
  ## `allocateSym`'s `itSeq` placeholder arm EXACTLY but omitted
  ## `seqUnsupportedFieldReason`/`seqUnsupportedFieldKind`; now threads both,
  ## closing a latent (no live SUT yet exercised a read through a
  ## `defaultZero`-sourced placeholder) mismatch. 113->114.
  ##
  ## N46-followup-2 (round-6 re-review, heap-raise totality slice), walker
  ## v113: closes the `runtime_heap.nim` LEDGERED-LIVE backlog N46 (v111)
  ## opened when it widened the raw-raise-in-lower CLASS audit's file
  ## coverage to this file for the first time and found 13 unmarked
  ## `raise (ref Symex*)` sites in the heap-deref/ref-variant-field
  ## machinery, deliberately left unconverted pending dedicated scoping.
  ## This slice adjudicates all 13:
  ##   - 7 CONVERTED to the in-band degrade idiom (`allocDegrade` +
  ##     `forkPathTainted`/a fresh `allocateSym` placeholder, matching the
  ##     established `seqElemAt`/`isUnsupported` idioms): `liftHeapValue`'s
  ##     unsupported-pointee-kind `else` (string/table/set/distinct read
  ##     values), the `itMultiVariant` field-deref/field-write declines (an
  ##     INLINE `ref`/`ptr`-to-multi-variant parameter — the classifier
  ##     wraps such a pointee in `itRef`/`itPtr` unchanged; only the
  ##     NAMED-alias and field-typed-ref paths exempt variant pointees from
  ##     heap routing, ADR-0022 sub-decision #1), and the four
  ##     `refSV.kind`-not-`svRef`/`svPtr` mismatches (general + arm-field,
  ##     read + write). CONFIRMED live by a dedicated RED/GREEN probe: a
  ##     `ref`-to-`string`-field SUT with the hazard on one branch and an
  ##     unconditional target on a SIBLING, hazard-free branch reported a
  ##     false `sxUnknown` pre-fix (the raw raise unwound through
  ##     `walkHeapArm`/`walk`/`walkBlock` to `runSymexImpl`'s top-level
  ##     catch, a WHOLE-RUN abort masking the sibling's true `sxSat`) and
  ##     the correct `sxSat` post-fix — the N31/ADR-0023 SND-3 silent-loss
  ##     class, same mechanism, newly found in this file.
  ##   - 6 RECLASSIFIED to `verified-unreachable` (left as raw raises, now
  ##     marked): the two "arm declared by no arm of the variant" sites
  ##     (`dField`/`dwField` are parser-resolved against the SUT's own real
  ##     field names before the scan runs; an undeclared field reference
  ##     does not compile), the two "else-only variant, no non-else arm"
  ##     sites (Nim's `case` syntax requires >= 1 `of` branch before an
  ##     optional `else`), and the two disc-kind `else` arms in `discEq`/
  ##     `discEqW` (`VariantAxis.vDiscTy` is always `itInt` by construction,
  ##     `types.nim`, and `liftHeapValue`'s `itInt` arm is width-exhaustive,
  ##     so a disc `SymVal` read through `heapSelect` can only ever be
  ##     `svBV8`/`16`/`32`/`64`).
  ## VERDICT-AFFECTING: the 7 conversions change a WHOLE-RUN abort (a
  ## `sxUnknown`/crash that could mask an unrelated sibling path) into a
  ## per-path/per-statement degrade (an honest `sxUnknown` ONLY when no
  ## other path succeeds) — a strictly MORE complete (never less sound)
  ## verdict for any SUT that reaches one of these sites alongside an
  ## independently-reachable target. 112->113.
  ##
  ## N46-followup (round-6 re-review), walker v112: R1's placeholder-decline
  ## discipline is extended to the equality/comparison machinery N46 (v111,
  ## below) converted to in-band degrades. N46's conversion of `eqBV`/`neBV`/
  ## `cmpBV`/`svLeafEq`/`iteSV`'s catch-all raw-raise sites to `allocDegrade`
  ## was correct on its own SND-3/ADR-0023 terms, but it treated an
  ## `isUnsupportedFieldPlaceholder`-flagged `svSeq` operand identically to a
  ## genuinely-unsupported (non-placeholder) kind — a generic
  ## `feUnsupportedOp`/"non-BV SymVal" degrade rather than the classified
  ## `seNestedSeqUnsupported` decline every OTHER placeholder access
  ## (S1/N1/iekSeqAdd) already gives. Root-caused via `R1-eq`
  ## (`tsymex_r6_r1_placeholder_totality.nim`), which regressed from
  ## `sxUnknown` to `sxRaised` at v111: the regression was NOT a soundness
  ## hole in the degrade itself (the fresh unconstrained bool it returns
  ## correctly taints the path `uncertain`, and the tainted path correctly
  ## never reports a false `sxSat`) — it was that a WHOLE-RUN-aborting raw
  ## raise (pre-v111) had been silently masking an unrelated, genuinely
  ## reachable `OverflowDefect` in the test SUT's own `n + 1` helper
  ## arithmetic. Once eqBV stopped raising (v111), the walk no longer
  ## aborted, so that pre-existing latent defect surfaced and WON the
  ## verdict over the (correctly) undecided target reachability — per E6,
  ## a reachable Defect always surfaces regardless of search target, and
  ## nothing at the comparison-guard level can suppress a defect finding
  ## recorded by an earlier, unrelated statement. Fixed at both ends: (1)
  ## `eqBV`/`neBV`/`cmpBV`/`svLeafEq`/`iteSV`'s `svSeq` arms now GUARD-BEFORE
  ## (B7r2 precedent) — an `isUnsupportedFieldPlaceholder` operand routes
  ## through `declinePlaceholderInLower`/`placeholderReadDeclineMsg` for a
  ## classified `seNestedSeqUnsupported` decline, matching S1/N1's own
  ## message quality, BEFORE ever reaching the generic non-placeholder
  ## catch-all; (2) the test SUT's own accidental, test-irrelevant integer
  ## overflow was closed by bounding its `n` parameter to `range[0 .. 1000]`
  ## (mirroring this same file's own `sutUntouchedUnsat` precedent), so the
  ## test again exercises ONLY the placeholder-equality decline it names.
  ## `refEq`/`retBindEq`/`lowerCmp`'s bool-ordering arm were audited for the
  ## same hazard and found NOT applicable: `isUnsupportedFieldPlaceholder`
  ## is an `svSeq`-only field (never set on `svRef`/`svPtr`/`svBool`), and
  ## `retBindEq`'s `svSeq` arm already carried the placeholder guard before
  ## this slice. VERDICT-AFFECTING (message/classification only for the
  ## guarded sites — no new false sat/unsat; the taint/soundness properties
  ## `allocDegrade` already provides are unchanged). 111->112.
  ##
  ## N46 (round-6 re-review), walker v111: the raw-raise-in-lower CLASS audit
  ## (`tests/tsymex_r6_n36_raise_class_audit.nim`) was widened to also scan
  ## for bare `raise newException(<AnyExceptionType>, ...)` (not just `raise
  ## (ref Symex*)`) across `runtime.nim`/`runtime_strings.nim`/
  ## `runtime_heap.nim` (the last of which the audit never scanned at all
  ## before this slice). Of the 81 bare `raise newException(` sites the
  ## widened scan found, 15 were confirmed category-(a) LIVE hazards
  ## (walk-reachable from a plausible user SUT shape, no local catch) and
  ## converted to the in-band degrade idiom this slice:
  ##   - `iteSV` (3): the `svUninterpRef`/composite (`svString`/`svSeq`/
  ##     `svTable`/`svSet`/`svVariant`/`svMultiVariant`)/`svClosure` merge
  ##     arms -- reached via the symbolic array-index ite-fold
  ##     (`isIndex`/`iekIndex`) over an `array[N, T]` of one of these element
  ##     kinds. One operand now stands in as the degraded value.
  ##   - `cmpBV`/`eqBV`/`neBV` (3): the non-BV-kind else arms, reached
  ##     unguarded from `lowerCmp`'s catch-all dispatch for any operand kind
  ##     not already peeled off (ordinary Nim structural `==`/`!=`/`<` on
  ##     tuples/objects/seqs). A fresh unconstrained bool stands in.
  ##   - `refEq` (1): the ordering-op (`</<=/>/>=`) mismatch arm on ref/ptr
  ##     operands.
  ##   - `lowerCmp`'s bool-ordering else (1): `flag1 < flag2` (Nim defines
  ##     bool ordering). RFC-0005 S8cb modelled the order.
  ##   - `svLeafEq` (1): a composite (seq/table/set/variant/ref/etc.)
  ##     closure-environment field reached via `closureEq`'s structural
  ##     comparison.
  ##   - `retBindEq` (2): a genuine (non-placeholder) `svSeq` return, and the
  ##     final composite-kind else (array/table/set/multi-variant/ref/ptr/
  ##     distinct return types) -- both now bind `mkBool(true)` (a sound
  ##     vacuous binding), mirroring the SAME placeholder idiom the
  ##     `isUnsupportedFieldPlaceholder` branch immediately above already
  ##     uses.
  ##   - `iekTableSet` (1): an unsupported `Table[string, V]` value type on
  ##     write -- returns the receiver unchanged (inert no-op write).
  ##   - `iekSeqDel`/`iekSeqInsert`/`iekSeqPop` (1 combined arm): zero prior
  ##     implementation -- now lowers and returns the receiver unchanged.
  ##   - `iekContains` (1): the final else (`x in mySeq`/`myArray`/`myString`)
  ##     -- mirrors the `svSet` arm's own degrade idiom two cases above.
  ##   - `iekBorrowOp` (1): an unsupported `{.borrow.}` base operator (e.g.
  ##     bitwise ops on a `distinct int`) -- returns the ejected base value
  ##     unchanged.
  ##   - `seqElemAt` (1): a genuine read-side/write-side asymmetry --
  ##     `storeSeqElem` (the write side) handles `itRef`/`itPtr` elements,
  ##     `seqElemAt` (the read side) did not, even though `isBackedSeqElemTy`
  ##     (the shared guard both sides' callers use) considers them backed.
  ##     Degrades to a fresh placeholder of the receiver's own element type
  ##     pending a proper read-side implementation.
  ##   - `applyClosureGround`'s unguarded `defaultZero` fallback call (not a
  ##     `raise newException(` site itself, but the ONE of `defaultZero`'s
  ##     four call sites that did not wrap it in try/except, reachable for a
  ##     closure/HOF lambda returning an unsupported composite type):
  ##     replaced the `defaultZero` call with `allocateSym`, proven TOTAL
  ##     (never raises) for any classifiable type since N40 -- no try/except
  ##     needed at all.
  ## Every remaining bare `raise newException(` site is tagged
  ## `category-c: <reason>` (documented/provable invariant) or `category-d:
  ## <reason>` (uncertain, LEDGERED) in the audit file itself -- see that
  ## file's own doc comment for the full breakdown (75 category-c, 6
  ## category-d). Separately, widening the audit's FILE COVERAGE to include
  ## `runtime_heap.nim` (never scanned before this slice, despite being
  ## `include`d into `runtime.nim` and walk-reachable via `walkHeapArm`)
  ## surfaced 13 pre-existing, unmarked `raise (ref Symex...)` sites in its
  ## heap-deref/ref-variant-field machinery -- marked `LEDGERED-LIVE`
  ## (plausibly live, NOT converted this slice; a careful conversion needs
  ## its own dedicated scoping) rather than forced through a rushed
  ## conversion. VERDICT-AFFECTING: the 15 conversions above change which
  ## paths degrade to `sxUnknown` (with a classified `SymexErrorInfo`)
  ## instead of the walk silently losing the raise and computing a verdict
  ## from a corrupted exploration (the ADR-0023/SND-3 hazard class) -- for
  ## SUT shapes that reach one of these 15 sites, a previously-possible false
  ## `sxUnsat`/`sxSat` now correctly reports `sxUnknown`. 110->111.
  ##
  ## Round-6 re-test round (diagnosis follow-up to N47), walker v110:
  ## N47 (v109, below) converted `iekSeqAdd`'s two raw raises into in-band
  ## `allocateSym`-based degrades, but the degraded receiver REBOUND `data`
  ## to a placeholder that was indistinguishable, downstream, from a
  ## genuinely-unbacked-element-type placeholder (e.g. `seq[(string,string)]`)
  ## -- a BENIGN read of the SAME receiver after the degrade (`data.len`,
  ## `data[0]`) fell into the R1 chokepoint (`iekSeqLen`/`isIndex`) and
  ## fabricated a NEW, misclassified `seNestedSeqUnsupported` ("nested seq
  ## element type is not supported") error, even though the receiver's
  ## element type IS backed in general -- only THIS ONE mutation's
  ## implementation declined. The cascade could bury (or, across multiple
  ## explored paths, outright displace) the original, honestly-classified
  ## `weInternalWalkerFault` width/elem/kind-mismatch decline.
  ##
  ## Fix: `tUnsupportedFieldSeq` (types.nim) now threads a `kind:
  ## SymexErrorKind` alongside its existing `reason` string (default
  ## `seNestedSeqUnsupported`, unchanged for every pre-existing
  ## declared-field-type-gap caller); `iekSeqAdd`'s three placeholder sites
  ## (kind-mismatch, unsupported-width, unsupported-elem) pass
  ## `weInternalWalkerFault` explicitly. Both are mirrored onto the runtime
  ## `SymVal` (`seqUnsupportedFieldReason`/`seqUnsupportedFieldKind`,
  ## runtime.nim) so `placeholderReadDeclineMsg`/`declinePlaceholderInLower`
  ## and `isIndex`'s walk-time arm can report the ORIGINAL decline's own
  ## reason and kind for a downstream read, instead of fabricating the
  ## generic (and here FALSE) nested-seq-unsupported claim. A bare-value
  ## placeholder (no `tUnsupportedFieldSeq` reason to carry) is completely
  ## unaffected -- it still reports the legacy generic message/kind.
  ##
  ## VERDICT-AFFECTING: a downstream read of an `iekSeqAdd`-degraded
  ## receiver now surfaces `weInternalWalkerFault` (referencing the add
  ## decline) instead of a fabricated `seNestedSeqUnsupported`; the
  ## drain-time message dedup (`loweringDegradeErrors`) also collapses
  ## repeated downstream reads of the same tainted receiver across the
  ## explored paths into far fewer distinct entries. 109->110.
  ##
  ## Round-6 re-test round, N47 (walker v109): two `iekSeqAdd` value
  ## declines (unsupported width, unsupported elem kind -- `runtime.nim`)
  ## converted from raw `raise newException(ValueError, ...)` to N36's
  ## in-band `allocateSym`-based degrade idiom -- these two raw raises sat
  ## OUTSIDE N36's (walker v101) own audit tool scope (it greps only for
  ## `raise (ref Symex*)`, never a bare `ValueError`), but shared the EXACT
  ## SAME C-backend goto-exception hazard (ADR-0023/SND-3) that audit closed
  ## elsewhere: an unrelated try/except N36 added inside the SAME
  ## recursively-invoked `walk` proc (`isVariantReassign`'s `defaultZero`
  ## guard) was, by itself, sufficient to flip the `iekSeqAdd` width raise
  ## from benign to LIVE -- confirmed by bisecting `tsymex_r6_r4_collector_
  ## scoping.nim`'s R4-W2b pin to c50b50f (N36) and then, empirically,
  ## by reverting each of N36's runtime.nim hunks one at a time on top of
  ## HEAD until isolating that exact hunk as sufficient to restore the pin
  ## green with NO OTHER change. Pre-fix, R4-W2b's two-hop var-aliased-
  ## mutation shape silently lost the width decline and fell back to
  ## exhausting the enclosing scan loop's k-unroll budget (`beBudgetExhausted`)
  ## instead -- same `sxUnknown` status, but the SPECIFIC classified decline
  ## proving the receiver stayed array-modeled (not string-backed) never
  ## fired. VERDICT-AFFECTING: a `.add` mutation of a non-width-64 int (or
  ## other unsupported elem kind) seq reached from inside a nested
  ## `walkBlock` frame now reliably reaches the classified
  ## `weInternalWalkerFault` decline instead of nondeterministically
  ## falling back to a budget-exhaustion decline (or, in principle, being
  ## lost entirely on a deeper nesting shape). 108->109.
  ##
  ## Round-6 re-test round, N48 (same v109 -- no further bump): closes the
  ## matching `allocateSym` itTable value-type gap N43-H2 pinned as a
  ## KNOWN-DISPARITY -- the `of itInt:` arm (runtime.nim ~2210)
  ## unconditionally `doAssert`ed `width == 64 and signed`, a live
  ## AssertionDefect escape from N40's (walker v104) `allocDegrade`
  ## totality chokepoint for a `Table[string, int32]` (or any other
  ## non-canonical-width/unsigned int) value type, caught only generically
  ## as `weInternalWalkerFault` instead of the classified
  ## `seUnsupportedTableValType` `unallocatableFieldIssue` already promised
  ## for that exact shape. Folded the width/signedness check into the
  ## `itInt` guard itself (mirroring the key-type and `itSet` arms, which
  ## already combine kind+shape into one condition) so every unsupported
  ## table value type reaches the SAME `allocDegrade` idiom. Sibling audit
  ## of the same arm family (itTable key dispatch, itSet elem dispatch)
  ## found no other surviving `doAssert`/raw-raise on a type property the
  ## predicate flags -- both already combine their guard correctly. Two
  ## other raw raises nearby (`itUninterp`'s cluster-E sentinel,
  ## `itMultiVariant`'s disc-kind sentinel) are genuine walker-invariant
  ## Defect-class checks, not unmodeled SUT constructs, and are already
  ## documented as deliberately out of the raw-raise-in-lower class's scope.
  ## VERDICT-AFFECTING: a `Table[string, V]`-typed field/param with `V` an
  ## unsupported (non-int64) numeric width now reaches the classified
  ## `seUnsupportedTableValType` decline instead of the generic
  ## `weInternalWalkerFault` catch-all.
  ##
  ## Round-6 lows slice (fix round 10, walker v108): four Low-severity
  ## decline-quality findings. N15: a field-sourced placeholder consumed
  ## through INDEXING (or the call-form slice) built a real `isIndex`/
  ## `mkSeqSlice` walk-time node over the fake empty-seq stand-in
  ## `declineUnsupportedFieldRead` already returned, crashing
  ## `lowerLeafInExpr`'s side-effect-free-container assertion
  ## (`weInternalWalkerFault`) instead of the `seNestedSeqUnsupported` kind
  ## every other placeholder-consuming form (`.len`) reports; `dsl_parser.nim`
  ## now detects the receiver's already-recorded decline and stops before
  ## building that node. N30: `symValFromRawAst` (`runtime.nim`) had no
  ## `itString` arm for a closure RETURN type, raising an untagged
  ## `ValueError` that escaped `applyClosureGround` uncaught
  ## (`weInternalWalkerFault`); now caught and classified (`feUnsupportedOp`,
  ## matching N16's own decline style), falling back to
  ## `defaultZero(cb.retTy, ...)`. N41: `rawAnyAstOf` (`runtime.nim`) had no
  ## `svTable`/`svSet` arms — a compound value has no single-leaf Z3 sort, so
  ## `sortOfTuple` (lambda param/return sort derivation) and `heapValueSort`
  ## (`runtime_heap.nim`, heap-deref value-sort derivation) both crashed
  ## uncaught to the top-level catch-all, a WHOLE-RUN `weInternalWalkerFault`
  ## masking the itTable/itSet family (N40's own family 4/5 finding,
  ## `tsymex_r6_n40_alloc_totality.nim`, flagged this status-only); now calls
  ## `allocDegrade` (N40's own chokepoint, new kind
  ## `seUnsupportedCompoundSortLeaf`) and returns a safe BV64-zero filler ast
  ## instead of raising — the N42 taint drain (walker v105) already routes
  ## this same chokepoint's taint into per-path `uncertain`, so unmasking the
  ## specific kind never lets a tainted path report `sxSat` (soundness
  ## pinned alongside the kind change, `tests/tsymex_r6_lows_declines.nim`).
  ## N12 is message-rendering only (no IR-vocabulary leak in user-facing
  ## decline text) — no walker-behavior change, but bumped in lockstep since
  ## this is one combined slice. Verdict-affecting for N15/N30/N41 (a
  ## previously-crashing shape now reports its correct classified decline
  ## kind instead of the generic internal-fault one). 107->108.
  ## Round-6 lows slice (fix round 9, walker v107): N34/N38, a shared
  ## lone-statement mis-parse in `parseStmtInner`'s block arm
  ## (`dsl_parser.nim`). The combined `nnkStmtList, nnkStmtListExpr,
  ## nnkBlockStmt` arm assumed a block's body node was always
  ## `nnkStmtList`-shaped and iterated its CHILDREN; the typed AST does not
  ## always wrap a single-statement block body that way, so a lone
  ## statement's own children (e.g. an `nnkAsgn`'s LHS/RHS) were walked as
  ## bogus sibling top-level statements, each landing the
  ## unrecognised-node-kind catch-all (`mkUnsupported`) -- a consistent
  ## mis-parse/decline to a spurious, unclassified `sxUnknown` for every
  ## one-statement `block:` body (N34), including a block-wrapped
  ## case-object discriminator reassignment on a fully-backed arm (N38).
  ## Fixed by itemizing block/stmt-list bodies through a shared
  ## `stmtListItems` helper. Verdict-affecting: a single-statement `block:`
  ## body now gets its genuine sxSat/sxUnsat verdict instead of an
  ## unclassified decline. 106->107.
  ## Round-6 lows slice (fix round 8, walker v106) carries it forward again,
  ## 105->106: five Low-severity review findings in the collector/recognizer
  ## family, `dsl_parser.nim` (plus one `runtime.nim` companion). N11: the
  ## cross-proc collector CYCLE GUARDS (`collectStringBackedByteSeqParamsImpl`/
  ## `collectIntOffsetParamsImpl`'s `visiting` parameter) were keyed by BARE
  ## PROC NAME even though the collectors themselves were already migrated to
  ## symbol identity in R4 -- two overloads sharing a name collided on one
  ## shared guard entry, silently under-classifying (degrade-only, never
  ## unsound) whichever overload's call the guard skipped. N17:
  ## `collectIntOffsetLiteralLocals` gained the one-level call-boundary trace
  ## its param sibling already had -- a literal-seeded local passed as an
  ## argument to a callee whose own formal is offset-traced now gets marked
  ## too, closing a missed-svInt-promotion gap one call hop further out than
  ## the collector previously reached. N23: `collectIntOffsetParamsImpl`'s
  ## own `walkCalls` resolved callees via raw `getImpl` + an inline
  ## `symKind in {nskProc, nskFunc}` gate -- the exact pre-N2 pattern the
  ## permanent N2 audit bans -- now routed through the shared audited
  ## `resolveRoutineImpl` core, like every other post-R4 call-boundary trace
  ## in this file. N25: `scanShapeReceiverMutated`'s mutation-veto matched a
  ## var-mode call argument by bare `strVal` instead of true symbol identity
  ## -- a nested-scope shadow sharing the real formal's name could wrongly
  ## veto that formal's string-backed classification (false-positive-only:
  ## an over-cautious decline that falls back to the pre-existing sound
  ## k-unroll path, never a wrong verdict) -- now `sameSym`-based, consuming
  ## the formal's own `nnkSym` node instead of its printed name. N3
  ## (defensive hardening, no live repro): `retBindEq` (`runtime.nim`) gained
  ## a `reconcileInt` bridge at its own top, mirroring `lowerArith`/
  ## `lowerCmp`'s established idiom (its tuple/variant arms already did this
  ## per-field), and its bare kind-mismatch `doAssert` was converted to a
  ## classified `raise newException(ValueError, ...)` decline consistent with
  ## its neighboring arms -- proven unreachable in valid Nim today (the
  ## scan-offset counter feeding a bare-scalar return is always int-typed and
  ## the collectors that trace it never introduce a representation mismatch
  ## on their own), added purely for symmetry and future-proofing.
  ## VERDICT-AFFECTING for N11/N17/N25 (classification changes can flip a
  ## missed `sxUnknown` degrade to a genuine closed-form proof); N23/N3 are
  ## hardening only, no observable behavior change for any currently-valid
  ## Nim program.
  ##
  ## N42 (round-6 fix round 7, walker v105) carries it forward again,
  ## 104->105: N40 made `allocateSym` TOTAL (no more raw raises), but
  ## totality alone is not per-path SOUND -- `allocDegrade`'s two sinks
  ## (`loweringDegradeErrors`/`loweringDidDegrade`, drained into a caller's
  ## `Path.uncertain` ONLY by that caller's own subsequent `lower()`/
  ## `lowerInExpr` call; and the immediate global `w.sawUnknown` sync) never
  ## by themselves taint the PATH whose OWN allocation degraded. Verdict
  ## assembly (`runSymexImpl`, ADR-0012 D2, ~line 10498) lets a winning
  ## `sxSat` in `w.found` beat `w.sawUnknown` -- correct when the degrade
  ## happened on a DIFFERENT, disjoint path, but unsound for a path that
  ## reaches a target/assert without ever having its OWN mid-flight degrade
  ## converted into `Path.uncertain`. The heap-deref READ arm (`isDeref`,
  ## `runtime_heap.nim`) had exactly this gap: it calls `mkHeapArrayVar` ->
  ## `heapValueSort` -> `allocateSym` (a throwaway prototype allocation, used
  ## only to read the pointee's value SORT) to materialise the per-path heap
  ## array, then proceeds straight to `heapSelect` + `forkPath` (implicit
  ## taint-propagate, never introduces new taint) -- with NO drain in
  ## between. All THREE `mkHeapArrayVar` call sites inside `isDeref` (the
  ## bare/plain-field path, the variant disc-heap path, the variant
  ## arm-field path) now call `drainPendingLowerEffects` immediately after
  ## materialising the array (fresh or cache-hit), folding any pending
  ## degrade into the reading path's own `uncertain = true` before the value
  ## is ever used -- the SAME "seed(implicit)/lower(implicit)/drain" shape
  ## `lowerInExpr` already uses for every OTHER walk-time consumer, applied
  ## here for the first time to a call site that bypasses `lower()`
  ## entirely. A SECOND, independent instance of the identical shape was
  ## found and fixed in `isDerefWrite`'s variant ARM-FIELD write sub-arm:
  ## its own `armHeap` `mkHeapArrayVar` calls happen AFTER the RHS value's
  ## `lowerInExpr` (which already drained once, for the RHS's OWN degrade
  ## surface) -- an arm-field type degrade discovered only while building
  ## the STORE target was left undrained past `survivors.add`; now drained
  ## again immediately before that add. The disc-heap materialisation on
  ## both the read and write arm-field paths also gained a defensive drain
  ## for call-site-audit completeness (a variant discriminant type is always
  ## a primitive ordinal by construction, so this never actually fires
  ## today -- kept so no `mkHeapArrayVar` call site on this cluster is left
  ## unaudited).
  ##
  ## COMPANION FIX, required to make the above reachable at all rather than
  ## pre-empted: `liftHeapValue` (`runtime_heap.nim`, lifts a heap `select`'s
  ## raw ast back into a `SymVal`) had NO `itUninterp` arm -- ANY heap-deref
  ## read of a field/pointee whose type is the ownership/unsupported-param/
  ## unsupported-witness placeholder family crashed with an uncaught
  ## `SymexRefUnresolvedError` immediately after `heapSelect`, one call past
  ## `mkHeapArrayVar`'s own successful (non-raising) degrade. This crash was
  ## ACCIDENTALLY masking exactly the gap this slice closes (a crash aborts
  ## the whole walk -> top-level catch -> `sxUnknown`, so no per-path taint
  ## was ever needed to stay sound for this specific kind) -- added the arm
  ## (mirrors `itBool`'s own lift, since `allocateSym`'s ownership-degrade
  ## arm always allocates the placeholder VALUE as `svBool`) so the READ
  ## path taint fix has an actual effect for this kind instead of being
  ## permanently pre-empted by an unrelated crash. `itTable`/`itSet`
  ## deliberately UNTOUCHED this slice (N41, `rawAnyAstOf` has no
  ## `svTable`/`svSet` arm, crashes one call earlier inside `heapValueSort`
  ## itself, before `mkHeapArrayVar` even returns) -- masked-sound exactly
  ## as before, per the RFC's own explicit taint-only / N41-stays-open
  ## decision; fixing N41 without ALSO shipping this taint fix would have
  ## REGRESSED soundness (confirmed by isolated probe: `liftHeapValue`'s
  ## `itUninterp` arm alone, without the drain, is a live crash-removal that
  ## un-masks the pre-existing gap -- shipping both together is load-bearing).
  ##
  ## EMPIRICAL NOTE: no black-box SUT construction (opaque-call-sourced ref,
  ## `new`-constructed ref, top-level ref PARAM, two-hop ref-chain PARAM --
  ## roughly a dozen shapes tried) reproduces an OBSERVABLE false `sxSat`
  ## for this gap in the current tree: `{.symexOpaque.}` calls and `new T`
  ## (when `T` has an unclean-zero field) already unconditionally taint
  ## their own call/allocation site for unrelated, pre-existing reasons; a
  ## top-level PARAM whose pointee has an unallocatable field is independently
  ## caught by CR-2c's witness-demotion (`itTable`/`itSet`) or crashes
  ## `emitTyAndReader` at macro-expansion time (`itUninterp`) before
  ## `symexFind` ever runs; and in every reachable two-hop-chain shape tried,
  ## the very next `lower()`-calling statement that consumes the dereffed
  ## value (a `discard`'s own `isLet` binding, an `if` condition) happens to
  ## drain the still-pending degrade onto the SAME unforked path before any
  ## target is reached -- sound by COINCIDENCE, not by construction, exactly
  ## the "misattributed... or lost entirely" hazard `allocDegrade`'s own doc
  ## comment (`runtime.nim`) warns sink (a) carries for any caller that never
  ## drains it directly. Direct runtime instrumentation (added temporarily,
  ## confirmed, then removed) verified the mechanism gap precisely:
  ## `loweringDidDegrade` flips `true` during `isDeref`'s heap-array
  ## materialisation and `child.uncertain` stays `false` immediately after,
  ## for every shape tried -- this fix closes that window unconditionally,
  ## as defense-in-depth against ANY future change (an optimisation eliding
  ## a redundant `discard`/`let`, a new consuming-statement shape) removing
  ## the accidental drain and turning the LATENT gap into a live one, the
  ## same "fix even though today's observable behaviour already degrades via
  ## some blunter mechanism" pattern N36-N40 each established in turn.
  ## `renderAsChoicesVersion` does NOT bump (stays "11") -- no NEW witness
  ## shape is ever solved-for or rendered; a tainted path only ever produces
  ## `sxUnknown`, never a witness.
  ##
  ## N40 (round-6 fix round 6, walker v104) carries it forward again,
  ## 103->104: `allocateSym` (`runtime.nim`) is now TOTAL for every
  ## classifiable input -- the raw-raise-in-lower CLASS's LAST five sites
  ## (`itUninterp` x3, `itTable`, `itSet` -- N36/N37/N39's "category-2"
  ## markers) no longer raise at all, at any call site, walk-time or
  ## otherwise; every classified-decline arm now calls the new `allocDegrade`
  ## helper (in-band, writes BOTH `loweringDegradeErrors`/`loweringDidDegrade`
  ## AND `currentWalkCtxPtr[].sawUnknown` directly and unconditionally) and
  ## returns a fresh, type-plausible placeholder instead of unwinding. Three
  ## successive per-caller-guarding slices (N36/N37/N39) each found a FURTHER
  ## unguarded caller; N40 retires that strategy and fixes totality at the
  ## allocator itself, the one place that can guarantee it for all ~70 call
  ## sites at once (see `allocDegrade`'s own doc comment, `runtime.nim`, for
  ## the full sink-choice design writeup).
  ##
  ## Also closes a FALSE NEGATIVE `unallocatableFieldIssue` (`types.nim`)
  ## carried since N39: a non-string-key `Table[int, string]` (ordinary,
  ## unrestricted Nim syntax) was not flagged, even though `allocateSym`'s
  ## `itTable` arm could not back it (previously an UNTAGGED
  ## `raise newException(ValueError, ...)` crash — not even a classified
  ## carrier). New `seUnsupportedTableKeyType` kind, distinct from the
  ## pre-existing `seUnsupportedTableValType` sibling.
  ##
  ## The pre-walk PARAMETER-entry boundary (`runSymexImpl`) keeps its
  ## pre-N40 WHOLE-RUN raise semantics BY DESIGN: a new pre-check
  ## (`unallocatableFieldIssue` over every top-level param type, before any
  ## walk state exists) raises the SAME classified carrier, `kind`, and
  ## message text `allocateSym` itself used to raise for the identical
  ## shape (`raiseParamAllocIssue`, `runtime.nim`) — every pre-N40 pin on a
  ## param-level classified decline is unaffected.
  ##
  ## Newly-found unguarded walk-time `allocateSym` callers this slice's
  ## totality fix covers WITHOUT any per-caller change (the whole point of
  ## fixing this at the allocator): `runtime_heap.nim`'s heap-deref-read
  ## (`heapValueSort`) and heap-deref-write (`derefWriteProto` x2) prototype
  ## allocations; `runtime_closures.nim`'s lambda param/return sort
  ## allocation (`paramSorts`/`buildClosure`); `freshRetSym`'s five
  ## call-return sites; `lowerHofCall`'s fold-accumulator decline. Confirmed
  ## via TDD (`tests/tsymex_r6_n40_alloc_totality.nim`): the N39-gap
  ## Table-arm-field shape reaches an honest, SPECIFIC `sxUnknown`
  ## (`seUnsupportedTableKeyType`) via N39's own existing guards, now that
  ## the predicate fix closes their false negative. A block-nested heap-deref
  ## READ/WRITE through an unallocatable field type PRE-N40 produced a WRONG
  ## verdict (still `sxUnknown`, but MISATTRIBUTED to an unrelated
  ## `beBudgetExhausted` loop-unwind finding — the raw raise's classified
  ## content was silently discarded under the nesting, not merely uncaught);
  ## POST-N40 it carries the correct, specific `seUnsupportedTableKeyType`.
  ## `lowerHofCall`'s fold-accumulator and `freshRetSym`'s call-return sites
  ## are covered structurally by the SAME `allocateSym` change (no dedicated
  ## per-site pin — the mechanism argument N36/N37/N39 already established
  ## for un-independently-pinnable sites applies). FLAGGED (found, NOT
  ## fixed, out of this slice's scope): a closure PARAM/RETURN type that is
  ## itself compound (`Table`/`Set`/`Seq`/`Variant`) still crashes downstream
  ## in `sortOfTuple`/`rawAnyAstOf` (no arm for any compound `sv*` kind,
  ## valid OR unsupported — a closure with a perfectly VALID
  ## `Table[string, int]` param hits the identical crash) — caught by the
  ## top-level net (`weInternalWalkerFault` -> `sxUnknown`, Invariant 3
  ## intact) but not with N40's own specific kind; N40 does not itself
  ## unlock this family. See the test file's own family-4/5 comment for the
  ## full writeup; a follow-up slice extending `sortOfTuple`/`rawAnyAstOf`
  ## to compound leaves is the natural next step.
  ##
  ## `isVariantConstructSym`/`lowerVariantLit`'s own N39 per-caller guards
  ## are KEPT (not retired) as fast-paths with their own nicer, more
  ## specific messages ("variant constructor field allocation unmodeled —
  ## ...") — they short-circuit BEFORE the (now-redundant, since
  ## `allocateSym` itself is total) fork/allocation loop, which is strictly
  ## cheaper than letting the total allocator run to completion on every
  ## fork just to discover the same degrade. Both guards benefit from this
  ## slice's `unallocatableFieldIssue` predicate fix automatically (the
  ## Table-key-type gap they shared with the allocator is now closed for
  ## them too, with no code change at either guard site).
  ##
  ## `renderAsChoicesVersion` does NOT bump (stays "11") — a degraded
  ## fork/allocation always demotes to `sxUnknown`; the placeholder value is
  ## never solved-for or rendered, the same precedent N39/SND-3's own
  ## landing established.
  ##
  ## N39 (round-6 fix round 5, closing a mis-scoped safety certification in
  ## the raw-raise CLASS) carries it forward again, 102->103. N36's own
  ## `category-2` marker on `allocateSym`'s five itUninterp/itTable/itSet
  ## raise sites (runtime.nim :1680/:1694/:1721/:2005/:2019) claimed they
  ## are "reached only during pre-walk parameter allocation, zero
  ## intervening `walkBlock` frames" — TRUE for every PARAMETER-allocation
  ## caller (matches ADR-0023's own explicit carve-out for these five
  ## sites), but FALSE for two WALK-TIME callers the original N36 spot-
  ## check missed entirely: `isVariantConstructSym` (fork-per-tag symbolic-
  ## discriminant variant CONSTRUCTION — allocates EVERY declared arm's
  ## fields in EVERY fork, unconditionally) and `lowerVariantLit` (variant
  ## LITERAL construction — allocates every INACTIVE arm's fields fresh).
  ## `classifyFieldType` (dsl_typebridge.nim) legitimately classifies a
  ## variant ARM field as one of these five unsupported shapes (e.g. a
  ## `Table[string, string]`/`HashSet[string]` arm field) —
  ## `scopedDeclineFieldTy`'s Bug #2 scoped decline only special-cases
  ## `itSeq`, so nothing intercepts these five kinds before they reach the
  ## arm's `fieldTypes`.
  ##
  ## Empirically probed BOTH routes this slice (stash method): a symbolic-
  ## discriminant construction (`isVariantConstructSym`) reaching an
  ## unsupported arm-field type CONFIRMED the exact C-backend goto-exception
  ## hazard ADR-0023/SND-3 exists to ban — block-nested, PRE-FIX `sxUnsat`
  ## with ZERO errors (WRONG, silently lost) vs. the SAME shape unblocked,
  ## honest `sxUnknown` — for BOTH the `itTable` and `itSet` unsupported
  ## shapes. A variant LITERAL reaching the identical unsupported type on an
  ## INACTIVE arm (`lowerVariantLit`) was probed across eight distinct
  ## nesting shapes (bare block, `for`, `while`, nested blocks, the
  ## statement-after-the-loop shape, and — matching ADR-0023's own tracer-
  ## bullet structure — embedded directly in a `while` GUARD expression) and
  ## never reproduced the loss; every shape already yielded honest
  ## `sxUnknown`. Both call sites were nonetheless GUARDED (the unguarded
  ## raw-raise reachability was a certification error either way, per the
  ## class description's own framing) via GUARD-BEFORE-CALL: a new
  ## `unallocatableFieldIssue` (types.nim) mirrors `allocateSym`'s dispatch
  ## kind-for-kind (like `allocCostOf`'s own precedent) to predict, WITHOUT
  ## calling `allocateSym`, whether a field type would raise — recursing
  ## through every composite kind `allocateSym` itself recurses through, so
  ## an arbitrarily-nested unsupported leaf (e.g.
  ## `array[3, Table[string, string]]`) is caught too, not just a bare
  ## top-level field. `isVariantConstructSym` degrades the whole
  ## construction via its own existing `w.sawUnknown`/`walkDegradeErrors`/
  ## `forkPathTainted` idiom (hoisted above the fork loops, alongside its
  ## two existing budget checks — every fork allocates every arm regardless
  ## of tag, so a per-tag distinction is not available anyway).
  ## `lowerVariantLit` degrades via the `loweringDegradeErrors`/
  ## `loweringDidDegrade` sink ADR-0023 established for exactly this
  ## "`lower()`-reachable, no `Path`/`WalkCtx` in scope" shape, substituting
  ## a bare fresh `svBool` for the declined field (sound: an inactive arm's
  ## field is reachable ONLY through `isVariantField`'s out-of-arm
  ## `FieldDefect` fork, so no live SAT path ever reads its value or kind —
  ## the same tolerance `tyOf`'s own "diagnostics only" svVariant arm
  ## already relies on).
  ##
  ## Bumped because `isVariantConstructSym`'s conversion is a genuine
  ## verdict-surface change (a false `sxUnsat` under block nesting -> honest
  ## `sxUnknown`), empirically confirmed via the stash method — the same
  ## bar N36/N37 set. `lowerVariantLit`'s conversion is a certification-
  ## accuracy / hardening fix applied by the class-description mechanism
  ## argument (N36/N37 precedent for un-independently-pinnable sites): the
  ## raw raise was never observed lost in any probed shape, so this half is
  ## not itself an isolable RED->GREEN flip, but ships in the SAME slice
  ## and commit as the confirmed half. `renderAsChoicesVersion` does NOT
  ## bump (stays "11") — a degraded fork/lowering always demotes to
  ## `sxUnknown`, the fresh degrade symbol is never solved-for or rendered,
  ## same precedent SND-3's own original landing established.
  ##
  ## N37 (round-6 fix round 4, adjudication slice) carries it forward again,
  ## 101->102: closes the LAST enumerated residue of the raw-raise-in-lower
  ## CLASS N36 left as `known-open` backlog, plus one caller N36 didn't
  ## enumerate. Adjudicated per site: `iekSeqSlice`'s two raw declines
  ## (base-kind mismatch, CR-17-style bound mismatch) and `isRaise`'s bare-
  ## reraise-with-nothing-to-reraise decline (a WALK-level site, not a
  ## lowering-level one — generalizing the class beyond `lower()`) were all
  ## CONFIRMED REACHABLE from valid DSL surface and empirically CONFIRMED
  ## (stash method) to produce a FALSE `sxUnsat` with ZERO errors when the
  ## raise fires inside a nested `walkBlock` frame, vs. an honest classified
  ## `sxUnknown` for the identical shape without the nesting — the same
  ## silent-loss hazard N36 closed elsewhere, now generalized to a
  ## walk-level (not merely lowering-level) site for the first time. All
  ## three converted to the established in-band degrade idiom
  ## (`loweringDegradeErrors`/`loweringDidDegrade` for the two lowering-level
  ## `iekSeqSlice` sites; `w.walkDegradeErrors`/`w.sawUnknown` for the
  ## walk-level `isRaise` site, mirroring `isVariantReassign`/`isIndex`'s own
  ## N36 conversions). `lowerHofCall`'s inline `map`/`filter` calling
  ## `allocateSeqDataRaw` unguarded was likewise CONFIRMED reachable (N36's
  ## own doc note already established this) and, empirically, its raw-raise
  ## effects were CORRUPTED rather than cleanly lost — a spurious `ekZ3Error`
  ## surfaced instead of the correct `seNestedSeqUnsupported` classification.
  ## A THIRD, previously-unenumerated unguarded caller of the same raise was
  ## found (`lowerSeqLit`'s non-empty-literal branch). All three were fixed
  ## by GUARDING with `isBackedSeqElemTy` before ever calling the unsafe
  ## function (mirroring `allocateSym`/`defaultZero`'s own itSeq-arm
  ## discipline) rather than catching after the raise — every caller of
  ## `allocateSeqDataRaw` in this file now guards first, so ITS OWN raw raise
  ## is VERIFIED UNREACHABLE (upgraded from N36's `known-open`, kept as a
  ## defensive backstop). `iekSeqLen`'s unsupported-receiver-kind decline was
  ## adjudicated VERIFIED UNREACHABLE (not converted): the parser only ever
  ## emits an `iekSeqLen` node for an `itSeq`/`itTable`/`itSet`-classified
  ## receiver, and the one cross-representation mismatch reachable at a
  ## walk-time (a call-boundary string-backed `seq[byte]` argument bound
  ## into a non-string-backed callee param) already lands on the `svString`
  ## arm immediately above it, empirically confirmed this slice via the same
  ## call-boundary construction used for `iekSeqSlice`. Bumped because three
  ## of the five audit-marked sites, plus the HOF/seq-literal bypass, are
  ## genuine verdict-surface fixes (false `sxUnsat` -> honest `sxUnknown` /
  ## correctly-classified `sxUnknown`), not mere marker bookkeeping.
  ##
  ## N36 (round-6 fix round 4, confirmed High soundness) carries it forward
  ## again, 100->101: closes the raw-raise-in-lower CLASS N31 fixed only ONE
  ## instance of (`iekStrSubstr`'s CR-17 guard). A spot-check confirmed 14+
  ## further raw raises of classified-decline error carriers reachable from
  ## inside nested `walkBlock` frames — the identical C-backend
  ## goto-exception-unwind hazard (ADR-0023/SND-3): `requireStr`/
  ## `needleAsStr` (used by ~13 `lowerStrArm` arms), `join`/`split`, `match`/
  ## `findRe`/`replaceRe`, `bytes`, `radixFmt`, `toLower`/`toUpper`, the
  ## `iekStrInOptionRegion` guard (a documented copy of the PRE-fix CR-17
  ## form), and the "not modeled" string-op catch-all (all
  ## `runtime_strings.nim`); `isVariantReassign`'s UNGUARDED `defaultZero`
  ## call (`runtime.nim`, raw-raises `ValueError`/`SymexRefUnresolvedError`
  ## for float/ref/ptr/Table/HashSet/nested-variant/distinct new-arm
  ## fields); and `isIndex`'s Table-value-type and unsupported-receiver-kind
  ## declines (`runtime.nim`, both raw `raise`s inside the walk loop).
  ##
  ## FIX (string family): rather than hand-convert `lowerStrArm`'s ~18
  ## individual raw-raise sites, a single CHOKEPOINT wrap at `lower`'s
  ## `lowerStrArm(env, e)` call site (`runtime.nim`) catches every
  ## classified carrier `lowerStrArm` can raise
  ## (`SymexUnsupportedStringOpError`/`SymexZ3VersionMissingError`/
  ## `SymexZ3StringIncompleteError`/`SymexUnsupportedRegexError`/
  ## `SymexBytesSymbolicLengthError`/`SymexBytesLengthTooLargeError`) and
  ## converts to the SAME in-band degrade idiom `iekStrSubstr`'s N31 fix
  ## established: `loweringDegradeErrors.add` + `loweringDidDegrade = true`
  ## + a fresh unconstrained symbol of the arm's intended result kind
  ## (`degradeStrArm`, keyed on `e.kind` since the caught exception carries
  ## no static result-type information). SOUND because the unwind from ANY
  ## raise inside `lowerStrArm` to this catch crosses ONLY plain proc frames
  ## (`lowerStrArm` itself, `requireStr`, `needleAsStr`, …) — `lowerStrArm`
  ## never calls `walk`/`walkBlock` — so the hazard cannot occur between the
  ## raise and this catch regardless of how many `walkBlock` frames sit
  ## ABOVE this `lower()` call in the walker's own chain. Confirmed
  ## empirically: block-nested repros for the `iekStrInOptionRegion` guard,
  ## a `requireStr`-family shape, and an oversize-`split` shape all showed
  ## the pre-fix silent-completion/false-verdict RED, post-fix honest
  ## `sxUnknown` GREEN (see `tests/tsymex_r6_n36_raise_degrade.nim`).
  ##
  ## FIX (`isVariantReassign`/`isIndex`): each converted at its OWN call
  ## site to the walk-level in-band degrade idiom its already-correct
  ## siblings use (`w.walkDegradeErrors.add` + `w.sawUnknown = true` +
  ## `forkPathTainted`, mirroring the `isCall`/`applyClosureGround`
  ## `defaultZero` fallthrough guards and the `isUnsupportedFieldPlaceholder`
  ## sibling decline in `isIndex` itself).
  ##
  ## VERDICT-SURFACE change: any SUT shape that previously hit ONE of these
  ## raw raises from inside a `block:`/nested-loop context and silently
  ## defaulted to a false `sxUnsat` now correctly reports the honest
  ## classified `sxUnknown` (or, where a legitimate sibling path survives
  ## independently of the degraded branch, may upgrade all the way to
  ## `sxSat` — the SAME incidental-upgrade shape N31 documented). A shape
  ## that already reached the shallow, unnested `runSymex`-boundary `except`
  ## handler is UNCHANGED (same classified `sxUnknown`, same `SymexErrorKind`
  ## — the improvement is under-`walkBlock` honesty, not a new decline
  ## surface). See `tests/tsymex_r6_n36_raise_degrade.nim` and
  ## `tests/tsymex_r6_n36_raise_class_audit.nim` (the permanent regression
  ## guard closing the class, mirroring N27's audit precedent).
  ##
  ## N31 (round-6 fix round 3, confirmed High soundness) carries it forward
  ## again, 99->100: `iekStrSubstr`'s CR-17 slice-bound decline
  ## (`runtime_strings.nim`) used a raw `raise (ref
  ## SymexUnsupportedStringOpError)` -- exactly the C-backend
  ## goto-exception-unwind hazard ADR-0023/SND-3 exists to ban from
  ## `lower()` ("a raise here would unwind through the enclosing loop's live
  ## `seq[Path]` and be silently lost on the C backend's goto-exception
  ## model", b7258f7/CR-1c class -- the identical comment already present at
  ## the sibling CR-17(a) ordering-comparison guard a few hundred lines away
  ## in `runtime.nim`, which was already fixed for this exact reason and
  ## never raises). Reached from inside two or more nested `walkBlock`
  ## frames (e.g. a recognized accumulating-scan closed form -- B4,
  ## `tryRecognizeAccumulatingScan` -- built for a loop whose counter is a
  ## TWO-HOP literal-seeded local, `var i = localOffset` where `localOffset`
  ## itself is `var localOffset = <intlit>`, wrapped in an explicit `block:`
  ## inside the proc body), the `raise` executes but is never caught: `walk()`
  ## returns as though it completed normally, no error is recorded, and the
  ## walker's default-to-UNSAT fallback fires for a concretely reachable
  ## target -- container-confirmed by direct instrumentation this slice
  ## (probe reverted before landing). Fixed by degrading IN-BAND like every
  ## other `lower()` site in this class: `loweringDegradeErrors.add` +
  ## `loweringDidDegrade = true` + a fresh unconstrained `svString`: the
  ## mandatory per-`lower()`-call drain (`drainPendingLowerEffects`, already
  ## invoked unconditionally by `lowerInExpr`) forks the path `uncertain`
  ## and sets `w.sawUnknown` regardless of nesting depth, so the decline is
  ## honest at ANY nesting depth. VERDICT-SURFACE change: the two-hop-in-
  ## block shape's false `sxUnsat` now correctly reports `sxSat`; the SAME
  ## shape WITHOUT the `block:` wrapper (previously an honest `sxUnknown`
  ## decline, since the raise reached `runSymex`'s specific `except` handler
  ## one nesting level shallower) is INCIDENTALLY upgraded `sxUnknown` ->
  ## `sxSat` too, since the mechanism fix is not block-shape-specific — a
  ## legitimate sibling path (loop never entered) is no longer discarded by
  ## an all-or-nothing raise. See `tests/tsymex_r6_n31_block_counter.nim`
  ## for the full RED/GREEN derivation (six pins: the exact repro, a
  ## target-before-block companion, a direct-literal-seed companion, the
  ## no-block upgrade, an UNSAT companion proving no over-correction, and a
  ## raise-path companion).
  ## D2 (round-6 review remediation, confirmed Medium resource-budget
  ## undercount) carries it forward again, 98->99: N9's
  ## `maxVariantConstructorFieldAllocs` check (`isVariantConstructSym`,
  ## `runtime.nim`) computed its per-fork cost as the FLAT
  ## `arm.fieldTypes.len` sum -- a plain field COUNT, not what each field
  ## actually costs to allocate. `allocateSym` itself recurses (an
  ## `array[N, T]` field allocates `N` copies of `T`, a nested tuple/variant
  ## field allocates ITS OWN fields, ...), so a composite arm-field type let
  ## the real allocation cost amplify far past what the flat count
  ## suggested while staying UNDER the flat budget (an 8-arm variant with
  ## one `array[1_000_000, int]` field per arm counts as `8x8=64` flat
  ## fields -- exactly at the default budget, passing -- while actually
  ## performing 64,000,000 leaf Z3 allocations). Fixed by a new
  ## `allocCostOf` helper (`smt/types.nim`) that mirrors `allocateSym`'s own
  ## recursive dispatch kind-for-kind (array: size x element cost; tuple:
  ## sum of field costs; variant/multi-variant: disc + plain fields + every
  ## arm's fields, recursively; seq/table/set: O(1), matching
  ## `allocateSeqDataRaw`'s single-array-const allocation regardless of
  ## element type) and replaces the flat field-count sum with the recursive
  ## leaf-allocation cost. VERDICT-SURFACE change: a composite-arm-field
  ## shape that previously constructed (flat count under budget) may now
  ## classify `beBudgetExhausted` (recursive leaf-allocation cost over
  ## budget) -- the intended, documented behavior change; the default
  ## budget value (64) is unchanged, only its UNIT (fields -> leaf
  ## allocations). See `allocCostOf`'s own doc comment (`smt/types.nim`) for
  ## the full recursion writeup.
  ## N28 (round-6 fix round 3, verifier-confirmed LIVE bug, MEDIUM
  ## soundness) carries it forward again, 97->98: `markSymOrRootParam`
  ## (`dsl_parser.nim`, shared by `collectStringBackedByteSeqParamsImpl` and
  ## `collectIntOffsetParamsImpl`) accepted a candidate symbol -- or the
  ## root a local rebind traced to, via `findRootParam` -- as one of the
  ## proc's own formal parameters by comparing PRINTED NAMES
  ## (`sym.strVal in paramNames`), even though both are true `nnkSym` nodes
  ## with real binding identity available. A nested-scope SHADOW local
  ## sharing a formal's name defeats this: a scan's loop-index local rebound
  ## from `var i = offset` where `offset` is a SHADOW (not the formal of the
  ## same name) resolves, via `findRootParam`, to the shadow's own symbol --
  ## which then wrongly reads as the UNRELATED formal by name. Confirmed
  ## LIVE for `collectIntOffsetParamsImpl`: the formal ends up
  ## unconditionally `isIntOffset`-promoted to `svInt`
  ## (`runtime.nim`'s top-level param loop) with NO declared range and --
  ## per R3 (S2)'s own deliberate scope note -- NO `ziWidth`/`ziSigned`
  ## stamp at that specific site, so `overflowCondInt`'s fork never fires:
  ## a real int64 overflow the formal's UNRELATED, honest arithmetic
  ## actually raises reports a false `sxUnsat` instead of `sxRaised`.
  ## Also empirically confirmed to affect (as a decline, not a verdict
  ## flip) the parallel `considerCandidate` direct-name check in the
  ## string-backed collector: a shadow-collision `seq[byte]` formal wrongly
  ## classified string-backed produces a `seUnsupportedStringOp` decline
  ## (`iekStrLen` parsed against a symbol whose runtime allocation disagrees)
  ## instead of the honest `sxSat` an ordinary array read of an unrelated,
  ## never-scanned formal should get. Fixed by testing true symbol identity
  ## (`containsSym`/`sameSym`, the house R4/R6 primitives) against the
  ## proc's own formal SYMBOLS in both collectors' acceptance checks. See
  ## `tests/tsymex_r6_n28_shadow_collision.nim` for the RED/GREEN
  ## derivation (its header also records why the string-backed sibling,
  ## while empirically observable as a decline, never produced a wrong
  ## SAT/UNSAT/witness verdict in the constructed shapes -- narrower in
  ## practice than the int-offset collector's flip, but still fixed
  ## identically, same helper, same class of bug).
  ## N27 (round-6 fix round 2, D1-verifier-confirmed LIVE bug, HIGH
  ## soundness) carries it forward again, 96->97: `lowerHofCall`
  ## (`runtime.nim`, backs `.map`/`.filter`/`.fold`) called `concreteSeqLen`
  ## on its receiver with NO `isUnsupportedFieldPlaceholder` check anywhere
  ## in the proc -- the R1 chokepoint (`declinePlaceholderInLower`) every
  ## OTHER svSeq-consuming `lower()` arm calls first. A placeholder-ized
  ## receiver (e.g. a `seq[(string,string)]` param `allocateSym` cannot
  ## back) has its `seqLen` HARD-FORCED `== 0`; `concreteSeqLen` folded that
  ## fabricated 0, `canInline` picked n=0, and the result `SymVal` was built
  ## WITHOUT the taint flag -- the exact S1 false-verdict class R1 fixed,
  ## escaped via the HOF path (e.g. `xs.map(g).len > 0` silently proven
  ## `sxUnsat` against a fabricated empty length). Fixed by guarding
  ## `lowerHofCall` at its single receiver-lowering point, before any
  ## length/element/axiom read, and declining through the chokepoint with a
  ## type-correct flagged stub per op (`map`/`filter` propagate the
  ## already-forced-0 `seqLen`/inert `seqDataRaw`; `fold`'s accumulator type
  ## degrades via a fresh unconstrained stub, mirroring its own axiom-path
  ## decline). See `tests/tsymex_r6_n27_hof_placeholder.nim` for the
  ## RED/GREEN derivation and `tests/tsymex_r6_n27_placeholder_read_audit.nim`
  ## for the class-closing grep audit (bans a future bare `.seqLen`/
  ## `.seqDataRaw`/`.isUnsupportedFieldPlaceholder` read outside the
  ## chokepoint procs, allocation sites, or an explicit
  ## `# [placeholder-audited]` marker).
  ## N16 (round-6 re-review fix slice, closure/lambda zero-default result
  ## binding, MEDIUM soundness): `applyClosureGround` (`runtime.nim`, the
  ## SHARED implementation for direct closure/lambda calls -- `lowerClosure-
  ## Call` -- AND the C4 HOF inline path, map/filter/fold) descends a closure
  ## body and, for each fall-through sub-path, asserted a ground axiom
  ## binding `funcApp` only when the sub-path's env contained "result" --
  ## with NO `else` twin for a fall-through path that never touches `result`
  ## at all (legal Nim -- `result` holds the return type's zero value on
  ## such a path). Pre-fix, `funcApp` stayed completely UNCONSTRAINED on
  ## such a path, so the solver could pick any value there: a false `sxSat`
  ## with a non-replaying witness. This is the EXACT shape R2 (walker v90,
  ## below) fixed for the `isCall` arm's own fallthrough -- a prior commit's
  ## comment claiming `applyClosureGround` "already handles this exact shape
  ## correctly" was FALSE; it never had an else-twin at all. Fixed by
  ## mirroring R2's else-twin idiom exactly: bind `funcApp` to
  ## `defaultZero(cb.retTy, ...)` via the same `retBindEq`, reusing the
  ## module-level `defaultZero` constructor; a closure retTy that hits one
  ## of `defaultZero`'s unsupported kinds classified-declines (sxUnknown),
  ## never binds a wrong value, never crashes. See
  ## `tests/tsymex_r6_n16_closure_zerodefault.nim` for the full RED/GREEN
  ## derivation, including two honestly-pinned PRE-EXISTING orthogonal
  ## declines this slice does NOT fix: the C4 HOF inline map/filter path's
  ## Z3 sort-mismatch on a conditional-body closure (matches that suite's
  ## own C4-1/C4-1b), and closures returning `string` (`symValFromRawAst`
  ## has no `itString` arm at all, independent of this slice's fallThrough
  ## fix).
  ## N21 (round-6 re-review fix slice, pair-loop member-branch region-
  ## grammar correction, CRITICAL soundness, 2026-08-22): the B6 pair-loop
  ## closed form's member branch (`tryRecognizePairLoopIdiom`, `dsl_parser.nim`)
  ## replaces the WHOLE `readOptions` loop with an empty block whenever
  ## `iekStrInOptionRegion(s, i, bound)` holds, asserting "no defect
  ## possible on any member string". The region grammar it certified
  ## against (`runtime_strings.nim`) was bare NUL-delimited segment-star,
  ## `((nonzero)* "\0")*`, with NO parity constraint tying it to how the
  ## real loop actually consumes the region two segments (key, value) at a
  ## time. An odd number of segments with a non-empty final segment (e.g.
  ## `"aa\x00bb\x00cc\x00"`, container-confirmed) was wrongly certified a
  ## member even though the real SUT raises `ScanError` reading the
  ## incomplete final pair's value — a genuine FALSE-SAT / false-decline
  ## pair (`symexFind(done)` reported sxSat with a non-replaying witness;
  ## `symexFind(tRaisedExn(ScanError))` reported sxUnknown where ground
  ## truth is the raise). Fix: the grammar is strengthened to
  ## `PAIR* ("\0" anybyte*)?` where `PAIR = (nonzero)+ "\0" (nonzero)* "\0"`
  ## — zero or more complete non-empty-key pairs, optionally followed by a
  ## lone empty-key terminator NUL with the unconsumed remainder (never
  ## read by the real loop) left unconstrained. Both real clean-exit shapes
  ## are represented (counter lands exactly on `bound` after N whole pairs;
  ## OR an empty-key segment triggers `break` before `bound`). See
  ## `tests/tsymex_r6_n21_pairloop_member.nim` and `runtime_strings.nim`'s
  ## `iekStrInOptionRegion` arm for the full derivation and ground-truth
  ## verification. Verdict-changing for exactly the odd/incomplete-final-
  ## segment shape class (previously wrongly-member -> now correctly
  ## non-member, routing to the pre-existing sound k-unroll fallback);
  ## every genuinely-member shape (whole pairs, with or without a trailing
  ## terminator) keeps its prior sxSat verdict — the existing B6/N10 corpus
  ## sweep confirmed clean (see `tests/tsymex_r6_b6_optionregion.nim` and
  ## `tests/tsymex_r6_n10_coverage_matrix.nim`'s own N10d-5 pins, whose
  ## doc comments record why their literals already agreed with the
  ## stricter grammar).
  ##
  ## N9 (round-6 review remediation slice, variant-constructor field-
  ## allocation budget, 2026-08-22): `isVariantConstructSym`'s
  ## `maxVariantConstructorForks` budget (Round-6 A3) is a STRUCTURAL cap
  ## against `vcsTagSet.len` ONLY — the outer per-tag fork count. The
  ## per-fork field-allocation loop, however, walks EVERY declared arm of
  ## `vcsVariantTy` (not just the fork's own tag — construction has no
  ## "active arm" to narrow to, see that stmt kind's own doc comment), so
  ## the REAL per-construct cost is `vcsTagSet.len` (bounded) times the
  ## total field count across ALL arms (UNbounded) — a wide variant with
  ## many fields per arm amplifies allocation work with no accounting at
  ## all, even when the fork count itself sits comfortably under budget
  ## (e.g. a fork count of 8 with 8 fields per arm across 8 arms performs
  ## 512 fresh Z3 allocations where the fork budget alone suggests 8).
  ## Fix: a new `maxVariantConstructorFieldAllocs` budget (default `64`,
  ## `ResourceBudget`) checked STRUCTURALLY (before any solver work,
  ## same style as the existing fork-count check) against
  ## `vcsTagSet.len * (sum of fieldTypes.len across vcsVariantTy.vArms)`;
  ## past it, the SAME `beBudgetExhausted` classified decline kind the
  ## fork-count budget already uses (SND-4 "mirror, don't reinvent" —
  ## not a parallel mechanism), with a message distinguishing the two
  ## budgets by name. The existing fork-count check runs FIRST and is
  ## unchanged, so every already-pinned A3 shape (including the
  ## narrowed-wide `WideObj` case, 2 forks x 10 declared-arm fields = 20
  ## allocations, comfortably under the new default) resolves to the
  ## IDENTICAL verdict as before this slice. Verdict-changing ONLY for a
  ## shape whose fork count is within `maxVariantConstructorForks` but
  ## whose total per-fork field-allocation count exceeds
  ## `maxVariantConstructorFieldAllocs`: previously such a shape would
  ## proceed to unbounded allocation work (real verdict, just
  ## unaccounted-for cost); it now classifies the same honest
  ## `beBudgetExhausted` decline a too-wide fork count already gets — so
  ## the cache key rotates (`Ver: SW`). See
  ## `tests/tsymex_r6_n9_variant_budget.nim`.
  ##
  ## R5 (post-0.4.0 remediation slice, B6 pair-loop counter advance, S4,
  ## 2026-08-22): `tryRecognizePairLoopIdiom`'s (B6, `dsl_parser.nim`)
  ## MEMBER-branch closed form replaces the whole pair-loop with an EMPTY
  ## block — the loop counter (e.g. `i`) is never advanced. Real Nim
  ## `readOptions` semantics do NOT guarantee the counter equals `bound` on
  ## exit: the canonical shape (a trailing double-NUL terminator) exits via
  ## `break` on the empty-key terminator segment, leaving the counter at
  ## the START of that segment (`bound - 1`), NOT `bound` — while a region
  ## with no embedded empty-key segment before `bound` genuinely does exit
  ## with counter == `bound` (the loop guard, not a `break`, ends it). The
  ## two sub-cases disagree and no single formula covers both — hand-
  ## derived and confirmed via a concrete counter-example
  ## (`collectPairLoopCounterConsumedAfter`'s own doc comment,
  ## `dsl_parser.nim`) that an unconditional `i = bound` binding (the
  ## naive fix candidate) would be UNSOUND for exactly the canonical,
  ## already-pinned terminated shape. Any code AFTER the loop reading the
  ## counter would therefore see either a STALE (pre-loop, unfixed) or an
  ## UNSOUND (naive-binding) value; currently theoretical (no chapulin
  ## shape consumes the exit counter), but the recognizer never gated on
  ## it either. Fix: a new parse-time pre-pass,
  ## `collectPairLoopCounterConsumedAfter` (mirrors
  ## `collectIntOffsetLiteralLocals`'s own single-pass, no-call-boundary-
  ## trace style), finds every pair-loop whose counter is referenced
  ## anywhere AFTER the loop in the SUT's own source (`ctx.pairLoopCounterConsumedAfter`,
  ## `containsSym`-consulted, same `seq[NimNode]`/save-clear-restore
  ## discipline R4 established for `stringBackedParams`/
  ## `intOffsetLiteralLocals`, applied here from the start); `tryRecognizePairLoopIdiom`
  ## skips the region-membership fast-path fork ENTIRELY for those, using
  ## the SAME fold-omitted `mkShortCircuitWhile` k-unroll the non-member
  ## arm already builds as the loop's WHOLE replacement — genuinely
  ## per-iteration-correct, and NOT the same as falling through to the
  ## generic unrecognized-loop path (that path re-includes the fold
  ## statement, `<pairs>.add(...)`, which is unconditionally unwalkable
  ## this cycle — `itSeq[itTuple[string,string]]` has no
  ## `allocateSeqDataRaw` backing — and would degrade every such query to
  ## `sxUnknown` the instant a real iteration reached it; confirmed via an
  ## isolated repro while landing this slice). This is the RFC's own
  ## fallback option (b): "gate on counter-not-read-after-loop", chosen
  ## over option (a) ("bind counter = bound") because (a) is demonstrably
  ## unsound, not merely more invasive. VERDICT-AFFECTING: a pair-loop
  ## whose counter is consumed downstream now correctly falls back to
  ## k-unroll (real per-iteration semantics) instead of silently exposing
  ## the loop's own stale entry value to that downstream code.
  ## `renderAsChoicesVersion` stays UNCHANGED (11) — no new witness shape;
  ## the k-unroll fallback path was already fully wired and rendered.
  ## AUDIT (this slice, per its own DoD): the three sibling recognizers —
  ## Q1/B0 (`tryRecognizeScanIdiom`), B3 (`tryRecognizeScanPairIdiom`), B4
  ## (`tryRecognizeAccumulatingScan`) — each ALREADY bind their loop's
  ## counter to `boundIR` in their own not-found/OOB branch
  ## (`mkAssign(iNode.strVal, boundIR)`) — the real Nim semantics for
  ## THEIR shapes (a plain `while i < bound: ... inc i` skip-scan, or an
  ## early-`return`-on-match scan) genuinely do exhaust to `i == bound` on
  ## the not-found path, with no `break`-without-advance alternative the
  ## way B6's pair-loop has — so B6 was confirmed the ONLY one of the four
  ## with this gap. See `tests/tsymex_r6_r5_pairloop_counter.nim` for the
  ## RED/GREEN pins.
  ##
  ## R4 (post-0.4.0 remediation slice, collector scoping + guard hardening,
  ## W1/N8/N2/W2/W3, 2026-08-21): `ctx.stringBackedParams`/
  ## `ctx.intOffsetLiteralLocals` (`dsl_parser.nim`) were name-keyed
  ## `HashSet[string]` fields, populated ONCE for the top-level entry proc
  ## and consulted throughout the ENTIRE parse with no proc-boundary
  ## scoping — an unrelated callee whose param happened to share a name
  ## with the entry's own qualifying param/local (W1, e.g. `data`)
  ## inherited its classification by bare name collision, bypassing the
  ## callee's own vetting (including the mutation veto); a same-proc,
  ## different-scope colliding binding could do the same (N2's confirmed
  ## narrow variant, N8's general design diagnosis). VERDICT-AFFECTING:
  ## these misclassifications changed which representation
  ## (`svString`/`svInt` vs the type-driven default) a receiver/local
  ## allocated under, changing verdicts for name-collision shapes. Fix:
  ## both fields RE-KEYED to `seq[NimNode]` of the qualifying symbol's own
  ## Sym node, consulted via a new symbol-identity `containsSym` (built on
  ## the codebase's own established `sameSym`, R6) instead of bare `strVal`
  ## membership, PLUS proc-boundary save/clear/restore around
  ## `ensureProcRegistered`'s recursive callee parse (mirrors `caseNarrow`'s
  ## own ADR-0029 discipline) so neither field's ambient value survives
  ## into a callee's own body walk at all. Companion crash-hardening in the
  ## same slice, non-verdict-affecting on their own but riding this bump:
  ## (W2) `scanShapeReceiverMutated` widened to treat a `paramName` passed
  ## at a var-mode argument position of ANY call in the proc body as
  ## mutation too (previously only direct bracket-assign/`.add`/`.del`/
  ## `.insert` forms were caught — a `var`-aliased helper-call mutation
  ## slipped through, misclassifying the receiver string-backed and
  ## reaching `iekSeqAdd`'s receiver arm with an `svString` value); the
  ## raw `doAssert recv.kind == svSeq` there is now a classified
  ## `weInternalWalkerFault` decline (defense in depth, mirrors `lowerBool`'s
  ## v64 doAssert->decline idiom) instead of a native crash. (W3)
  ## `considerCandidate` (the B1a classifier's candidate walk) gained the
  ## standing DoD's `typeKind != ntyNone` guard before its `classifyType`
  ## call, and the one-level call trace's callee resolution switched from
  ## raw `getImpl` to the shared `resolveRoutineImpl` core — the exact A5
  ## hard-crash class (non-catchable compile error on unsemchecked AST),
  ## latent until a monomorphized/generic callee reached this path.
  ##
  ## R3 (post-0.4.0 remediation slice, svInt overflow honesty, S2,
  ## 2026-08-21/22): `overflowCond` (`runtime.nim`) forked an
  ## `OverflowDefect` path ONLY for signed BV operands — a `svInt`-
  ## represented value (this round's int-offset machinery,
  ## `IRParam.isIntOffset`/`IRStmt.isLet.lIsIntOffsetLocal`, deliberately
  ## promotes typed Nim int counters to `svInt` so Sequence-theory ops
  ## accept them) NEVER forked, a false-`sxUnsat` hole for any
  ## defect-reachability search touching a promoted counter's arithmetic.
  ## Fix: `SymVal.svInt` gains `ziWidth`/`ziSigned` (the promoted value's
  ## static Nim type, populated at every promotion/reconciliation site — see
  ## `SymVal.ziWidth`'s own doc comment for the full list), and a new
  ## `overflowCondInt` (`lowerArith`'s svInt sibling to `overflowCond`) forks
  ## on the plain Int-arithmetic range check `result < low(T) or result >
  ## high(T)` for `bAdd`/`bSub`/`bMul` — parity with the BV path's own op
  ## restriction (div/mod are never overflow-forked on either side).
  ## SCOPE NOTE (found empirically landing this slice): the top-level param
  ## promotion site (`runSymexImpl`, `promoteLoose`/`promoteSound`/
  ## `isIntOffset`) deliberately does NOT stamp `ziWidth`/`ziSigned` — doing
  ## so caused a severe runtime regression across the B4/B5/B6 corpus (an
  ## ordinary `isIntOffset`-traced param like `start` is used directly in
  ## comparison arithmetic throughout, e.g. `q == start + 3`; stamping it
  ## turned every such site into a fresh fork, compounding across the many
  ## sites one query touches). See `runSymexImpl`'s own comment at that site
  ## for the full writeup; `SymVal.ziWidth`'s doc comment lists the sites
  ## that DO stamp it.
  ## R2 (post-0.4.0 remediation slice, zero-default result binding, S3,
  ## 2026-08-21/22): v86 fixed one false-`sxSat` generator — a callee
  ## reaching an IMPLICIT fallthrough (no explicit `return`) after
  ## CONDITIONALLY assigning `result` left `retSym` totally unconstrained at
  ## the call site — by binding `retSym` via `retBindEq` whenever
  ## `cp.env.hasKey("result")`, i.e. whenever the path actually ASSIGNED
  ## `result` somewhere along the way. But a callee path that never touches
  ## `result` AT ALL is equally legal Nim — `result` starts life zero-valued
  ## (Nim zero-initializes every `result` slot before the body runs: `0`,
  ## `""`, `false`, a zero-tuple, …) and stays that way if the path's own
  ## branch never assigns it (e.g. `proc f(x: int): int = (if x > 0: result =
  ## x)` — the `x <= 0` path returns `0`, never touching `result`). v86's
  ## `cp.env.hasKey("result")` guard routed such a path straight to the
  ## UNCHANGED `else: fallThrough.add cp` — `retSym` stayed exactly as free
  ## as it was before v86 existed, reintroducing v86's own false-`sxSat`
  ## shape for the never-touched case. Fix (`runtime.nim`'s `isCall` arm,
  ## the `else` twin of v86's `if cp.env.hasKey("result")` branch): bind
  ## `retSym` to `defaultZero(stmt.retTy, ...)` — Phase 14 A5's (ADR-0003
  ## D5) recursive type-driven zero-init, HOISTED this slice from its former
  ## `isVariantReassign`-local scope to module scope (just below
  ## `retBindEq`) so both call sites share the one constructor, per the "no
  ## parallel zero constructor" discipline — via the SAME `retBindEq` the
  ## assigned branch already uses. `defaultZero`'s `itSeq` arm gained ONE
  ## behavioral change while hoisting: an unbacked-element-type zero seq
  ## (e.g. a zero-valued `seq[(string,string)]` field nested inside a
  ## zero-bound tuple return) now builds an `isUnsupportedFieldPlaceholder:
  ## true` value via the SAME shape `allocateSym`'s `itSeq` placeholder arm
  ## uses, instead of calling `allocateSeqDataRaw` (which raises
  ## `SymexNestedSeqUnsupportedError` unconditionally for such an element
  ## type) — `retBindEq`'s `svSeq` arm already treats a placeholder value on
  ## either side as a sound no-op bind, so this composes correctly instead of
  ## crashing the whole walk over an untouched sibling path's zero value.
  ## `defaultZero`/`retBindEq` both still raise for a handful of composite
  ## kinds neither is wired for (float, nested variant, distinct, ref/ptr,
  ## non-string-keyed table, non-int64 hash set, and a genuinely-backed
  ## top-level `itSeq` return — `retBindEq`'s `svSeq` arm only binds a
  ## PLACEHOLDER value soundly, the same pre-existing scope limit the v86
  ## ASSIGNED branch already has) — the `isCall` arm catches these and
  ## degrades to the SAME classified `sxUnknown`
  ## ("composite-typed implicit-result fallthrough ... not yet wired",
  ## `feUnsupportedOp`) the assigned branch's `retVal.kind notin {...}` check
  ## already uses, never binding a value the walker cannot back soundly.
  ## Verdict-surface change: a previously-false `sxSat` for a query reachable
  ## only via an untouched-result path's free `retSym` now correctly reports
  ## `sxUnsat`; a query satisfied EXACTLY by the zero default now correctly
  ## reports `sxSat` instead of failing to distinguish it from any other
  ## value. `renderAsChoicesVersion` stays UNCHANGED (11) — no new
  ## witness-rendering shape; a zero-default witness renders through the
  ## exact same scalar/tuple/variant leaf renderers an assigned witness
  ## already uses. See `tests/tsymex_r6_r2_zerodefault_result.nim` for the
  ## RED/GREEN pins.
  ##
  ## R1 (post-0.4.0 remediation slice, placeholder read-totality
  ## chokepoint, 2026-08-21/22): v85-v88 introduced
  ## `isUnsupportedFieldPlaceholder` (a `svSeq` whose element type has no
  ## allocation backing, e.g. `seq[(string,string)]` — allocated with
  ## `seqLen` HARD-FORCED `== 0` and an inert data array, never legitimately
  ## selected from). A read of such a value must always CLASSIFIED-DECLINE
  ## (`seNestedSeqUnsupported`), never compute a verdict from the fake
  ## length/content — but the read-side guard set was hand-placed and
  ## incomplete, confirmed via two Critical soundness gaps:
  ##   S1 — `iekSeqLen`'s `of svSeq:` arm (the `.len` read, and every
  ##   for-loop's own bound check via the `for x in seq:` desugar, which
  ##   compiles to exactly this same `.len` read) returned
  ##   `SymVal(kind: svInt, zi: recv.seqLen)` with NO placeholder check —
  ##   a `p.options.len > 0`-style query was silently PROVEN against the
  ##   forced length 0 (a false `sxUnsat`).
  ##   N1 — `iekSeqSlice` read `recv.seqLen`/`recv.seqDataRaw` with no
  ##   check — a `ps[0 .. 0]`-style slice's own OOB bound was tautologically
  ##   violated under the forced `lenSym == 0` path condition, forking a
  ##   guaranteed-spurious `IndexDefect` and pruning the real continuation
  ##   (another false `sxUnsat`/`sxRaised`); WORSE, the returned slice
  ##   `SymVal` omitted the flag, so the taint was LOST and every downstream
  ##   consumer of the slice result was blinded to it.
  ## Both are now routed through a shared CHOKEPOINT
  ## (`placeholderReadDeclineMsg` + `declinePlaceholderInLower`, `runtime.nim`,
  ## just above `freshRetSym`) instead of two more hand-placed checks — the
  ## structural fix `isIndex`'s v88 guard alone did not provide. The
  ## `isIndex` guard itself is fixed too (Q2): its decline message omitted
  ## the `<loc>: ` prefix the SAME handler's non-seq-receiver decline 60
  ## lines below already uses, despite the parser already populating
  ## `stmt.ixLoc` — now shares `placeholderReadDeclineMsg` so both the
  ## walk-time (`isIndex`) and in-`lower()` (`iekSeqLen`/`iekSeqSlice`/
  ## `iekSeqAdd`) halves report one identical message/kind shape.
  ## `iekSeqAdd`'s mutation arm is ALSO routed through the chokepoint this
  ## slice (audited per the design requirement): pre-fix, `.add` on a
  ## placeholder (parsed unconditionally — `dsl_parser.nim`'s `.add` arm
  ## dispatches on receiver KIND only, not element backedness) fell through
  ## to a bare `raise ValueError` for the unbacked element kind, unwinding
  ## past every enclosing `seq[Path]` fork loop to `runSymexImpl`'s
  ## catch-all and poisoning the WHOLE run (`weInternalWalkerFault`) —
  ## exactly Bug #2's original failure mode. Every OTHER `seqDataRaw`/
  ## `seqLen`-touching site in `runtime.nim` was individually audited this
  ## slice and confirmed either already-safe (`retBindEq`'s `svSeq` arm,
  ## `extractFromSymVal`) or structurally unreachable for a placeholder
  ## receiver (e.g. `lowerHofCall`'s inline path requires a CONCRETE folded
  ## length, which a placeholder's fresh, un-narrowed `seqLen` var never
  ## folds to; its axiom `map` path declines on element-KIND mismatch before
  ## ever touching `seqDataRaw`; `renderContainerElemCell`'s witness arm
  ## early-returns on element kind, and a placeholder's `seqElemTy` is by
  ## construction never `itRef`/`itPtr`) — see the R1 slice's test file and
  ## handoff notes for the full audited-site table. Verdict-surface change:
  ## every one of these access forms over a placeholder moves from a false
  ## `sxUnsat`/`sxRaised` (S1/N1) or a whole-run-poisoning crash (`iekSeqAdd`)
  ## to an honest, branch-scoped `sxUnknown` carrying `seNestedSeqUnsupported`
  ## — hence the walker bump. `renderAsChoicesVersion` stays UNCHANGED (11):
  ## no new witness-rendering shape, only previously-false verdicts
  ## tightening to honest declines (a placeholder never contributed a
  ## witness leaf either side of this fix).
  ##
  ## Round-6 B7r2 (path-scope rider, 2026-08-16/17). B7's SECOND ATTEMPT
  ## isolated two of its three "readOptions doesn't compose" breakers
  ## (BLOCKER B7-1's if-wrap and downstream-construction shapes) to a
  ## SPECIFIC, narrower root cause than the RFC's own framing assumed
  ## (branch-scoped classified degrade): B6's pair-loop closed form
  ## (`iekStrInOptionRegion`) requires its start/bound operands `svInt`-
  ## represented (CR-17 discipline); `collectIntOffsetParams`'s existing
  ## promotion (`dsl_parser.nim`) only traces a loop counter back to a
  ## FORMAL PARAM through a bare-symbol rebind chain — a counter seeded
  ## directly from an INT LITERAL (`var pos = 2`, chapulin's own
  ## `decodeOackTwin`/`readOptions` real shape, header-length-checked then
  ## called at a fixed offset) has no param to trace to, so it stayed
  ## BV-allocated and failed the CR-17 check regardless of whether the loop
  ## was wrapped in a dispatch `if` or followed by construction — BOTH
  ## breakers, one cause. Fixed via a companion parse-time collector,
  ## `collectIntOffsetLiteralLocals` (`dsl_parser.nim`): a literal's value
  ## is already known at parse time, so re-representing it `svInt` instead
  ## of the type-driven BV default carries none of a param's def-use
  ## tracing risk — new `IRStmt.isLet.lIsIntOffsetLocal` field (parse-time,
  ## via `ctx.intOffsetLiteralLocals`), consulted by the `isLet` walker arm
  ## to select an `svInt` proto for a literal RHS. BLOCKER B7-1's THIRD
  ## breaker (call boundary: a helper proc RETURNING `seq[(string,string)]`,
  ## e.g. `readOptions` itself, poisons any caller merely BINDING the call's
  ## result, even when immediately discarded) was a DIFFERENT, independent
  ## gap: Bug #2's per-field scoped-decline placeholder
  ## (`isUnsupportedFieldPlaceholder`) was scoped to declared OBJECT/VARIANT
  ## RECORD FIELDS only (`classifyObjectRecordFields`) — a BARE
  ## local/param/call-return of an unsupported-element seq type (not
  ## embedded in a record field) still hit `allocateSeqDataRaw`'s
  ## unconditional raise. Generalized: `allocateSym`'s `itSeq` arm now
  ## takes the SAME placeholder branch whenever `not
  ## isBackedSeqElemTy(ty.seqElemTy)`, regardless of whether
  ## `seqUnsupportedFieldReason` was pre-set by the field-specific
  ## classifier; a NEW walk-time guard at `isIndex`'s `svSeq` case (the
  ## generalization's own read-safety companion, since a bare value has no
  ## static field-access site for `dsl_parser.nim`'s existing
  ## `nnkDotExpr`-based read-interception to catch) deposits the SAME
  ## SND-1 taint on an ACTUAL indexed read of such a placeholder instead of
  ## selecting from its arbitrary-sort inert backing array. Both fixes are
  ## real CAPABILITY upgrades (confirmed via isolated probes: a
  ## literal-seeded, if-wrapped pair-loop past the 5-iteration k-unroll
  ## horizon now proves via the closed form; a call-boundary
  ## `seq[(string,string)]`-returning helper's caller now reaches a target
  ## past the call without degrading), not merely crash-avoidance — pinned
  ## in `tests/tsymex_r6_b7r2_pathscope.nim`. BLOCKER B7-2 (a case-match
  ## over scanned content with an `else: raise` arm poisoning a DISJOINT
  ## sibling branch) is a THIRD, GENUINELY DIFFERENT mechanism (CR-2a's
  ## `feUnsupportedExprKind` on case-as-expression, unrelated to int
  ## representation or seq backing) that the RFC's own "branch-scoped
  ## classified degrade" architecture would address ARCHITECTURALLY — that
  ## approach (catching the classified-degrade exception family at the
  ## `isIf`/`isWhile`/`isCall` walk boundary and converting it to a
  ## per-path SND-1 taint, letting sibling branches keep exploring) was
  ## PROTOTYPED and found UNSOUND on this engine's C backend: wrapping any
  ## of those recursive `walk()` calls (which return `seq[Path]`, holding
  ## refcounted Z3-AST fields) in `try`/`except` — even a single,
  ## non-re-raising catch, at just one of the four sites — causes the
  ## underlying classified-degrade exception to never be raised at all
  ## (not corrupted-but-visible: `w.sawUnknown`/`w.walkDegradeErrors`
  ## verifiably never get set, confirmed via an in-band print immediately
  ## before `runSymexImpl`'s own verdict computation, reproduced identically
  ## whether catching the new common base type or catching one of the 19
  ## existing concrete types directly, and independent of `--forceBuild`/
  ## nimcache state) — silently flipping an honest `sxUnknown` to an
  ## UNSOUND `sxUnsat`. This is a NEW, more severe manifestation of the
  ## SAME pre-existing ADR-0020/CR-1c finding ("a per-`walk`-frame
  ## catch/re-raise... corrupted memory... a C-backend-only SIGSEGV") this
  ## codebase already recorded and architected AROUND (the single top-level
  ## `runSymexImpl` catch) — not a new discovery from scratch, but a
  ## confirmation that the constraint is stricter than "don't catch at
  ## EVERY frame": even ONE non-top-level catch around a `seq[Path]`-
  ## returning recursive call is unsafe on this toolchain (Nim 2.2.10-
  ## patched, C backend, ORC, `--exceptions:goto`, `--threads:on`).
  ## BLOCKER B7-2 and the fully-general "sibling survives an unmodeled
  ## branch" architecture therefore remain UNFIXED this slice — see the
  ## handoff's BLOCKER entry for the minimal repro and the escalation.
  ## `tests/tsymex_r6_b7r2_pathscope.nim` pins B7-2's shape as an
  ## UNCHANGED, honest classified decline (a regression trip-wire, not a
  ## claimed fix). `renderAsChoicesVersion` is UNCHANGED (11) — no witness
  ## CONTENT changes; both landed fixes are proof/reachability capability
  ## upgrades over previously-crashing/poisoning shapes, not extraction
  ## changes.
  ## Round-6 A6-rider (2026-08-16, required precursor to Track B's B7).
  ## Chapulin's BLOCKER #12 ("`seq[byte]` witness extraction loses fidelity
  ## through a helper-proc read — an otherwise-genuine `sxSat` reports an
  ## all-zero witness") turned out, on isolated bisection
  ## (`tests/tsymex_r6_a6r_callwitness.nim`), to be the visible SYMPTOM of a
  ## deeper SOUNDNESS gap, not a pure witness-extraction/rendering issue:
  ## `runtime.nim`'s `isCall` arm allocates a fresh, unconstrained `retSym`
  ## for every call and binds it to the caller's `stmt.retName` for BOTH
  ## kinds of callee exit — an explicit `return expr` (correctly tied to
  ## `retSym` via `retBindEq`, in the `isReturn` arm) and an IMPLICIT
  ## fallthrough after a CONDITIONAL, multi-statement `result = expr`
  ## assignment (`parseCalleeImpl`'s own documented "general parser path" —
  ## a proc whose Nim-source body isn't a single bare `result = expr`
  ## expression lands there, per its comment: "Procs with conditional /
  ## multi-step result-assignment ... need cycle-2 work to model `result` as
  ## a mutable binding"). The fallthrough case was NEVER given the
  ## equivalent binding — `retSym` reached the caller totally free, so Z3
  ## was free to satisfy any downstream comparison against it independent of
  ## what the callee's body actually computed from its arguments. Confirmed
  ## as a genuine false-positive generator, not merely cosmetic: a
  ## deliberately-UNREACHABLE target (whose impossibility depends
  ## structurally on the callee's own `seq[byte]` argument read) proved a
  ## false `sxSat` pre-fix. The closure-call path
  ## (`applyClosureGround`/`assertArm`) already binds this exact shape
  ## correctly via `retBindEq(funcApp, cp.env["result"])`; the fix mirrors
  ## that established idiom into the ordinary call-inlining `isCall` arm —
  ## every implicit-fallthrough exit path with a bound `result` now asserts
  ## `retSym == result` (through the same `reconcileInt` cross-representation
  ## bridge `isReturn` uses) before joining the call's survivors; a
  ## composite (non-scalar-wired) `result` kind degrades in-band to a
  ## classified `sxUnknown`, mirroring `isReturn`'s own existing degrade net,
  ## rather than crashing. Verdict-surface change: any SUT whose provable
  ## outcome depended (knowingly or not) on this gap can change — most
  ## visibly, a previously-reported `sxSat` for a target only reachable
  ## through the unconstrained `retSym` now correctly reports `sxUnsat`
  ## (confirmed sound: no case observed where a genuinely-reachable target
  ## flips away from `sxSat`). The regression sweep (mandated for this
  ## slice) is the authoritative check that no other corpus entry relied on
  ## the gap. `renderAsChoicesVersion` bumps in lockstep, 9→10 (see above) —
  ## content for every affected already-`sxSat` witness changes from
  ## solver-free garbage to the value the (now-sound) proof actually
  ## depends on.
  ## Round-6 Bug #2 (scoped decline with read-taint, ADR/RFC fork-resolution
  ## 2026-08-15). `classifyObjectRecordFields` (`dsl_typebridge.nim`) was
  ## EAGER and WHOLE-TYPE: a declared object/variant field whose type is
  ## structurally unsupported for allocation backing (`seq[T]` with an
  ## unbacked element kind, e.g. `seq[(string,string)]`, mirroring
  ## `allocateSeqDataRaw`'s backed set) made `allocateSym` raise
  ## unconditionally whenever the TYPE was merely allocated — a parameter, a
  ## call-return placeholder, a local — regardless of whether the offending
  ## field/arm was ever touched, discarding any already-found `sxSat`/
  ## `sxUnsat` verdict for the WHOLE run (confirmed minimally: an unused
  ## variant arm carrying `seq[(string,string)]` alone flipped a clean
  ## `sxUnsat` to `sxUnknown`). Fixed with a per-field SCOPED DECLINE: such a
  ## field now classifies to a KIND-MARKED placeholder
  ## (`isUnsupportedFieldPlaceholder`, `types.nim` — extends R8's
  ## `unsupportedFieldPlaceholder` precedent from "omitted constructor field"
  ## to "declared field type" scope); `allocateSym`'s `itUninterp` arm
  ## (`runtime.nim`) allocates it as a FRESH OPAQUE value (never raises);
  ## `dsl_parser.nim`'s `nnkDotExpr` field-read arms detect the placeholder
  ## and deposit an SND-1 `isUnsupported` taint on THAT READ's own statement
  ## instead of building a real accessor, so only paths that actually READ
  ## the poisoned field degrade to a classified `sxUnknown` — untouched arms/
  ## fields prove exactly as before; `retBindEq`'s new `svUninterpRef` arm
  ## SKIPS the eq constraint on such a field (no-constraint is a sound
  ## over-approximation, the read-taint owns honesty). Verdict-surface
  ## change: previously-degraded `sxUnknown` verdicts for procs allocating
  ## (but not reading) such a field can now honestly TIGHTEN to their real
  ## `sxSat`/`sxUnsat` — cached pre-85 `sxUnknown` entries for these SUTs must
  ## not be reused, hence the bump. `renderAsChoicesVersion` stays unchanged
  ## — no new witness shape (the placeholder never contributes a witness
  ## leaf; a read of it forces `sxUnknown` before any witness would be
  ## extracted). Modeling `seq[(string,string)]` CONTENT remains the
  ## recorded non-goal; lazy per-arm classification was considered and
  ## rejected (strictly dominated by the scoped-decline design).
  ##
  ## Round-6 B6 (ADR-0028 leg, option-region membership — the `readOptions`
  ## pair-loop). New `tryRecognizePairLoopIdiom`/`tryMatchPairLoopIdiomShape`
  ## (`dsl_parser.nim`) — a FOURTH sibling of Q1/B0's `tryRecognizeScanIdiom`,
  ## B3's `tryRecognizeScanPairIdiom`, and B4's `tryRecognizeAccumulatingScan`:
  ## recognizes chapulin's `readOptions` idiom, a while loop that re-invokes a
  ## B4-recognized (`readCString`-shaped) helper TWICE per iteration, CHAINED
  ## (the second call's start is the first call's own returned offset, B5's
  ## own chaining machinery), breaking on an empty key and accumulating
  ## `(key, val)` pairs into a `seq[(string,string)]`. Rather than k-unrolling
  ## this cross-iteration-state loop (the ADR-0028 Q2 residue class — no
  ## finite k decides a query over an unconstrained trip count), the whole
  ## loop is replaced with a two-way fork on a NEW region-membership
  ## predicate (`iekStrInOptionRegion`, `types.nim`/`runtime_strings.nim`):
  ## `s[i .. bound-1] ∈ ((nonzero)* "\0")*`, built directly from nim-z3's
  ## sequence-regex primitives (`range`/`star`/`concat`/`matches` — the SAME
  ## machinery `iekStrStrip` already uses for `(union chars)*`). STAR inner
  ## segments, not plus (round-2 depth correction, RFC-chapulin-hardening
  ## B6): the real `readCString` returns "" freely and `readOptions` accepts
  ## mid-region empty keys and all-empty values, with the canonical
  ## double-NUL terminator itself an empty segment — `plus` would reject
  ## exactly the well-formed inputs a property search generates. Membership
  ## is the LOOP-SAFETY invariant, not a per-pair functional-correctness
  ## claim: the MEMBER branch is a no-op (certified defect-free by
  ## construction — `itSeq[itTuple[string,string]]` has no backing in
  ## `allocateSeqDataRaw` this cycle, a recorded non-goal mirroring the A6
  ## exit-gate's own `seq[(string,string)]`-as-formal-param note, so `pairs`
  ## is never claimed to be anything in particular post-loop — sound per the
  ## RFC's own "no verdict depends on them" clause); the NON-member branch is
  ## the SAME `mkShortCircuitWhile` k-unroll fallback every unrecognized loop
  ## shape already takes — no new degrade machinery, so a truncated/
  ## non-member region reaches the pre-existing modeled ScanError raise arm
  ## (the inner B4 closed form, unchanged) via ordinary per-iteration
  ## walking. `renderAsChoicesVersion` stays unchanged — no new witness
  ## shape (the member branch touches no witness-bearing binding).
  ##
  ## Round-6 B5 (ADR-0028 Leg 1, chained scan composition — retires catalog
  ## finding #6). A SECOND lifted scan (B3/B4) whose start offset is a FIRST
  ## scan's own RETURNED result (`let (_, p1) = readCStringHelper(s, 0);
  ## discard readCStringHelper(s, p1)` — the catalog-#6 shape) degraded to
  ## `sxUnknown` even after B3+B4 landed: `retBindEq`'s fresh call-return
  ## placeholder (`freshRetSym` → `allocateSym`) allocates every `itInt`
  ## tuple field at its TYPE-DRIVEN BV default regardless of what the callee
  ## actually computes — `reconcileInt` (CR-9(c)) only widens the pair used
  ## IN THE EQUALITY CONSTRAINT itself, it never changes the caller's own
  ## env binding for the destructured local, so `p1` stayed BV-represented
  ## and failed `iekStrSubstr`'s CR-17 Int-sortedness check the moment it
  ## was passed on as a SECOND scan's offset argument. New
  ## `calleeIntOffsetReturnPositions`/`scanOffsetReturnPositions`/
  ## `offsetShapedElem` (`dsl_parser.nim`) trace which tuple positions (or a
  ## bare scalar) of a callee's OWN recognized B3/B4 closed form are
  ## genuinely Sequence-theory Int (`iekStrFind`'s own result), threaded
  ## onto the `isCall` IR statement (`IRStmt.retIntOffsetPositions`, new
  ## field — round-trips through `emitStmt`'s NimNode-literal
  ## reconstruction) so `allocateSym`'s `itTuple`/`itInt` arms allocate
  ## `svInt` directly at call-RETURN time, mirroring `IRParam.isIntOffset`'s
  ## existing TOP-LEVEL-param promotion at the other end of the data flow.
  ## Two companion gaps surfaced and closed in the same cycle: (1)
  ## `parseCalleeImpl` never set `IRParam.isIntOffset` for a CALLEE's own
  ## params (only `parseProc*`'s top-level entry loop did), so a LITERAL
  ## scan-offset argument (`readCStringHelper(s, 0)`) still shaped BV via
  ## `intLitProto`'s type-driven default even once the callee's own
  ## `collectIntOffsetParams` trace was available — `parseCalleeImpl` now
  ## computes the same trace for its own params, and the call-argument
  ## lowering site (`runtime.nim`) consults `formal.isIntOffset` to pick an
  ## svInt proto over `intLitProto`'s BV one; (2) purely additive — an
  ## untraced position keeps the pre-existing BV default unchanged, so this
  ## is a soundness-neutral precision gain, never a new degrade or a
  ## changed verdict for any already-decided shape. `renderAsChoicesVersion`
  ## stays unchanged — no new witness-serialization shape (a chained scan's
  ## `string`/`int` witnesses render exactly as any other already-modeled
  ## `string`/`int` param).
  ##
  ## Round-6 B4 (ADR-0028 Leg 1, accumulating-string scan sibling) — the
  ## `readCString` family closed form. New
  ## `tryRecognizeAccumulatingScan`/`tryMatchAccumulatingScanIdiomShape`
  ## (`dsl_parser.nim`), a THIRD sibling of Q1/B0's `tryRecognizeScanIdiom`
  ## and B3's `tryRecognizeScanPairIdiom` — B3's early-return-on-match shape
  ## with a third body statement that accumulates the pre-terminator bytes
  ## into a string as the loop advances (`while i < s.len: (if s[i] == lit:
  ## return <expr>); acc.add(char(s[i])); inc i`). Lowers to the SAME
  ## `iekStrFind` 3-arg closed form (symbolic start), reusing B0's
  ## not-found/OOB split verbatim, plus one new binding for the accumulated
  ## payload: `<acc> = <acc's entry value> & iekStrSubstr(<s>, <i>, p - 1)`
  ## — the RFC's pinned inclusive-hi formula
  ## (`iekStrSubstr(s, offset, terminatorIx - 1)`), generalized with a
  ## leading concat of `<acc>`'s own entry value so the closed form stays
  ## sound without inspecting the loop's preceding statements (every corpus
  ## shape starts the accumulator empty, making the concat a no-op in
  ## practice). The found branch RE-PARSES the SUT's own `return <expr>`
  ## against BOTH an `i := p` and an `acc := payload` rebinding (B3's
  ## rebind-then-reparse technique, extended to a second variable), and only
  ## a bound that is syntactically the scanned string's own `.len` is
  ## accepted, mirroring Q1/B3's boundIsScannedLen discipline. Body
  ## statement count (1 vs 2 vs 3) makes the three recognizers mutually
  ## exclusive by construction — no cross-firing possible. Also fixes B1's
  ## flagged witness-reader gap: `readSeqUInt8` (`runtime.nim`) now routes a
  ## string-backed `seq[byte]` param's model value through `RawWitness.
  ## strVals` (where `svString`-allocated params actually land) before
  ## falling back to the `seqLens`/`uintVals` array representation, so a
  ## string-backed param's witness renders real byte content instead of
  ## silently degrading to an empty seq. Also adds `collectIntOffsetParams`
  ## (`dsl_parser.nim`, ADR-0027's recorded lift): the closed form's
  ## `iekStrSubstr` LOW bound must be `svInt` (its own runtime arm declines
  ## a BV-represented bound — the CR-17 non-termination class), so a top-
  ## level int param whose def-use reaches an accumulating-scan's index now
  ## allocates `svInt` instead of the `itInt` default (`bvVar`), traced
  ## through at most one local rebind AND one direct call boundary
  ## (`readCString`-shaped helpers are naturally called through a wrapper).
  ## This exposed a live CRASH the new per-param promotion made reachable
  ## for the first time — `overflowCond` (`runtime.nim`) reads a
  ## `svBV*`-only field off BOTH arithmetic operands once its caller
  ## confirms only the FIRST operand's kind/signedness, so a MIXED `svInt`/
  ## `svBV*` pair (a single promoted param's value combined with an
  ## ordinary BV-allocated sibling, e.g. a call's own BV-allocated return
  ## placeholder) hit `FieldDefect: field 'bv64' is not accessible ...`
  ## before this cycle — `lowerArith` now calls `reconcileInt` at its top,
  ## mirroring `lowerCmp`'s own existing call, closing the gap the same way.
  ##
  ## Round-6 B3 (ADR-0028 Leg 1, int-result scan sibling) — the `scanPair`
  ## shape. New `tryRecognizeScanPairIdiom`/`tryMatchScanPairIdiomShape`
  ## (`dsl_parser.nim`), a sibling of Q1/B0's `tryRecognizeScanIdiom` for
  ## the OTHER canonical scan idiom chapulin's twins use — an
  ## early-return-on-match scan (`while i < s.len: (if s[i] == lit: return
  ## <expr>); inc i`) rather than Q1's skip-while-and-clamp shape. Lowers to
  ## the SAME `iekStrFind` 3-arg closed form (symbolic start), with B0's
  ## not-found/OOB split reused verbatim: the whole form is guarded by loop
  ## entry (a zero-iteration loop leaves `i` untouched), an entry-read probe
  ## deposits the real IndexDefect fork a negative start raises, and only a
  ## bound that is syntactically the scanned string's own `.len` is
  ## accepted. The found branch RE-PARSES the SUT's own `return <expr>`
  ## against an `i := p` rebinding (not a syntactic substitution) so a
  ## `return (i, i+1)`-shaped result correctly reports the FOUND position;
  ## the not-found branch sets `i := bound` and falls through to whatever
  ## the caller placed after the loop (typically a `raise`), unaffected —
  ## no cross-statement recognition needed. Same two type gates as Q1
  ## (itString receiver, char-literal delimiter); NOT widened to a
  ## `seq[byte]` string-backed receiver this slice (B1 scoped that
  ## explicitly out — "scan-lift NOT widened to seq[byte] receivers").
  ## Upgrades `tsymex_retest_c6_tuple_chain`'s `destructurePair` pin from
  ## `beBudgetExhausted` (k-unroll residue) to a real `sxUnsat` proof — no
  ## IndexDefect is reachable through the closed form at all. Verdict-
  ## changing for any SUT matching the new shape, so the cache key rotates
  ## (`Ver: SW`). Standing-DoD clause (d) applied at all three new
  ## `classifyType` call sites (`typeKind != ntyNone` guard) — caught DURING
  ## this slice's own regression sweep, not left latent: the shape's plain
  ## `<` guard (not and-shaped, unlike Q1's) matches an iterator's own `while
  ## i < n: yield ...; inc i` too, and `classifyType` on that guard's
  ## operands crashed with the exact "node has no type" class A5 fixed
  ## (`tsymex_phase15_N3_scan_boundary`'s `iterLambdaReturn`); fixed by
  ## reordering the purely-structural body-shape checks BEFORE any
  ## `classifyType` call (narrows to genuine candidates first) plus the
  ## guard itself, belt-and-suspenders.
  ##
  ## "80" — Round-6 B2 rider (control-loop review, same day) — the `byte` alias.
  ## `byte` is a plain (non-distinct) alias for `uint8` in `system`, but
  ## Nim's typed AST preserves the ALIAS SPELLING (`classifyType` already
  ## carries its own dedicated `"byte"` text-match arm, `dsl_typebridge.nim`,
  ## for the identical reason), so B2's `intTyNames`-based recognizer missed
  ## it — including the RFC's own PRIMARY consumer shape, `uint16(b) shl 8`
  ## with `b: byte` (chapulin `protocol.nim:93`, `b` off a `seq[byte]`),
  ## which fell through to the untouched pre-B2 identity pass-through. New
  ## `normalizeIntTyName` (`dsl_parser.nim`) maps `"byte"` -> `"uint8"`
  ## before every `intTyNames`-driven lookup in the `nnkConv` B2 arm
  ## (membership via the new `isIntFamilyName`, width/signedness via the
  ## existing `intTyWidth`/`intTySigned`); no other stdlib alias resolves
  ## into the int family this way (`Natural`/`Positive` are RANGE types, not
  ## plain aliases, and keep their existing unrelated `classifyType`
  ## handling). Also adds the standing-DoD clause-(d) `typeKind != ntyNone`
  ## guard around `declineIntWidthConv`'s `classifyType(n)` call (harmless
  ## when the assumption holds, as it does for every `nnkConv` node reached
  ## here today — added defensively per the A5 precedent, not because a
  ## live gap was found). Verdict-changing: a `byte`-typed source in a
  ## widening conversion now resolves to a real verdict (was the pre-B2
  ## identity pass-through, wrong width); a `byte`-typed NARROWING target
  ## now declines cleanly (was the same silent-unsound pass-through) instead
  ## of the classified decline every OTHER int-family narrowing already got
  ## at v79 — so the cache key rotates (`Ver: SW`).
  ##
  ## "79" — Round-6 B2 (ADR-0028 Leg 2) — int-family WIDTH-CONVERSION modeling,
  ## WIDENING ONLY (`iekConvIntWidth`). `parseExpr`'s `nnkConv` arm
  ## (`dsl_parser.nim`) now recognizes a conversion between two DIFFERENT
  ## `intTyNames` members (`uint16(b)` call syntax and `b.uint16` method
  ## syntax both desugar to the identical shape) and dispatches on
  ## width/signedness: WIDENING (`ciwTgtWidth > ciwSrcWidth`) lowers to a
  ## `zeroExtend`/`signExtend` keyed on the SOURCE value's OWN signedness
  ## (`ciwSrcSigned` — `uint8→int32` zero-extends, a signed source
  ## sign-extends) at plain `binBV` in the widened width; the result
  ## SymVal's `signed` flag takes the TARGET type's signedness
  ## (`ciwTgtSigned`), so downstream arithmetic/compares on the converted
  ## value are correct. `probeProto` returns a matching BV sentinel at the
  ## WIDENED width/signedness (the exact `iekConvFloatToInt` stale-proto
  ## crash class this mirrors defensively — see "14" below). CR-1a's
  ## `svIntToBV` bridge is untouched. NARROWING (`uint8(x)` truncation) and
  ## SAME-WIDTH signedness REINTERPRET (`uint32(x)` from an `int32`) are
  ## RECORDED DECLINES (classified `feUnsupportedExprKind`, never a crash
  ## and never the old silent-unsound identity pass-through): the pre-B2
  ## pass-through left the value unmasked / a stale `signed` flag steering
  ## signed-vs-unsigned compares. `nnkHiddenStdConv` is untouched (stays a
  ## blind pass-through — out of scope, zero corpus need). Verdict-changing
  ## for any SUT converting between two differently-widthed fixed-width int
  ## types: a previously wrong-verdict-risking (widening) or previously
  ## silently-unsound (narrowing/reinterpret) construct now resolves to a
  ## real verdict or a classified decline respectively, so the cache key
  ## rotates (`Ver: SW`).
  ##
  ## "78" — Round-6 B1 (+B1a, ADR-0028 Leg 1) — string-backed `seq[byte]` params.
  ## `ParseCtx.stringBackedParams` (populated by
  ## `collectStringBackedByteSeqParams`, `dsl_parser.nim`, a parse-time
  ## pre-pass run BEFORE the body walk per Leg 1's round-2 correction)
  ## recognizes a `seq[byte]` PARAM as string-backed when some loop in the
  ## proc body matches the SAME scan-idiom shape check
  ## `tryRecognizeScanIdiom` uses (`tryMatchScanIdiomShape`, extracted so
  ## the classifier and the closed-form recognizer share one predicate by
  ## construction) with a byte-range literal delimiter, minus any param
  ## with a mutation site (`data[i] = x` / `.add`/`.del`/`.insert` — Z3
  ## String is immutable, so a mutated param stays array-modeled). A new
  ## `IRParam.isStringBacked` field (the `isVar` idiom) carries the choice
  ## to `allocateSym`, which allocates such a param via the itString
  ## machinery (ADR-0006 byte-range constraint) plus the itSeq arm's own
  ## `[0,1024]` length ceiling. `parseExpr`'s bracket-expr/call-form `[]`
  ## and `.len` dispatch for an `itSeq` receiver (previously two DUPLICATE
  ## sites each for slice/index and for `.len` — bracket-expr vs
  ## call-form) collapse into one shared helper each
  ## (`parseSeqBracketAccess`/`parseSeqLenAccess`) so the string-backed
  ## dispatch cannot diverge between spellings: a string-backed receiver's
  ## `data[a..b]` routes to `iekStrSubstr`, `data[i]` to `iekStrAt`,
  ## `data.len`/`len(data)` to `iekStrLen`. Walker totality backstops
  ## (live crash gaps, independent of dispatch correctness): the `isIndex`
  ## walker arm's hard `doAssert arrSV.kind == svArray` and `iekSeqLen`'s
  ## bare `ValueError` on a non-container receiver both gain an `svString`
  ## arm (routing to the same OOB-probe/read logic `iekStrAt`/`iekStrLen`
  ## use — this is what makes `data[i]`/`data.len` WORK, not merely not
  ## crash, through a call-chain hop whose own parse never routed the
  ## dispatch) plus a classified decline (`feUnsupportedExprKind` via the
  ## existing `SymexClassifiedDegradeError` carrier) for any other
  ## unexpected kind, so a mis-classified receiver can never crash.
  ## Verdict-changing for any SUT with a `seq[byte]` param consumed by a
  ## qualifying scan loop: previously-crashing `data[4 .. ^1]`/`data.len`
  ## shapes on such a param now resolve to real verdicts, so the cache key
  ## rotates (`Ver: SW`).
  ##
  ## "77" — Round-6 A3 (ADR-0029) — `isVariantConstructSym`: fork-per-tag
  ## SYMBOLIC-discriminant variant CONSTRUCTION, cloning
  ## `isVariantReassignSymbolic`'s fork-per-tag shape with the deliberate
  ## divergence that every declared arm's fields allocate FRESH per fork
  ## (construction has no "active arm" data — Nim itself only accepts a
  ## non-constant discriminant in constructor syntax when no arm-specific
  ## field is set). Parse-time `case`-branch tag-set narrowing (lexical,
  ## per-proc-body, never crossing a call boundary); a new
  ## `maxVariantConstructorForks` structural budget (default 8) classifies
  ## a `beBudgetExhausted` decline past it, carrying a parse-time-captured
  ## `vcsLoc` (file:line:col + `n.repr`) rendered verbatim into the
  ## walk-time message. Verdict-changing: A1's prior symbolic-disc decline
  ## pin (`tsymex_r6_a1_variantlit.nim` A1-6) now constructs — a sound
  ## capability upgrade, migrated deliberately (mirrors the SND-4
  ## migration precedent). Previously-`sxUnknown` symbolic-disc
  ## constructions now resolve to real `sxSat`/`sxUnsat` (below budget) or
  ## a classified decline (at/above it), so the cache key rotates (`Ver: SW`).
  ##
  ## Round-6 A2 (ADR-0029) — `retBindEq` gains an `svVariant` arm: the
  ## GENERAL encoding `discEq ∧ (⋀ declared arms: disc==tag → per-field
  ## eq) ∧ plain-field eq`. Wires a variant-returning callee (previously
  ## fell through `retBindEq`'s composite catch-all, degrading the
  ## caller's path to classified `sxUnknown` via the isReturn scalar-raise
  ## drain's kind allow-list) — sound for BOTH a freshly-pinned literal
  ## construction (A1's `iekVariantLit`) and a pass-through return of a
  ## variant-typed PARAMETER (genuinely symbolic discriminant; the per-arm
  ## IMPLICATION guard, not a bare conjunction, is what keeps that case
  ## sound). Verdict-changing for any SUT whose target proc returns a
  ## variant object: previously-`sxUnknown` callers now resolve to real
  ## `sxSat`/`sxUnsat`, so the cache key rotates (`Ver: SW`).
  ##
  ## "75" — Round-6 A1 (ADR-0029) — `iekVariantLit`: literal-discriminant variant
  ## object construction. `dsl_parser.nim`'s combined `of itVariant,
  ## itMultiVariant:` P2b decline arm is SPLIT: a LITERAL-discriminant
  ## `itVariant` constructor now builds a real `svVariant` (disc pinned to
  ## the literal tag, active arm's fields from the parsed exprs, every
  ## other arm allocated fresh-unconstrained); `itMultiVariant` keeps
  ## declining verbatim in its own retained arm. A symbolic discriminant
  ## and a ref-object-ALIASED variant constructor (ADR-0022 D#1 shape;
  ## ADR-0029 "deliberately not covered") both keep declining cleanly too.
  ## Verdict-changing for any SUT constructing a literal-discriminant
  ## value-object variant: previously-`sxUnknown` constructors now resolve
  ## to real `sxSat`/`sxUnsat`, so the cache key rotates (`Ver: SW`).
  ##
  ## "74" — Round-6 A0 — fold `low(T)`/`high(T)` int magics at parse time
  ## (`dsl_parser.nim`'s `nnkCall` arm, before `earlyClosureCallDetect` and
  ## the generic user-proc fall-through). Fixes the v69-round discovered
  ## fault: a `.magic`-pragma intrinsic like `low`/`high` has no body for
  ## `ensureProcRegistered`/`earlyClosureCallDetect`'s `getImpl` probing to
  ## fetch, so any prior parse of `low(int32)`/`high(int32)` inside a symex
  ## target produced a walker fault where the equivalent literal spelling
  ## proved clean. A concrete int-family type argument now folds to its
  ## literal `mkIntLit` bit pattern at parse time (same encoding every other
  ## int literal in this parser already uses); a non-int-family type/value
  ## argument declines cleanly instead. Verdict-changing for any SUT using
  ## the magic-call spelling: previously-faulting `low`/`high` calls now
  ## resolve to real verdicts, so the cache key rotates (`Ver: SW`).
  ##
  ## "73" — RFC-parser-normalization A2a — the `parseAtomicOperand` chokepoint
  ## (#146/#149, D2). Atomizes operands of the clean general infix family
  ## (comparisons, arithmetic, shl/shr, xor), the borrow/rune-compare/
  ## nil-compare/pred-succ/string-concat bypass sites, and the two
  ## `nnkPrefix` arms (`not`, unary minus) — never the boolean bAnd/bOr
  ## path (constraint 1; A2b's scope) and never inside a while-guard
  ## condition parse (constraint 4, `ctx.inGuardCond`). Bumps for CACHE-KEY
  ## reasons, not verdict reasons: `canonicalize.nim` renders locals as
  ## positional slots, so inserting a hoisted `isLet` renumbers every
  ## subsequent local — the cache key changes for every program with a
  ## compound operand of a non-short-circuit op anywhere, even where the
  ## verdict is unchanged (RFC §Cache-key honesty). Expect broad one-time
  ## witness-cache staleness on this bump.
  ## "73" — RFC-parser-normalization A2b (#146/#149, D2). Classify-first
  ## restructure of the bAnd/bOr block: the boolean-vs-bitwise decision now
  ## precedes both operand parses, so the BITWISE and/or family (no
  ## short-circuit semantics in Nim) atomizes its operands through the same
  ## `parseAtomicOperand` chokepoint A2a gave the general infix family. Same
  ## cache-key-only rationale as "72" — canonicalize's positional-slot
  ## rendering renumbers on any newly-hoisted `isLet`, so the key changes
  ## for every program with a compound bitwise and/or operand, even where
  ## the verdict is unchanged. The boolean short-circuit path (D1c) is
  ## untouched verbatim, so boolean-only programs' keys do not move.
  ##
  ## RFC-parser-normalization N0 — complete the #147 `nnkFuncDef` widening
  ## (three missed kind gates, `dsl_parser.nim`): `borrowInfoFor` (:855)
  ## gated on bare `impl.kind != nnkProcDef`, excluding a `func` `{.borrow.}`
  ## operator from the borrow path (verdict/witness-inert in isolation — see
  ## the site's own comment — so this widen alone would not have forced a
  ## bump); C3 proc-as-value (:1048/:1050) gated on `symKind(n) == nskProc`
  ## (`func` symbols are the distinct `nskFunc` kind), so a `func`-valued
  ## capture (`let g = someFunc`) fell to bare `mkVar`, producing an
  ## unbound-env `KeyError` at walk time classified `weInternalWalkerFault`
  ## -> `sxUnknown`; G8 string-op disambiguation (:2083) gated positively on
  ## `calleeSym.getImpl.kind == nnkProcDef`, so a user `func` with a
  ## string-typed first param fell through to the generic string-receiver
  ## path and registered a false `seUnsupportedStringOp` degrade -> also
  ## `sxUnknown`. All three widen to `{nnkProcDef, nnkFuncDef}` /
  ## `{nskProc, nskFunc}`. The C3 and G8 fixes turn a classified `sxUnknown`
  ## into a real verdict for previously-degraded `func` programs — a
  ## verdict-surface change, so the cache key rotates (`Ver: SW`).
  ##
  ## Round-6 B0 — scan-lift bound soundness (hotfix): the v60 Q1 lift
  ## accepted ANY int bound and rewrote to Z3 `str.find`, which returns -1
  ## for out-of-range starts instead of raising — a false `sxUnsat` under
  ## tIndexError for `bound > s.len` and negative-start shapes (LIVE since
  ## v60; found by the round-6 architect review). v70 accepts only a bound
  ## that is syntactically the scanned string's own `.len` (other bounds
  ## fall through to k-unroll's honest SND-4 forks) and prepends a guarded
  ## entry-read probe so a negative start deposits the real IndexDefect
  ## fork. Verdict-changing: previously-false sxUnsat becomes sxRaised.
  ##
  ## v69 — Round-5 sello fixes (three verdict-changing repairs):
  ## 1. Literal-width protos (sello #1): a bare `iekIntLit` at a binding,
  ##    assignment, or call-argument site is shaped at the DECLARED width
  ##    (isLet lty / assign target's current rep / formal's ty) instead of
  ##    the svBV64 default — ends the bv32/svBV64 confusion that crashed
  ##    overflowCond (FieldDefect) and binBV (width doAssert) on branch-
  ##    merged int32 locals and chained int32 callees. Genuine defects
  ##    previously masked by the crash now surface (e.g. int32 underflow).
  ## 2. bool→int conversion (sello #3): `int32(b)` A-normalises to a 1/0
  ##    if-statement at the conversion's width (was a pass-through leaving
  ##    svBool where negBV/lowerArith need an int kind — the ref10 mask
  ##    idiom `-int32(b)` now proves).
  ## 3. svTuple retBindEq (sello #2): tuple-returning callees bind
  ##    structurally per field (recursive, int-reconciled) — the v64
  ##    catalog-#6 `feUnsupportedOp` drain degrade is retired for tuples;
  ##    walks proceed past the bind to the real decidability boundary.
  ##
  ## v68 — Round-5 discard totality: `discard <expr>` is WALKED, not dropped —
  ## every discarded expression lowers to a synthetic sink `let`
  ## (`discardSink`), so its raise/defect forks are searched exactly as a
  ## bound use would be. Previously only an allowlisted handful (E8
  ## exception intrinsics, M2 parseInt/parseBiggestInt) lowered; everything
  ## else dropped to `mkBlock(@[])`, leaving `discard f(x)` verdicts
  ## vacuously narrow (the chapulin round-4 CRITICAL finding — the callee
  ## was never walked). Verdicts can change: previously-vacuous `sxUnsat`
  ## may honestly become `sxRaised`/`sxUnknown` where the discarded
  ## expression carries defect forks or unmodeled constructs.
  ##
  ## v67 — Round-4 dev item 1 (seq-slice VALUES): `data[a..b]` / `data[a ..< b]`
  ## as a VALUE — previously EITHER a macro-time compile abort
  ## (`getImpl`-inlining system's `[]` died on its `len` callee) in value
  ## position, OR silently DROPPED in `discard` position (the earlier
  ## "slices prove on HEAD" ledger note was THAT artifact — vacuously
  ## sxUnsat, retracted in the round-4 ledger). v67 models the slice as an
  ## ARRAY-LAMBDA VIEW (`iekSeqSlice`): `len = hi - lo + 1`, `data =
  ## (lambda (i) (select base (+ i lo)))` — element-sort-generic,
  ## quantifier-free, copy semantics free (the lambda closes over the
  ## base's array AST at slice time). OOB deposits a REAL IndexDefect fork
  ## via the SND-4 sink. Bounds follow ADR-0027 (svInt proto; BV bound
  ## declines classified). Also: `ensureProcRegistered`'s unresolvable-
  ## `getImpl` macro `error()` — the last §0 clause-(b) wall on this path —
  ## now degrades classified (`feUnsupportedOp` + a never-registered key →
  ## the missing-callee arm). Two further routing walls fixed en route:
  ## system's slice `[]` takes an OPENARRAY receiver (hidden-conversion
  ## unwrap, the v65 `contains` precedent) and `^k` does NOT pre-expand
  ## for seqs (stays `BackwardsIndex(k)`; rewritten to `len(base) - k`).
  ## OWNERSHIP LESSON (cost a debug cycle): under a refcounting Z3 context
  ## an rc-0 node returned by one API call may be freed by the NEXT call —
  ## the view's select node briefly lived raw across two calls, a
  ## use-after-free surfacing as a SIGSEGV in `Z3_dec_ref` at scope
  ## teardown (EATEN by the v64 solve fiber until reproduced with
  ## `-d:symexNoBigStack --stackTrace:on`). Every intermediate raw is now
  ## wrapped (inc_ref'd) immediately. Verdict-surface change: seq-slice
  ## value shapes move from compile-abort/vacuous-drop to real proofs with
  ## defect-fork honesty. `renderAsChoicesVersion` STAYS "7".
  ##
  ## ---- v66 note (kept for the version ledger) ----
  ## Round-4 Slice A (soundness): a let/var-BOUND string slice
  ## (`let t = s[0 ..< i]`) arrives at the string `[]`-call route as
  ## `nnkHiddenStdConv(HSlice…, infix)`; the former shape-only `nnkInfix`
  ## test fell through to the single-CHAR path, mis-lowering the binding as
  ## `s[dummy]` (svBV8). Every downstream string op then degraded
  ## (requireStr), and two such mis-lowered slices would compare as
  ## FIRST-CHAR equality — a wrong-verdict hazard. v66: unwrap hidden
  ## wrappers, then dispatch on the index's TYPE — int → char read;
  ## recognizable `..`/`..<` range → `iekStrSubstr`; anything else →
  ## CR-2a classified degrade (never a char mis-read). Verdict-surface
  ## change: bound string slices move from degrade/mis-lowering to REAL
  ## substring proofs.
  ## ADR-0027 (same landing): `iekStrSubstr` bounds must be Int-sorted —
  ## a BV-represented bound (free int param) would bv2int-bridge into
  ## Sequence theory, an empirical Z3 non-terminator on the UNSAT side
  ## (> 3 h, bisected); such bounds decline classified. Bounds from
  ## find/len/literals (the field-realistic class) prove.
  ## Round-4 Slice B (same landing, ADR-0026): `strutils.strip` with a
  ## literal flag/char-set spec is MODELED as quantifier-free decomposition
  ## constraints over per-occurrence fresh strings (`iekStrStrip`, the
  ## `stripDecompConds` global sink) — chain AND bound-across-statements
  ## shapes move from sxUnknown to real verdicts (the dominant chapulin #9
  ## instance). Non-literal specs degrade classified.
  ## `renderAsChoicesVersion` STAYS "7".
  ##
  ## ---- v65 note (kept for the version ledger) ----
  ## Chapulin round-4 backlog item 1 (the round-3 Defect net's first field
  ## catch): CHAR needles for the string-search family. `s.find(']')`,
  ## `s.rfind(':')`, `s.contains('x')`, `startsWith`/`endsWith` char
  ## overloads all lower the needle as svBV8 (S3's char repr) and crashed
  ## the former bare `doAssert sub.kind == svString` at the
  ## `runtime_strings.nim` needle sites (uncaught AssertionDefect —
  ## observed as `weInternalWalkerFault` on the real `parseTftpUri`).
  ## Fix: `needleAsStr` bridges a BV8 char to the 1-char string via
  ## `(str.from_code codepoint)` — exact under the ≤0xFF byte-faithful
  ## constraint (ADR-0006); any other needle kind raises the classified
  ## `SymexUnsupportedStringOpError` (file precedent) instead of asserting.
  ## Also in v65 (same landing):
  ##   * `s.contains('@')`-class calls resolve through Nim's
  ##     string→openArray[char] implicit conversion (there is no strutils
  ##     (string, char) `contains`) — the parser now unwraps the
  ##     `nnkHiddenStdConv` receiver so they route to `iekStrContains`
  ##     instead of aborting in generic-openArray inlining.
  ##   * HashSet witness consistency (round-3 ledger gap, root-caused): a
  ##     symbolically-keyed membership (`s.len in hs`) is satisfiable by a
  ##     CONST-TRUE (universal) model array — nothing to enumerate, so the
  ##     finite witness rendered `{}` inconsistently. The membership KEY
  ##     TERMS are now recorded per set (`setMembershipKeyTerms`) and their
  ##     model values included in extraction; a store-chain harvest
  ##     (`harvestSetStoreKeys`) additionally surfaces stored keys.
  ## Verdict-surface change: char-needle searches move from native crash to
  ## correctly modeled; witness surface: set witnesses gain
  ## symbolically-keyed members (previously silently missing).
  ## `renderAsChoicesVersion` STAYS "7" — no new witness shape.
  ##
  ## ---- v64 note (kept for the version ledger) ----
  ## Chapulin 0.1.0 re-test triage (catalog #3 residual, CRASH class): 63→64.
  ## Nim spells boolean AND bitwise `and`/`or` with the same identifiers, so
  ## the D1c short-circuit lift (dsl_parser.nim) also fired for an INT-typed
  ## infix — `(uint16(data[o]) shl 8) or uint16(data[o+1])` with a
  ## defect-forking RHS bound its BV16 LHS into a `tBool()` temp and emitted
  ## `uNot(temp)`, crashing at the walker's `doAssert inner.kind == svBool`
  ## (uncaught AssertionDefect — reported by chapulin as runtime.nim:3155).
  ## Fixes, parser side: the short-circuit machinery is now gated on the
  ## infix expression classifying `itBool`; a bitwise `and`/`or` lowers as a
  ## plain binop with its RHS preamble hoisted unconditionally (faithful —
  ## Nim bitwise ops have no short-circuit). Runtime side (sibling audit of
  ## the assert-kind crash class): the `uNot` arm now lowers a BV operand
  ## via `notBV` (Nim prefix `not` on an int IS the bitwise complement) and
  ## SND-3-degrades any other kind; `lowerBool`'s chokepoint doAssert and
  ## the HashSet-membership key doAssert (svInt keys from `.len`/`parseInt`
  ## now bridge via `svIntToBV`, CR-1a precedent) degrade in-band instead of
  ## native-crashing.
  ## Also folded into the same v64 landing (chapulin re-test round 3, see
  ## docs/rfc/0001-chapulin-hardening.md §Round-3 ledger):
  ##   * catalog #11 — Windows stack overflow (silent exit-255 class): the
  ##     solve now runs on a 16 MB fiber stack (`runSymexWithBigStack`,
  ##     `-d:symexNoBigStack` opts out; frame-state saved/restored around
  ##     the switch — the abandoned trampoline frame would otherwise leave
  ##     `framePtr` dangling into the freed fiber stack).
  ##   * catalog #6 — composite-typed retSym through the isReturn
  ##     scalar-raise drain: in-band `feUnsupportedOp` degrade instead of
  ##     `retBindEq`'s ValueError raise (the b7258f7-class in-walk raise
  ##     chapulin saw as a nondeterministic native crash).
  ##   * catalog #5(b) / Invariant 7 — `maxLoopUnwind` exhaustion and
  ##     `maxFrontierSize` prunes classify as the new tail-appended
  ##     `beBudgetExhausted`; a verdict-time backstop stamps any
  ##     still-unclassified sxUnknown `weInternalWalkerFault`.
  ##   * catalog #pred — `pred(x[,k])`/`succ(x[,k])` arithmetic passthrough
  ##     in the parser (unblocks `..<`-derived bounds).
  ##   * §0 clause (b) — an UNMODELED infix operator in expression position
  ##     (e.g. `a .. b` building an HSlice value in a call argument, seen on
  ##     the real `parseTftpUri`) now degrades CR-2a-style (classified
  ##     `feUnsupportedOp` parse error + `mkUnsupported` taint + typed zero
  ##     dummy) instead of `binopForInfix`'s macro-time `error()` abort.
  ## Verdict-surface change: shapes that previously CRASHED now
  ## prove/degrade honestly; previously-EMPTY sxUnknown `errors` now carry
  ## a classified kind; no previously-sound verdict changes.
  ## `renderAsChoicesVersion` STAYS "7" — no new witness shape.
  ##
  ## ---- v63 note (R2/R6, kept for the version ledger) ----
  ## RFC-chapulin-hardening R2 (CRITICAL soundness fix) + R6 (MEDIUM
  ## hardening), Q1 scan-idiom recognizer review: 61→62.
  ## `tryRecognizeScanIdiom` (dsl_parser.nim) matches
  ##   while <i> < <bound> and <s>[<i>] != <lit>: inc <i>
  ## and rewrites it to a closed form that evaluates `<bound>` ONCE at loop
  ## entry — but the only check on `<bound>` was a TYPE check (`itInt`), never
  ## a LOOP-INVARIANCE check. `while i < (n - i) and s[i] != 'z': inc i` has a
  ## REAL guard of `2*i < n` (the bound tightens every iteration as `i`
  ## grows), but was mis-lifted against the FIXED `bound = n` `n - i` happens
  ## to equal at loop entry (`i == 0`) — a silent WRONG VERDICT/WITNESS: the
  ## closed form can report an `i` value the real loop can never reach.
  ## R2 fix: after extracting `iNode` (the loop counter) and `boundNode` (the
  ## `<` guard's RHS), the recognizer now REJECTS the match
  ## (`refersToSym(boundNode, iNode)`) if `boundNode` refers to `iNode` at
  ## all. The body shape is already constrained to `inc <i>` / `<i> = <i> +
  ## 1` (i.e. `i` is the loop's ONLY mutated variable), so non-reference to
  ## `i` is both necessary and sufficient for `boundNode` to be
  ## loop-invariant. On rejection the caller falls through to the ordinary
  ## `mkWhile`/`mkGuardedWhile` k-unroll path — sound, just less precise
  ## (`sxUnknown` for trip counts beyond `maxLoopUnwind`).
  ## R6 fix (hardening, bundled in the same review cycle): "same variable as
  ## `i`" was matched via `.strVal` (the printed name) at three sites — the
  ## guard's `s[i]` index, the body's incremented variable, and (new) R2's
  ## `boundNode` reference check — which could false-match two DIFFERENT
  ## symbols sharing a printed name (e.g. a gensym'd template-injected `i`
  ## shadowing an outer loop `i`). All three sites now route through
  ## `sameSym(a, b: NimNode): bool`, which compares TRUE SYMBOL IDENTITY via
  ## the stdlib `macros.==(NimNode, NimNode)` (magic `EqNimrodNode`) —
  ## empirically confirmed (this Nim version, 2.2.10) to compare `true` for
  ## two references to the same binding and `false` for two distinct
  ## same-named bindings in disjoint scopes.
  ## Verdict-surface change: R2 makes the recognizer REJECT a shape it
  ## PREVIOUSLY (incorrectly) ACCEPTED — any SUT matching the
  ## counter-dependent-bound near-miss moves from a fabricated closed-form
  ## verdict to the sound k-unroll degrade. `renderAsChoicesVersion` STAYS
  ## "7" — no new witness shape, only a false lift removed.
  ##
  ## RFC-chapulin-hardening R1B (short-circuit OOB-guard fix), folded into the
  ## same v61 landing as R1 below (no further bump): `s[i]` (`iekStrAt`) and
  ## `parseInt(s)` (`iekStrToInt`) each deposit an inline defect-fork
  ## predicate EVERY time they lower (`strIndexOobConds`/`parseIntRaiseConds`,
  ## `runtime_strings.nim`). When such a node sat on the RHS of a
  ## short-circuit `and`/`or` (e.g. `i < s.len and s[i] == 'x'`),
  ## `rhsHasInlineDefectFork` (`dsl_parser.nim`) failed to self-report them,
  ## so D1c's short-circuit machinery took the FAST flat-`mkBinop` path
  ## instead of the GUARDED path — the OOB/raise fork fired UNGUARDED even on
  ## paths where the LHS made the RHS unreachable in real Nim (a false
  ## `sxRaised`). Fix, two parts: (1) `iekStrAt`/`iekStrToInt` now
  ## self-report `true` in `rhsHasInlineDefectFork`, forcing D1c's guarded
  ## path for once-evaluated arms (if/let/assign/return) — the fork now only
  ## fires under the LHS guard. (2) The guarded path emits a hoisted
  ## preamble that recomputes the guard; for a `while` guard this preamble
  ## was hoisted ONCE before the loop (stale after the first iteration), so
  ## the `nnkWhileStmt` arms (`dsl_parser.nim`) now restructure to `while
  ## true: <guard preamble>; if not cond: break; <body>` whenever the guard
  ## produced a hoisted preamble — re-running the guard (and its defect
  ## fork) every iteration, exactly as real Nim does. The fast path (no
  ## hoisted preamble) is untouched. Verdict-surface change: some previously
  ## false `sxRaised(IndexDefect)`/`sxRaised(ValueError)` verdicts now
  ## correctly resolve `sxUnsat`/`sxUnknown`/`sxSat`; genuinely unguarded OOB
  ## reads (no bounding `and`/`or`, e.g. an unbounded `while s[i] == ' '`)
  ## are UNCHANGED (still `sxRaised`, per R1 below). `renderAsChoicesVersion`
  ## STAYS "7" — no new witness shape, only false raises removed.
  ##
  ## RFC-chapulin-hardening R1 (CRITICAL soundness fix): 60→61.
  ## `lowerInExpr`/`lowerBoolInExpr` RESET the scalar-raise-fork sinks
  ## (`strIndexOobConds`/`parseIntRaiseConds`/`divByZeroConds`/
  ## `overflowConds`) at their own entry. FIVE statement arms lowered an
  ## expression through one of those procs but never called
  ## `drainScalarRaiseForks` afterward: `isWhile` (the loop guard),
  ## `isIndex` (both the dynamic `seq[T]` index expr and the static array
  ## index expr), `isVariantReassignSymbolic` (the symbolic-RHS disc expr),
  ## and `isReturn` (the return-value expr). Undrained, any raise predicate
  ## deposited by such an expression (`s[i]` OOB, `x div 0`, etc.) was
  ## silently DISCARDED — no raise fork opened, no bounds narrowing applied
  ## to the survivor — so a target reachable only PAST a real
  ## `IndexDefect`/`DivByZeroDefect`/`OverflowDefect`/`ValueError` was
  ## falsely reported `sxSat` with an impossible-in-real-Nim witness (an
  ## Invariant-3 soundness violation), and the raise itself was falsely
  ## `sxUnsat`/`sxUnknown` rather than `sxRaised`. Fix: each of the five
  ## sites now calls `drainScalarRaiseForks` immediately after its
  ## `lowerInExpr`/`lowerBoolInExpr` call and threads the returned
  ## survivor(s) forward — mirroring the already-correct `isLet`/`isAssign`/
  ## `isIf` arms exactly. Verdict-surface change: previously-dropped raises
  ## at these five sites now fork correctly, and their survivor
  ## continuations gain the implicit bounds/non-zero/non-overflow facts a
  ## sound model requires — a real soundness correction, not a new witness
  ## shape. `renderAsChoicesVersion` STAYS "7" — the fix removes false
  ## witnesses; it does not introduce a new rendered witness shape.
  ##
  ## RFC-chapulin-hardening Q1 (ADR-0025): 59→60. Verdict-surface change: the
  ## canonical bounded forward scan-to-literal-delimiter idiom
  ## (`while i < bound and s[i] != lit: inc i`) is now RECOGNIZED at parse
  ## time (`tryRecognizeScanIdiom`, dsl_parser.nim) and lifted to a
  ## closed-form `indexOf(s, lit, i)` — a program whose scan-loop-gated
  ## target previously degraded to `sxUnknown` (finite k-unrolling cannot
  ## decide a SYMBOLIC trip count) now resolves a REAL `sxSat`/`sxUnsat`/
  ## `sxRaised`. Dependent/chained scans (a later scan's start derived from
  ## an earlier scan's result) compose for free under the same rewrite.
  ## Bundled in the same slice: `iekStrFind` gained an optional 3rd `start`
  ## operand (`s.find(sub, start)` → Z3 `indexOf(s, sub, start)`, the closed
  ## form's foundation) — this ALSO fixes a latent unsoundness where a
  ## caller-written 3-arg `find` already parsed but silently DROPPED `start`
  ## at lowering (wrong verdict, not even a clean degrade). Anything off the
  ## exact recognized shape (`==`-guards, char-class/predicate scans,
  ## backward scans, non-`inc` bodies, non-char delimiters) is deliberately
  ## left UNRECOGNIZED and still degrades to `sxUnknown` exactly as before.
  ## `renderAsChoicesVersion` STAYS unchanged — no new witness shape
  ## (witnesses are strings/ints already rendered).
  ##
  ## RFC-chapulin-hardening SND-4 (ADR-0024): 58→59. Fixes a soundness
  ## UNDER-approximation (false "no defect"): string character index reads
  ## (`s[i]`, IR kind `iekStrAt`) had ZERO `IndexError`/`IndexDefect` modeling,
  ## unlike seq/array/Table indexing (which already fork a defect via the
  ## unconditional `forkDefect` in the `isIndex` walk arm, Phase 16 D1a). An
  ## out-of-range `i` silently degraded to a fabricated byte value (Z3's
  ## `at`/`toCode` spec: OOB → empty string / -1 → BV8 0xFF) instead of
  ## raising, so a `tIndexError()` search over `s[i]` returned `sxUnsat`
  ## ("no OOB reachable") EVEN WHEN AN OOB WAS REACHABLE. Fix: mirrors the
  ## `parseIntRaiseConds`/`divByZeroConds`/`overflowConds` lowering-sink →
  ## drain-fork pattern exactly (never fork inline from `lower()` — SND-3's
  ## anti-pattern). `iekStrAt` deposits `oob = idx<0 or idx>=len(s)` into a new
  ## `strIndexOobConds` sink; `drainStrIndexRaises`, folded into
  ## `drainScalarRaiseForks` as a 4th stage, forks the OOB sub-path as a
  ## routed `IndexDefect` and asserts the negation onto the survivor's
  ## `defectSurvivorPc` (ADR-0012). Verdict-surface change: every `s[i]` read
  ## now (a) makes `tIndexError()` reachable where it previously was not, and
  ## (b) implicitly narrows its continuation to `len(s) > i` — a genuine
  ## bounds correction (a prior `sxSat`/`sxUnsat` witness that silently relied
  ## on an OOB `s[i]` producing 0xFF was unsound; real Nim would have raised
  ## before that value was ever observed). `renderAsChoicesVersion` STAYS "7"
  ## — IndexError surfaces via `raisedWitness` (a raise), not a new rendered
  ## `witness` shape. See ADR-0024 (`SYMEX_PLAN.md`) for the full write-up.
  ##
  ## RFC-chapulin-hardening SND-3 (ADR-0023): 57→58. Fixes a HIGH-severity
  ## C-backend-divergent false `sxUnsat`: a relational char/string-ordering
  ## comparison (or non-int64 `HashSet`/`set` membership test) inside a LOOP
  ## GUARD previously `raise`d a classified `Symex*Error` from deep inside
  ## expression lowering. Outside a loop that raise propagated cleanly to the
  ## `runSymex` boundary (sound `sxUnknown`); INSIDE a loop guard, the raise
  ## unwound through the walk's live `seq[Path]` and was SILENTLY LOST on the
  ## C backend's goto-exception model (the b7258f7/CR-1c divergence class) —
  ## the walk continued with a mis-lowered guard, producing a false `sxUnsat`
  ## (c) vs. the honest `sxUnknown` (cpp, whose native exceptions propagate).
  ## Fix: the three lowering-time raise sites reachable during a loop-guard
  ## walk (CR-17(a) char-ordering, `cmpString` string-ordering, `iekContains`
  ## non-int64-set membership) now degrade IN-BAND — a fresh unconstrained
  ## bool, threadvar-classified, and folded into SND-1's per-path `uncertain`
  ## taint at `drainPendingLowerEffects` — instead of raising, so both
  ## backends agree (`sxUnknown`). Verdict-surface change: c-backend loop
  ## guards over an unmodeled char/string-ordering or set-membership compare
  ## move from a false `sxUnsat` to the sound `sxUnknown` both backends
  ## already gave outside a loop. `renderAsChoicesVersion` STAYS "7" — no new
  ## witness shape (the fresh symbol is never solved-for/rendered; the
  ## degrade always demotes to `sxUnknown`). See ADR-0023 (`SYMEX_PLAN.md`)
  ## for the full write-up and the systemic raise-site audit.
  ##
  ## Cluster H H_containers (ADR-0022): 56→57. Containers OF a named
  ## ref-object now construct/index to REAL verdicts instead of raising a
  ## native exception (classified `weInternalWalkerFault` -> `sxUnknown`):
  ##   * `storeSeqElem` (runtime.nim) gains an `itRef`/`itPtr` arm — the
  ##     erased seq-data-array STORE side for a `seq[Node]` LITERAL
  ##     (`@[a, b]`) previously had no case (it raised `ValueError:
  ##     storeSeqElem: unsupported elem kind itRef`) even though the
  ##     ALLOCATION side (`allocateSeqDataRaw`) already supported itRef/itPtr
  ##     (built for Phase 15 R3's `seq[ref T]` inline-ref support). The store
  ##     is a plain raw `Z3_mk_store` of the element's `Ref_T` address —
  ##     mirrors the `isIndex/seq` read-path's raw `Z3_mk_select`.
  ##   * `iteSV` gains an `svRef`/`svPtr` arm — `array[N, Node]` INDEXING
  ##     (`arr[i]`) always routes through `isIndex`'s static-array ite-merge
  ##     chain (even for a compile-time-literal index; a static array has no
  ##     Z3Array-backed fast path like `seq` does), and any array with >1
  ##     element previously raised `ValueError: iteSV: svRef/svPtr merge
  ##     lands with Cluster R R5/R7`. The merge is a plain per-position
  ##     `Z3_mk_ite` over the two `Ref_T` addresses — sound since a
  ##     homogeneous `array[N, T]`'s elements share one `Ref_T` sort; this is
  ##     a distinct axis from R5's nil-fork / R7's alias-equality machinery
  ##     (which reason about whether two refs denote the SAME address, not
  ##     which of two already-built addresses a branch picks).
  ##   * `tuple[a: Node]` construction/field-access needed NO code change —
  ##     `svTuple.fields`/`lowerTupleLit` are kind-agnostic (`seq[SymVal]`),
  ##     and straight-line field access never touches `iteSV`.
  ##   * `Table[K, Node]` / `HashSet[Node]` STAY degraded (`sxUnknown`) —
  ##     confirmed out of scope (`allocateSym` hard-restricts table
  ##     keys/values and set elements independently of Node's ref-ness);
  ##     guard-test regressions lock this in.
  ## Per-element `seq[Node]` witness fidelity remains LENGTH-ONLY — the
  ## `extractSeqElements` itRef/itPtr arm is the PRE-EXISTING R3 stub
  ## (unchanged this slice); a full recursive per-element witness is a later
  ## H_witness slice. `renderAsChoicesVersion` does NOT bump: no new
  ## rendered WITNESS SHAPE lands here, only newly-REACHABLE verdicts for
  ## shapes (`itSeq`/`itArray`/`itTuple`) whose witness-rendering machinery
  ## already existed structurally.
  ##
  ## Cluster H Step C (ADR-0022, the atomic H1): 55→56. `classifyType`
  ## (`dsl_typebridge.nim`) FLIPS a bare named `ref object`/`ptr object`
  ## alias — BOTH the direct `type Node = ref object` form and the
  ## sym-indirected `type NodeRef = ref Obj` form — from value-modelling
  ## (`itTuple`, Phase 16 D1a) to TRUE HEAP IDENTITY (`itRef`/`itPtr(full
  ## pointee)`). This is a broad VERDICT-SURFACE change: aliasing (`q = p;
  ## q.val = 99; assert p.val == 99`) and reference identity (`p == q`,
  ## `p == nil`) on a bare named-ref symbol now yield REAL Z3 verdicts where
  ## they previously degraded to `sxUnknown`. Folds in what would have been a
  ## separate H4 slice: `ref object` construction (the P2b `nnkObjConstr` arm)
  ## now emits REAL `mkNewT` + per-present-field `mkFieldDerefWrite` heap
  ## construction (superseding P2b/ADR-0021's value-tuple arm for the ref
  ## case; a plain non-ref object constructor is unchanged); the `isNew`
  ## walker arm (`runtime_heap.nim`) universally zero-writes EVERY field of a
  ## freshly allocated object (not just the fields a constructor happened to
  ## set), closing a false-SAT hole a fresh field-split heap array would
  ## otherwise leave (an unwritten field select is UNCONSTRAINED). A variant
  ## (`case`-having) ref-object stays EXCLUDED from this flip — it still
  ## value-models via `itVariant`/`itMultiVariant`, ADR-0022 sub-decision #1
  ## (the field-split heap declines variant reads). A witness-rendering
  ## provenance flag (`IRType.isPlaceholder`) replaces an ambiguous
  ## `fields.len == 0` heuristic that mis-rendered a genuinely zero-field named
  ## ref type (`type Token = ref object`) as `nil`. Also closes a latent
  ## `emitIRType` gap this slice's own first cross-shape use exposed: the
  ## `itTuple` runtime-reconstruction call never serialised `nominalId`, so
  ## Cluster H Step A/B's nominal sort-naming silently fell back to the
  ## STRUCTURAL `$pointeeTy` rendering at WALK time for every `itTuple` — fixed
  ## by threading `nominalId` through `emitIRType`'s `itTuple` arm.
  ##
  ## Cluster H Step B (ADR-0022): 54→55. `refPointeeTypeId` (`runtime_heap.nim`)
  ## now PREFERS the pointee's `nominalId` (Cluster H Step A) over the
  ## structural `$pointeeTy` rendering when the pointee is a named object
  ## (`itTuple` with a non-empty `nominalId`) — this changes the `Ref_<...>`
  ## Z3 sort NAMES minted for inline (`ref`/`ptr`) heap pointees. Sort names
  ## are internal (never surfaced in a witness/verdict), but they flow into
  ## the symex CACHE KEY, so this is a pure cache-key rotation: verdicts and
  ## witnesses for every existing SUT are BYTE-IDENTICAL, only the DB slot
  ## they're stored under changes. `renderAsChoicesVersion` does NOT bump —
  ## no witness-shape change. This slice proves the nominal-keying mechanism
  ## on inline refs (bare `ref T`/`ptr T` params and object fields); it also
  ## unifies a bare named-ref's full-field pointee with a recursive field's
  ## empty-fielded placeholder pointee (`namedRefPlaceholder`) onto the SAME
  ## sort when they share a `nominalId` — though today a bare named-ref-alias
  ## PARAM is still VALUE-modelled (Phase 16 D1a / P2b, not `itRef`), so that
  ## particular unification becomes live only once Step C routes named refs
  ## through `itRef`.
  ##
  ## P2b (RFC-chapulin-hardening, Cluster 4 — Parser expression coverage,
  ## ADR-0021): 53→54. `ref object` construction as an EXPRESSION (`let p =
  ## Node(val: x, next: nil)`, `Node = ref object`). `classifyType` UNWRAPS a
  ## NAMED `ref object` alias to the SAME `itTuple` shape a plain value object
  ## produces (`dsl_typebridge.nim`'s "#136: unwrap ref T / ptr T"), so P2a's
  ## `nnkObjConstr` arm ALREADY, silently, took this path for ref-object
  ## constructors too — with every ref/ptr-typed field degrading to
  ## `sxUnknown` (a bare `nnkNilLit` field value has no general `parseExpr`
  ## arm; an omitted ref-typed field has no `zeroValueForType` encoding).
  ## P2b's investigation (2026-07-22) EMPIRICALLY REJECTED the RFC's original
  ## sketch (synthesise an `isNew` allocation + `mkFieldDerefWrite` preamble,
  ## mirroring the heap/logical-ref model): `let p = new(Node)` for a NAMED
  ## ref-object alias CRASHES today at walk time (`field 'refPointeeTy' is
  ## not accessible for type 'IRType' using 'kind = itTuple'`) because Phase
  ## 16 D1a deliberately VALUE-MODELS every BARE symbol of a named
  ## ref-object-alias type, REGARDLESS of how it was bound (a `let`-bound
  ## local classifies identically to a formal param) — any `svRef` a
  ## heap-based construction minted would be invisible to every later BARE
  ## `p.field` read elsewhere in the SUT (each independently re-derives `p`'s
  ## type from the AST). See ADR-0021 for the full writeup.
  ##
  ## So P2b instead HARDENS the existing value-tuple construction arm to
  ## handle ref/ptr-typed FIELDS soundly (no ref-vs-value branch: a plain
  ## `object` can equally declare a `next: Node` field):
  ##   * `next: nil` → `mkNil(fieldTy)` directly (bare `nnkNilLit` has no
  ##     general `parseExpr` arm outside the `==`/`!=` comparison special
  ##     case).
  ##   * An OMITTED ref-typed field → `mkNil(fieldTy)` (Nim's REAL zero for a
  ##     ref/ptr is `nil` — sound, not a degrade — `zeroValueForType`'s
  ##     `else: nil` catch-all doesn't cover itRef/itPtr, so this is
  ##     special-cased ahead of it).
  ##   * A PRESENT ref-typed field whose value does NOT resolve to a genuine
  ##     ref/ptr address (the common case: `next: otherNode`, recursive
  ##     construction from an existing BARE-symbol node, D1a value-modelled
  ##     as `itTuple` — no address to store) degrades THAT FIELD ONLY
  ##     (`feUnsupportedExprKind` + `mkUnsupported`, SND-1 taints the whole
  ##     run to `sxUnknown`) and fills with a type-COMPATIBLE `mkNil` — never
  ##     a shape-mismatched value that could crash a downstream accessor.
  ##   * A VARIANT object constructor (`itVariant`/`itMultiVariant`) reaching
  ##     this arm is GUARDED and degraded (register the classified error,
  ##     return a reference to a FRESH, deliberately UNBOUND synthetic var —
  ##     any consumer's `env[name]` lookup raises `KeyError`, a
  ##     `CatchableError` caught by the CR-1c safety net — never `mkIntLit(0)`
  ##     under a mismatched declared type, which would risk `isVariantField`'s
  ##     `doAssert false`, an uncatchable `Defect`/crash). Variant objects are
  ##     EXCLUDED from construction (round-2 decision — the field-split heap
  ##     already declines variant READS, `heRefVariantUnsupported`; this
  ##     retroactively hardens a P2a gap that otherwise hard-crashed macro
  ##     expansion on ANY variant-object constructor, ref or value). Negative
  ##     DoD test pins this stays `sxUnknown`, never a crash.
  ## Pure VERDICT change (`sxUnknown` → real `sxSat`/`sxUnsat`) for SUTs
  ## constructing a ref object as an expression — hence the walker bump.
  ## `renderAsChoicesVersion` does NOT bump, for the SAME reason P1/P2a
  ## didn't: the witness surface is built only from top-level SUT PARAMETERS,
  ## and a constructed ref object is an internal `let`/return value that
  ## never reaches `renderAsChoices` in a new shape.
  ##
  ## P2a (RFC-chapulin-hardening, Cluster 4 — Parser expression coverage):
  ## 52→53. `parseExpr` (`dsl_parser.nim`) gains an `nnkObjConstr` arm: a
  ## value-object (non-ref) constructor `Point(x: a, y: b)` used as an
  ## EXPRESSION (e.g. `let p = Point(x: a, y: b)`, an object `return`) was
  ## previously recognised ONLY inside `nnkRaiseStmt`'s `newException(T,
  ## msg)` shape; any OTHER value-object construction fell through to
  ## CR-2a's catch-all, tainting the whole run to `sxUnknown` (SND-1). A
  ## value object's `IRType` is `itTuple`-shaped (`classifyType`'s nominal-
  ## object plain-record path — ALREADY exercised today by object-typed SUT
  ## parameters, e.g. the P1-precedent `Point` case in
  ## `tsymex_phase4_tuple.nim` — yields `tTuple(fields, fieldNames,
  ## objectName = "Point")`), so P2a REUSES P1's `iekTupleLit`/
  ## `mkTupleLit`/`lowerTupleLit` wholesale rather than minting a new IR
  ## kind: every existing `iekTupleLit` dispatch site (emitExpr,
  ## abstraction.nim, probeProto, canonicalize, …) transfers for free.
  ## Unlike a tuple, object-constructor fields may be reordered or omitted;
  ## the new arm walks the TYPE's declared field order and, for an omitted
  ## field, synthesises Nim's genuine zero-init value via CR-2a's
  ## `zeroValueForType` (sound — not a degrade) or, for a field type with no
  ## clean zero-value encoding, degrades that one field via the same
  ## `feUnsupportedExprKind`/`mkUnsupported`/SND-1 taint idiom the CR-2a
  ## catch-all uses — never a false `sxSat`. A present field parses via the
  ## ORDINARY `parseExpr` recursion, so an individually-unsupported field
  ## (e.g. `cast[int32](x)`) independently taints via SND-1, same as P1.
  ## Pure VERDICT change (`sxUnknown` → real `sxSat`/`sxUnsat`) for SUTs
  ## constructing a value object as an expression — hence the walker bump.
  ## `renderAsChoicesVersion` does NOT bump, for the SAME reason P1 didn't:
  ## the witness surface is built only from top-level SUT PARAMETERS (whose
  ## object/tuple reflection branch already existed), and a constructed
  ## value object is an internal `let`/return value that never reaches
  ## `renderAsChoices` in a new shape.
  ##
  ## P1 (RFC-chapulin-hardening, Cluster 4 — Parser expression coverage):
  ## 51→52. `parseExpr` (`dsl_parser.nim`) gains a general N-ary
  ## `nnkTupleConstr` arm: a tuple constructor `(a, b, c)` / named `(x: a, y:
  ## b)` used as an EXPRESSION (e.g. `let t = (a, b)`, a tuple `return`) was
  ## previously handled ONLY by the narrow `yield (e1,e2)` A3-S2a special-case
  ## (`parseIterBodyStmt`); any other occurrence fell through to CR-2a's
  ## catch-all, which taints the whole run to `sxUnknown` (SND-1). The new
  ## arm builds a fresh `iekTupleLit` IR node → `svTuple` at runtime, reusing
  ## the ALREADY-EXISTING itTuple/svTuple witness/runtime machinery built for
  ## variant/object values — this slice is purely the construction path. A
  ## tuple containing one still-unsupported field (e.g. `cast[int32](x)`)
  ## independently hits the CR-2a catch-all for that field, which taints via
  ## SND-1 same as before — never a false `sxSat`. Pure VERDICT change
  ## (`sxUnknown` → real `sxSat`/`sxUnsat`) for SUTs constructing a tuple as
  ## an expression — hence the walker bump. `renderAsChoicesVersion` does
  ## NOT bump: the witness surface (`renderAsChoices*[T]`, `symex.nim`) is
  ## built ONLY from the SUT's top-level PARAMETER list via
  ## `emitTyAndReader`/`witnessTup` — never from an internal `let`-bound or
  ## returned value — and its `elif T is tuple:` branch (generic reflection
  ## over `fields(w)`) already existed untouched before this slice (tuple-
  ## typed SUT PARAMETERS already rendered correctly, per the M1 precedent
  ## for nested `tuple[seq[byte]]`). P1 introduces no new value ever reaches
  ## `renderAsChoices` in a new shape, so no cache-format rotation is needed
  ## for RC.
  ##
  ## M5 (RFC-chapulin-hardening, Cluster 3 — Model/stdlib gaps): 50→51.
  ## `parseExpr` (`dsl_parser.nim`) gains an `nnkIfExpr` arm: an if-EXPRESSION
  ## used as a SUB-EXPRESSION (nested as an operand, e.g. `(if c: 1 else: 2) +
  ## 1`, or as the direct RHS of a `let`) previously fell through to CR-2a's
  ## catch-all and degraded to a classified `sxUnknown`. It is now modeled via
  ## synthetic let+read A-normalisation: a fresh temp is bound to the chosen
  ## arm's value (`mkLet` inside each arm — safe because the walker's `isIf`
  ## forks `paths` per-arm before running the arm body, so sibling arms can
  ## never collide over the same name), the if is emitted as a statement into
  ## the caller's preamble, and a read of the temp replaces the if-expression.
  ## This is a pure VERDICT change (`sxUnknown` → real `sxSat`/`sxUnsat`) for
  ## SUTs containing an if-expression sub-expression — hence the walker bump.
  ## `renderAsChoicesVersion` does NOT bump: the witness is whatever plain
  ## scalar type the if-expression's arms already unify to (int/bool/float/
  ## string), no new shape.
  ##
  ## No separate modeling was needed for `min`/`max` on `int`: `system.min`/
  ## `system.max`'s `int` overloads (`system/comparisons.nim`) carry a
  ## `{.magic: "MinI"/"MaxI".}` pragma but ALSO a real, parseable body
  ## (`if x <= y: x else: y` / `if y <= x: x else: y`); `parseCalleeImpl`'s
  ## existing single-`result = expr` rewrite (`resultRhs`) detects the whole
  ## body as one expression and calls `parseExpr` directly on its `nnkIfExpr`
  ## — routing straight through this new arm via ordinary proc-inlining. (The
  ## FLOAT overloads are intercepted earlier by `mathInterception`, Phase 15
  ## F6/A5, and never reach this path.)
  ##
  ## M4 (RFC-chapulin-hardening, Cluster 3 — Model/stdlib gaps): 49→50.
  ## `s &= x` (augmented-assign) and `s.add(x)` (string-receiver, string arg)
  ## are now modeled as the in-place concat-assign `s := s & x`, reusing the
  ## existing `iekStrConcat` IR (no new IR kind). `&=` on a string LHS was
  ## SND-1's Class-B silent-no-op case (bare `mkUnsupported`, no `binopForInfix`
  ## `"&"` case) — it degraded to `sxUnknown` post-SND-1 (was a false `sxSat`
  ## pre-SND-1); `.add` on a string receiver degraded to `sxUnknown` cleanly
  ## (S11). Both are now real modeled mutations — a pure VERDICT change
  ## (sxUnknown → sxSat/sxUnsat) for SUTs using either form, so cached results
  ## must rotate out. `renderAsChoicesVersion` does NOT bump: the witness is
  ## still a plain string (same shape `&`'s expression form already produces).
  ## A char-arg `.add('c')` (no char→1-char-string IR available) and a
  ## non-string-operand `&=` still degrade cleanly (unchanged, out of scope).
  ##
  ## M3 (RFC-chapulin-hardening, Cluster 3 — Model/stdlib gaps): 48→49.
  ## `s.rfind(sub)` (std/strutils) is now modeled via nim-z3's native
  ## `lastIndexOf` (`Z3_mk_seq_last_index`, `sequence.nim:199`) — a near-clone
  ## of the `iekStrFind`/`indexOf` arm (S4), returning the byte offset of the
  ## LAST occurrence (or -1 when absent), same convention as `find`. New IR
  ## kind `iekStrRfind` / stdlib-model kind `smkStrRfind`; `rfind` previously
  ## fell through to the string-call catch-all (`iekStrUnsupported`,
  ## classified `seUnsupportedStringOp`) → `sxUnknown`. This is a pure VERDICT
  ## change for `rfind` SUTs — a real Z3 Sequence-theory primitive, not a
  ## bounded-scan encoding, so no hang risk. `renderAsChoicesVersion` does NOT
  ## bump: the witness is the same int shape `find` already produces.
  ## M2 (RFC-chapulin-hardening, Cluster 3 — Model/stdlib gaps): 47→48.
  ## `parseBiggestInt(s)` (std/strutils) is now routed to the SAME `iekStrToInt`
  ## IR as `parseInt(s)` (`dsl_parser.nim`'s expression-match site and its
  ## discard-raise-fork site both widen their name guard from `"parseInt"` to
  ## `{"parseInt", "parseBiggestInt"}`). On this (64-bit) platform `BiggestInt`
  ## is `int64` — identical to `parseInt`'s result type — so no new runtime
  ## lowering or witness shape is introduced; this is a pure VERDICT change for
  ## `parseBiggestInt` SUTs: previously `sxUnknown` (classified
  ## `seUnsupportedStringOp`, falling into the generic string-receiver
  ## `iekStrUnsupported` catch-all since `parseBiggestInt` had no dedicated
  ## match), now a real `sxSat`/`sxUnsat`/`sxRaised` verdict — hence the walker-
  ## version bump. `renderAsChoicesVersion` does NOT bump: the witness is the
  ## same int/string shape `parseInt` already produces.
  ## M1 (RFC-chapulin-hardening, Cluster 3 — Model/stdlib gaps): 46→47.
  ## `emitTyAndReader`'s `itSeq` arm (`symex.nim`) gains reader cases for
  ## fixed-width-int seq elements — `byte`/`uint8..uint64`/`int8..int32`
  ## (`int64` was already handled) — calling new width/sign-correct
  ## `readSeq{Int,UInt}{8,16,32}`/`readSeqUInt64` helpers (`smt/runtime.nim`).
  ## `isRenderableSeqElemTy` (`smt/types.nim`) is widened in lockstep (its
  ## own doc comment: "mirrors exactly the shapes emitTyAndReader's itSeq
  ## arm can render") from `int64`-only to any `itInt` width in
  ## `{8,16,32,64}` (either signedness) — so a `seq[byte]`/`seq[uintN]`/
  ## `seq[intN]` top-level (or nested, via the recursive
  ## `isRenderableWitnessTy`) SUT parameter no longer gets demoted by CR-2c's
  ## `demoteUnrenderableWitnessTy` to a whole-run `sxUnknown` before the
  ## walker ever runs. The walker's allocation/extraction/indexing paths
  ## (`allocateSeqDataRaw`, `extractSeqElements`, `seqElemAt`) already
  ## dispatched on every one of these `(signed, width)` combinations — only
  ## the post-solve reader and its renderability gate were missing cases, so
  ## this is a genuine VERDICT change (`sxUnknown` → real `sxSat`/`sxUnsat`)
  ## for these SUT shapes, hence the walker-version bump; `renderAsChoices`
  ## also bumps (see its own "5" note) since this is a new witness shape.
  ##
  ## CR-2c (RFC-chapulin-hardening, Cluster 2 — Crash-totality):
  ## `emitTyAndReader` (`symex.nim`) — the POST-SOLVE witness-reader codegen
  ## macro, a THIRD structurally-distinct macro-`error()` surface separate
  ## from CR-2a (SUT-body parse) and CR-2b (param-type classify) — no
  ## longer `error()`s at macro-expansion on a `seq[...]`/`Table[...]`/
  ## `HashSet[...]` witness shape outside its fixed renderable fragment
  ## (`seq[int64|float64|float32|ref T]`, `Table[string, int64]`,
  ## `HashSet[int64]`). `parseProc*`'s TOP-LEVEL SUT parameter-classification
  ## loop (`dsl_parser.nim`, the single choke point every witness-rendering
  ## entry macro shares) now post-processes each parameter's `classifyType`
  ## result through `demoteUnrenderableWitnessTy`, applying the SAME
  ## renderability predicate `emitTyAndReader` itself consults
  ## (`isRenderableSeqElemTy`/`isRenderableTableTy`/`isRenderableSetElemTy`,
  ## `smt/types.nim` — one shared helper per container kind). Deliberately
  ## NOT inside `classifyType` itself: that classifier is also used for
  ## purely-internal (non-witness) types, e.g. an in-body helper call's
  ## `seq[byte]` return type — degrading those would corrupt internal type
  ## modeling for values that are never witness-rendered at all. An
  ## unrenderable TOP-LEVEL parameter shape routes to an
  ## `itUninterp("__unsupported_witness:" & s)` placeholder — mirroring
  ## CR-2b's `__unsupported:` idiom under a distinct marker. `allocateSym`
  ## raises the generic
  ## `SymexClassifiedDegradeError` carrier (CR-1c) with the new
  ## `feUnsupportedWitnessType` kind at parameter-allocation time — before
  ## the body is walked and before witness codegen is ever reached —
  ## forcing a WHOLE-RUN classified `sxUnknown` instead of a compile
  ## failure. No new exception type; this maximally reuses CR-2b's live
  ## degrade pipeline (Option A). The RFC's CR-2c entry notes "otherwise
  ## none" for the version bump; that is superseded here by the CR-2a/CR-2b
  ## precedent — converting a macro-`error()` compile-abort into a
  ## classified `sxUnknown` is always a verdict-surface change (SUTs that
  ## previously failed to COMPILE now compile and resolve to a classified
  ## `sxUnknown`), and bumping is always cache-safe (worst case rotates the
  ## cache; a compile abort has no cache entry to begin with, so this can
  ## never collide a stale entry with a newly-analysable SUT's verdict —
  ## but bumping anyway keeps the discipline uniform across all three
  ## macro-`error()` classes rather than special-casing this one).
  ##
  ## CR-2b (RFC-chapulin-hardening, Cluster 2 — Crash-totality):
  ## `classifyType`'s resolved-type-name text-match catch-all
  ## (`dsl_typebridge.nim`) no longer `error()`s at macro-expansion on an
  ## unsupported PARAMETER type — that aborted compilation before any proc
  ## body was walkable, so (unlike CR-2a) there was no statement to demote
  ## and no sound dummy `IRType`. It now classifies to an
  ## `itUninterp("__unsupported:" & s)` placeholder (mirroring the
  ## `__ownership:*` precedent); `allocateSym` raises the generic
  ## `SymexClassifiedDegradeError` carrier (CR-1c) with the new
  ## `feUnsupportedParamType` kind at parameter-allocation time — before the
  ## body is walked — forcing a WHOLE-RUN classified `sxUnknown` instead of a
  ## compile failure or a walk-time crash. No new exception type; reuses the
  ## CR-1c carrier and the `__ownership:`-style `itUninterp` idiom at a new
  ## site. Bump rotates the cache so no stale pre-CR-2b compile-failure state
  ## (there is none cached — a compile failure has no cache entry) confuses
  ## the new classified `sxUnknown` verdicts now reachable from previously
  ## uncompilable SUT param-type shapes.
  ##
  ## CR-2a (RFC-chapulin-hardening, Cluster 2 — Crash-totality): `parseExpr`'s
  ## expression-position catch-all (`dsl_parser.nim`) no longer `error()`s at
  ## macro-expansion on an unsupported NimNode `kind` — that aborted
  ## compilation outright, strictly worse than `sxUnknown`. It now registers a
  ## classified `sevError` (`feUnsupportedExprKind`), emits `mkUnsupported`
  ## into the preamble, and returns a type-correct dummy (`classifyType(n).ty`
  ## — resolvable regardless of `n.kind`), reusing the A7-S3
  ## `runeLen(symbolic)` degrade idiom. Sound via SND-1 (`of isUnsupported`
  ## taints `Path.uncertain`) — the dummy can never produce a false witness.
  ## Bump rotates the cache so no stale pre-CR-2a compile-failure state (there
  ## is none cached — a compile failure has no cache entry) confuses the new
  ## classified `sxUnknown` verdicts now reachable from previously-unreachable
  ## SUT shapes.
  ##
  ## CR-1c (RFC-chapulin-hardening, Cluster 2 — Crash-totality, ADR-0020):
  ## a final `except CatchableError` catch-all on the existing `runSymex` try
  ## now converts a genuinely UNANTICIPATED native exception — one that
  ## matched none of the specific arms (NEITHER a known construct-gap
  ## `Symex*Error` carrier, NOR `SymexClassifiedDegradeError`, NOR a
  ## `Z3Error`) and thus escaped the walker from any dispatch depth — into a
  ## classified `sxUnknown` carrying the DISTINCT `weInternalWalkerFault`
  ## kind, instead of crashing the process. Previously such a fault propagated
  ## uncaught out of `runSymex` entirely; now it resolves to a sound,
  ## classified `sxUnknown`. `Defect`-class raises (`doAssert` and friends)
  ## are NOT `CatchableError` and stay uncaught (crash-doctrine). Also adds
  ## the generic `SymexClassifiedDegradeError` carrier (for deliberate
  ## pre-classified degrades; CR-2b reuses it). Bump rotates the cache so no
  ## stale pre-CR-1c entry (from a run that would have crashed) masks the new
  ## classified verdict.
  ##
  ## CR-1b (RFC-chapulin-hardening, Cluster 2 — Crash-totality):
  ## tail-return-of-local fixed at lowering. A value-returning callee whose
  ## body binds a local `let` and implicitly returns an expression over it
  ## (`let hi = data[o] mod 256; hi + 1`) previously native-crashed with an
  ## uncaught `KeyError: key not found: hi` — the walker's `iekVar` env
  ## lookup was faithful, but the parser's `nnkStmtListExpr` arm (how
  ## semcheck presents the implicit `result = (let hi = ...; hi + 1)` RHS)
  ## took only the LAST child, silently discarding the leading `let` the
  ## tail expression depends on. The fix parses leading children into the
  ## existing `preamble` A-normalisation channel so the binding reaches the
  ## tail expression's `env` at walk time — a pure parser fix; `iekVar` is
  ## unchanged and unguarded (no soft-fail was introduced). Previously-
  ## crashing SUTs calling such a callee now resolve to a sound `sxSat`/
  ## `sxUnsat`; bump rotates the cache so no stale entry masks the
  ## newly-supported verdict.
  ## Prior (v41): CR-1a (RFC-chapulin-hardening, Cluster 2 — Crash-totality): bitwise
  ## `and`/`or`/`xor` where an operand is Z3-Int-sorted (`.len`/`.find`/
  ## `.indexOf`/`parseInt` — these are UNCONDITIONALLY svInt, never a
  ## BV-promotion choice) previously native-crashed with `ValueError:
  ## bitwise op on promoted Z3Int`. Now bridges the Int-sorted operand(s)
  ## to BV via `int2bv` (unsigned; these values are always non-negative)
  ## and dispatches through the existing BV bitwise path, producing a
  ## sound `sxSat`/`sxUnsat` instead of a crash. Previously-crashing SUTs
  ## using `and`/`or`/`xor` on a `.len`/`.find`/`.indexOf`/`parseInt`
  ## result now resolve; bump rotates the cache so no stale entry masks
  ## the newly-supported verdict. Existing `svBV*`-param bitwise tests are
  ## unaffected (that code path is untouched).
  ## Prior (v40): Phase 16 SND-2 (RFC-chapulin-hardening, Cluster 1, ADR-0019): `isAssume`
  ## distinct IR kind. `symexAssume(cond)` no longer lowers to `mkAssert`
  ## (byte-identical to `symexAssert`, which unconditionally forked an
  ## `AssertionDefect`) — it now conjoins `cond` into the path condition
  ## (filter/prune) WITHOUT forking the defect. The new `canonicalize`
  ## render tag (`St<Am:...>`, distinct from `isAssert`'s `St<At:...>`)
  ## changes cache keys for any SUT containing `symexAssume`, so the walker
  ## version rotates 39→40.
  ## A7-S3 (concrete runes/runeLen + symbolic degrade, walker v37, ADR-0017 Path B):
  ## `runeLen(lit)` → concrete numeral decoded in Nim at parse time (unicode.runeLen).
  ## `for r in lit.runes:` → static unroll: each rune bound to iterName as svInt.
  ## `runeLen(s)` / `for r in s.runes:` (symbolic s) → seZ3StringIncomplete (sxUnknown).
  ## This closes the A7 cluster and the Phase-16 RFC.
  ## (Prior: A7-S2 $r UTF-8 encoding "36"; A7-S1 Rune model "35"; A9 "34"; A8 "33".)
  ## Previously-cached results for Rune-`$`-typed SUTs are now stale; bump rotates.
  ## Path B is ADDITIVE — byte model and S-cluster tests are untouched.
  ## Prior (v35): A7-S1 (Unicode Rune codepoint model, walker v35, ADR-0017 Path B):
  ## `Rune` from std/unicode is now classified as `tInt(64, signed=true)` pinned
  ## [0, 0x10FFFF] (svInt with range constraints in initialPC). `ord(r)` is
  ## intercepted as identity; `Rune(intExpr)` coerces via nnkConv identity.
  ## Borrow comparison ops (==, !=, <, <=, >, >=) on Rune params as nnkCall
  ## are intercepted and lowered to direct Z3Int binops. Previously-cached
  ## sxUnknown results for Rune-typed SUTs are now stale; bump rotates the cache.
  ## Path B is ADDITIVE — the byte-faithful string model (ADR-0006, S-cluster) is
  ## completely untouched. Prior (v34): A9 (ASCII case-fold, walker v34): `toLowerAscii`/`toUpperAscii` now lower
  ## to a quantifier-free `seqMapBody` BV18-ITE fold (ADR-0015). `toLower`/
  ## `toUpper` (std/unicode) still degrade to sxUnknown. `iekStrToLower`/
  ## `iekStrToUpper` added to StrOpKinds; each carries the string operand in
  ## `strArgs[0]`. Previously-cached sxUnknown results for SUTs using
  ## `toLowerAscii`/`toUpperAscii` are now stale; bump rotates the cache.
  ## Prior (v33): A8 (radix formatting, walker v33): `toHex`/`toBin` on fixed-width BV int
  ## types (int8/16/32/64, uint8/16/32/64) now lower to an svString via a
  ## BV-nibble-extract + ITE digit-table encoding (quantifier-free, no hang).
  ## `toOct`, symbolic-len, and non-int operands degrade soundly to sxUnknown.
  ## `iekRadixFmt` added to StrOpKinds; strOp encodes `"<name>:<base>:<numDigits>"`.
  ## Previously-cached sxUnknown results for SUTs using toHex/toBin are now stale.
  ## Prior (v32): A3-S2a (tuple-yield inline iterators, walker v32): `for a, b in it():` now
  ## inlines when the iterator yields explicit tuple constructors `(e1, e2)`.
  ## Each loop variable binds to the corresponding positional tuple element.
  ## Non-constructor yields (indirect tuple var) and arity mismatches degrade
  ## soundly to sxUnknown (Invariant 3). Previously-cached sxUnknown results for
  ## SUTs with multi-var for-loops over direct iterators are now stale; bump
  ## rotates the cache.
  ## Prior (v31): A3 Slice 2 (augmented-assignment desugaring, walker v31): `<simpleVar>
  ## <op>= <rhs>` with `<op>=` ∈ {+=, -=, *=} now desugars to the same IR as
  ## the explicit `<var> = <var> <op> <rhs>` form. Previously these fell through
  ## to `isUnsupported` → `sxUnknown`. Previously-cached sxUnknown results for
  ## SUTs using augmented assign are now stale; bump rotates the cache.
  ## Non-simple LHS (field, index, other op) continues to degrade soundly
  ## (Invariant 3). No new IR nodes; reuses mkAssign/mkBinop.
  ## Prior (v30): A3 Slice 1 (ADR-0014): closure/inline iterator inlining. A `for x in
  ## it(args):` over a direct user-iterator call is now desugared at parse time
  ## by inlining the iterator body — exactly as Nim's own inline-iterator
  ## expansion. Produces only existing IR (isWhile/isIf/isLet/…), reuses the
  ## full walker including `isWhile` bounded-unroll. Previously-cached
  ## `sxUnknown` results for such SUTs (which routed through the `iekLambda`
  ## stub → `ceNotImplemented`) are now stale; bump rotates the cache. No new
  ## IR node; all pre-scans (return/break-continue/recursion/default-params)
  ## mechanized so no degradation is ever silent (Invariant 3).
  ## Prior (v29): A2 Slice 3 (ADR-0013): arm-specific field WRITE through a ref-to-variant
  ## pointee. `isDeref` now models `p.<armField>` on an `itVariant` pointee —
  ## materialise the disc heap, FieldDefect-fork the out-of-arm side (D1a) and
  ## bind an ite-chain over the matching arms' per-(arm,field) heaps
  ## (`__@<ord>__<field>` key, D1/D2); the witness serializer emits the active
  ## arm's observed fields (D5, `currentVariantHeaps`). Previously-cached
  ## `sxUnknown`/`heRefVariantUnsupported` results for such SUTs are now stale.
  ## Prior (v27): A2 Slice 1 (ADR-0013): discriminant read/write through a
  ## ref-to-variant pointee. `isDeref` and `isDerefWrite` handle `itVariant`
  ## pointees for the discriminant field and plain fields; `itMultiVariant`
  ## still raises (Slice 4 deferred). The disc heap `__@disc` key (@ prefix is a
  ## collision guard) and the disc-range disjunction (D4.5) were introduced.
  ## Prior (v26): R16-4 (Phase 16): signed integer arithmetic (+/-/*) on BV operands now
  ## forks an OverflowDefect raise path when the result may overflow (when
  ## `acOverflow in arithChecks`). Uses Z3 BV overflow predicates
  ## (addNoOverflow/addNoUnderflow/subNoOverflow/subNoUnderflow/mulNoOverflow/
  ## mulNoUnderflow) for exact signed-overflow detection. Unsigned BV wraps
  ## silently (no fork). svInt (unbounded) is skipped (BV predicates on Int
  ## hang Z3). The rhsHasInlineDefectFork guard in dsl_parser now also covers
  ## bAdd/bSub/bMul so `a < 100 and a+1 > 50` does not false-positive.
  ## Invalidates all "24" cache entries where acOverflow was on.
  ## R16-3 (Phase 16): div/mod-by-zero now forks a DivByZeroDefect raise path
  ## when the divisor may be zero (when `acDivByZero in arithChecks`). A short-
  ## circuit guard in dsl_parser (rhsHasInlineDefectFork, renamed from
  ## rhsHasConvFloatToInt) prevents false positives when div/mod appears in the
  ## RHS of `and`/`or` guarded by e.g. `b != 0`. Also adds DivByZeroDefect and
  ## OverflowDefect to the exception hierarchy table (exn_hierarchy.nim) so
  ## `except DivByZeroDefect:` correctly catches the raise fork. Invalidates
  ## all "23" cache entries where acDivByZero was on (the new fork would fire).
  ## R16-2b (Phase 16): float→int conv in and/or short-circuit RHS now forced
  ## to the guarded path (even when rhsPreamble is empty) via rhsHasInlineDefectFork
  ## predicate. Fixes false positive: guarded int(x) in x>3.0 and x<4.0 and
  ## int(x)==3 no longer reports sxRaised(RangeDefect). Invalidates all "22"
  ## entries that cached a wrong sxRaised verdict for such programs.
  ## R16-2 (Phase 16): float→int conversion now forks a RangeDefect raise path
  ## for out-of-range/NaN/Inf operands (when `acRange in arithChecks`). A run
  ## under "21" that used int(f)/int32(f) would NOT have this raise path; under
  ## "22" it may surface sxRaised(RangeDefect). Invalidates all "21" entries so
  ## no stale pre-R16-2 verdict is served.
  ## R16-1 (Phase 16 ADR-0011): adds `arithChecks` (set[ArithCheck]) to the
  ## cache key (`;ac=`). Two runs differing only in `arithChecks` would produce
  ## the same key under "20"; bumping to "21" ensures they diverge correctly and
  ## invalidates all "20" entries so no stale pre-R16-1 key is served.
  ## D1c (Phase 16): models `and`/`or` short-circuit; removes FieldDefect /
  ## IndexDefect / NilAccessDefect false positive on guarded RHS sub-exprs.
  ## Parser desugars `a and b` / `a or b` (when b has a non-empty preamble)
  ## into an `isLet` + `isIf` bool-temp guard so the RHS preamble only runs
  ## when the LHS value demands it. Old "19" cache entries for programs using
  ## guarded `and`/`or` had WRONG verdicts (sxRaised where sxSat is correct)
  ## and must be invalidated.
  ## D1a (Phase 16): defect targets (IndexDefect, FieldDefect, AssertionDefect,
  ## NilAccessDefect) now route through `routeRaise`, returning `sxRaised` with
  ## `raisedTypeId`/`raisedWitness` instead of `sxSat` with `witness`. Old cache
  ## entries for defect targets are INVALID (wrong status + wrong field names) and
  ## must be invalidated. "19" rotation ensures no stale sxSat entries survive.
  ## A5 (Phase 16): model `classify(f)` → `FloatClass` and `copySign(x, y)` in
  ## `lowerMathCall` (runtime_floats.nim). `classify` lowers to a `svBV64`
  ## ite-chain over the shipped FP predicates (isNaN/isInf/isZero/isSubnormal/
  ## isNegative) yielding the FloatClass ordinal; `probeProto` returns a matching
  ## svBV64 so the enum-ordinal literal in `classify(f) == fcNan` lowers BV-side
  ## (single-theory — avoids the int↔BV `int2bv(bv2int …)` F5 hang). `copySign`
  ## is `ite(isNegative(y), neg(abs(x)), abs(x))`. `nextafter` stays
  ## `feUnsupportedOp` (no SMT-LIB FP-theory primitive — documented bound).
  ## VERDICT-ADDITIVE: programs using classify/copySign were `sxUnknown` under
  ## "17" and are now `sxSat`/`sxUnsat`; stale "17" cache entries for such
  ## programs are WRONG (sxUnknown cached, now a real verdict). renderAsChoices
  ## unchanged at "4": no new witness shape (the classify result is an ordinary
  ## BV64 integer witness via the normal extraction path).
  ##
  ## Previous (17): CR-21 fix (Phase 15): `isCall` arg-lowering now drains `parseIntRaiseConds`
  ## after the argument loop. Previously, if any actual argument expression
  ## contained a `parseInt(s)` call, the accumulated raise predicates were
  ## DROPPED (never forked into ValueError raise paths). The callee dispatch
  ## proceeded as if parseInt always succeeded → false-safe for non-digit inputs.
  ## Fix: add `parseIntRaiseConds = @[]` threadvar reset + call
  ## `drainParseIntRaises(pd, w)` after `drainPendingLowerEffects`; wrap the
  ## callee dispatch in a `for p in drainParseIntRaises(pd, w):` loop so raise
  ## paths surface correctly. Stale "16" cache entries for procs that call a
  ## helper with a parseInt-containing arg are WRONG (missing raise paths).
  ## renderAsChoicesVersion: unchanged at "4" (the raise-path witness is an
  ## existing sxRaised shape; no format change).
  ##
  ## Previous (16): CR-19 fix (Phase 15): `classifyFieldType` now correctly handles `ref
  ## PRIMITIVE` fields (e.g. `p: ref int` as a field of an object param).
  ## Previously the inline `ref T` arm matched any `nnkSym` inner type —
  ## including primitive builtins like `int` — and produced a named-tuple
  ## placeholder (`tRef(tTuple([],"int"))`, sort `Ref_int__`). The deref
  ## site's `dElemTy` produced `tInt(64,true)` (sort `Ref_i64_s`); the sort
  ## mismatch caused Z3SortMismatchError → sxUnknown for all `h.p[]` /
  ## `h.p[]=v` programs where `p: ref int` is an object field. Fix: gate the
  ## placeholder arm on `isObjectTypeSym` (struct getImpl returns nnkObjectTy)
  ## so primitive pointees fall through to `classifyType(ty)` → `tRef(tInt(64,
  ## true))`, matching `dElemTy` exactly. The Z3 sort names are now
  ## byte-identical; sxUnknown → sxSat for those programs. Stale "15" cache
  ## entries for such programs are WRONG (sxUnknown cached, now sxSat).
  ## renderAsChoicesVersion: unchanged at "4" (the rendered int witness value
  ## is the same int64 via the normal BV64 extraction path).
  ##
  ## Previous (15): CR-22 fix (Phase 15): scoped assert-expansion detection in
  ## `parseStmtInner`.  Previously `findAssertFailsCond` was called on the
  ## entire enclosing `nnkStmtList`, replacing the WHOLE list with the
  ## assert-raise IR and silently dropping any sibling statements (e.g.
  ## `symexTarget` label calls).  Now the detection is scoped to the
  ## `nnkPragmaBlock` node that IS the assert expansion; sibling statements
  ## are parsed and preserved in order.  Procs mixing `symexTarget` labels
  ## with `doAssert` now surface BOTH the label's `sfSat` AND the assert's
  ## `sfRaised(AssertionDefect)` findings; previously only `sfRaised` was
  ## produced.  Stale v14 cache entries for such mixed procs are WRONG
  ## (label finding absent) — the bump to "15" invalidates them.
  ##
  ## Previous (14): Phase 15 F5-probeproto fix. `probeProto`'s
  ## `iekConvFloatToInt` arm returns a matching BV sentinel (svBV32 for
  ## convWidth==32, svBV64 otherwise).
  ## Stale "13" cache entries whose `int(f)/int32(f)`-vs-literal subterms
  ## were encoded with the bv2int wrap or the wrong-width literal are now
  ## invalid (the literal's Z3 representation changes from svInt to svBV64/
  ## svBV32). renderAsChoicesVersion unchanged at "4": the rendered Nim
  ## integer witness value is extracted by `readInt` regardless of BV width.
  ## - "13" — Phase 15 F5-hang-regression fix. `iekConvFloatToInt` int64 case now
  ## returns `svBV64` directly (symmetric with int32 → svBV32), dropping
  ## the anomalous `bvToZ3Int` wrap that produced `bv2int(fp.to.sbv f)` as
  ## a Z3Int. With the old code, `isDerefWrite`'s `svInt → BV64` coercion
  ## then wrapped it in `int2bv`, giving `int2bv(bv2int(fp.to.sbv f))` as
  ## the stored heap value — a mixed Int+BV+FP round-trip that could cause
  ## Z3 to hang on ordering goals (`q[] > k`). Stale "12" entries whose
  ## `int(f)` result was `svInt` are now invalid (the int64 witness
  ## representation changes from an unbounded-Int to a BV64 term).
  ## renderAsChoicesVersion: unchanged at "4". The float→int64 witness is
  ## extracted by `readInt`/the integer rendering path, which reads the
  ## witness value as a Nim int64 regardless of whether the internal term
  ## was svInt or svBV64 — the rendered int64 choice is identical. Only the
  ## Z3 term representation changes, not the serialised witness shape.
  ## - "12" — Phase 15 re-review bump (S-1 through S-4, NI-1, NI-2, D-3).
  ## `drainPendingLowerEffects` consolidation: every lower()/lowerBool()
  ## call site in walk now seeds caller-heap threadvars and drains both
  ## the float→int bound sink and the closure exit-heap uniformly. Arms
  ## fixed: isIf (per-branch re-seed), isWhile, isReturn, isCall, isAssert,
  ## isDerefWrite (+ BV reconciliation after svInt drain), isVariantReassignSymbolic,
  ## isIndex (seq + static-array). applyClosureGround liveRefs union-merge
  ## (true set-union replacing "take longest" heuristic). D-3: reconcileFloat
  ## helper extracted from cmpFloat. Stale "11" entries are invalid because
  ## the drain pattern changes which heap/float-bound constraints are in play
  ## for almost every walk arm — cached verdicts are unsound until rotation.
  ## Bumped by maintainers whenever the walker's semantics shift in a
  ## witness-affecting way. Participates in `symexCacheKey` so old
  ## persisted witnesses become invisible after a walker semantic
  ## change.
  ##
  ## - "1" — Phases 0-10 baseline (variants lowered to flat tuples,
  ##   default(Object) stub for variant witnesses).
  ## - "2" — Phase 11 cycles 1-12: variants as first-class itVariant,
  ##   walker forks at field access, tFieldDefect target added.
  ## - "3" — Phase 11 deferral #5 closed: plain (non-recCase) fields
  ##   shared across arms (allocated once, not per-arm prefixed),
  ##   surviving `obj.kind = X` reassignment. Witness path layout for
  ##   plain fields moved from `<base>.@<tag>.<field>` to
  ##   `<base>.<field>`.
  ## - "5" — Phase 15 Cluster F (float) close-out (cycle F8). Float
  ##   support landed across F1–F7: itFloat32/itFloat64 + svFloat32/
  ##   svFloat64 type-bridge, IEEE literals/arith/compare, int<->float
  ##   conversions (rmRNE / rmRTZ), std/math FP-native ops + predicates
  ##   (iekMathCall), and eval-side bit-exact witness extraction
  ##   (float64Vals/float32Vals). Float SUTs were parser-erroring or
  ##   producing stub witnesses under "4", so no stale "4" entry can
  ##   falsely re-hydrate; a single bump at Cluster F close-out per
  ##   v2 Invariant 1 rotates the cache for the multi-cluster session.
  ## - "6" — Phase 15 Cluster S (full strings) close-out (cycle S11).
  ##   String support landed across S1–S10a: byte-faithful Z3 String
  ##   model (≤0xFF char-range constraint), len/index/slice/high,
  ##   find/contains/startsWith/endsWith, replace/split/join, regex
  ##   match, concat, bytes, and `$int`/`parseInt` int<->string. S11
  ##   classifies the immutable-string mutations (`s[i] = c`, `s.add`)
  ##   as `seUnsupportedStringOp`. A single bump at Cluster S close-out
  ##   rotates the cache so any "5"-era string verdict re-solves under
  ##   the now-complete string semantics. (S10b — the parseInt
  ##   raises-path — is deferred to post-E1 and will carry its own bump
  ##   when it lands.)
  ## - "7" — Phase 15 Cluster E (exceptions) close-out (cycle E7).
  ##   Exception support landed across E1–E6: `raise`/`try`/`except`/
  ##   `finally` IR + walker semantics, the `sxRaised` verdict path
  ##   (`cacheKeyRaised(typeId)`), first-match handler resolution with
  ##   subtype catch over the static exn hierarchy + dynamic user-exn
  ##   hierarchy (E4/E4a), inter-procedural raise propagation, finally
  ##   composition on both exit paths (finally-raises-replaces), and
  ##   `Defect` modeling (`sxRaised{isDefect}` + `defectExclusions`).
  ##   A single bump at Cluster E close-out rotates the cache so any
  ##   "6"-era verdict re-solves under the now-complete exception
  ##   semantics. (E8 — `getCurrentException` — is additive under "7".)
  ## - "8" — Phase 15 Cluster G (generics) close-out (cycle G10).
  ##   Generics support landed across G1a–G8: parse-time monomorphization
  ##   keyed by an ADR-0008 D2 instantiation key (`instKeyFor` — fixes the
  ##   bare-name `ctx.procs` collision so two instantiations of one generic
  ##   register as distinct `ProcSig`s), an instantiation cap
  ##   (`maxInstantiationsPerProc`, default 64 → `geInstantiationCapped`),
  ##   `distinct T` as a fresh uninterpreted sort with a ground eject-pin
  ##   round-trip (G4) and SymVal-level borrow semantics (G5), concept
  ##   constraints validated parse-time against a stdlib membership table
  ##   (G6, `geConceptViolation`), `static[T]` params folded into the
  ##   instantiation key via per-instantiation bodyHash (G7), and
  ##   order-independent multi-param keys (G8). A single bump at Cluster G
  ##   close-out rotates the cache so any "7"-era verdict re-solves under
  ##   the now-complete generics semantics.
  ## - "9" — Phase 15 Cluster C (closures + procs-as-values) close-out
  ##   (cycle C6). Closure support landed across C1–C5: net-new
  ##   `iekLambda`/`iekClosureCall` IR + `svClosure` (site key + captured
  ##   `svTuple` env + per-site uninterpreted `funcSym`), closure
  ##   CONSTRUCTION (C2a env snapshot + `currentClosureSyms` funcSym memo),
  ##   closure CALL via the GROUND per-sub-path axiom `implies(branch_conds,
  ##   funcSym(env,args) == v_i)` (C2b — never a `∀env,args` quantifier, the
  ##   G4 hang lesson), top-level procs-as-values as unit-env closures (C3),
  ##   DSL `filter`/`map` HOFs over `seq[T]` (C4 — bounded inline path +
  ##   `mapArray` symbolic path), and nominal-for-site + structural-for-env
  ##   closure equality via the net-new `svTupleEq` (C5). A single bump at
  ##   Cluster C close-out rotates the cache so any "8"-era verdict re-solves
  ##   under the now-complete closure semantics.
  ## - "10" — Phase 15 Cluster R (ref/ptr aliasing via logical heap) close-out
  ##   (cycle R12 — the FINAL Phase 15 cluster bump). Heap support landed across
  ##   R1–R11b: per-pointee-type `Ref_<typeId>` uninterpreted address sort +
  ##   per-path `Z3Array[Ref_T, T]` logical heap (ADR-0010), GROUND
  ##   `select`/`store` deref reads/writes (R1/R3/R4 — never a `∀addr`
  ##   quantifier, the G4 hang lesson), fresh-`new` distinctness + non-nil
  ##   freshness (R2), the `nil_<typeId>` const + NilAccessDefect fork under
  ##   `tNilAccess()` (R5), field-split `ref object` heaps with alias-observable
  ##   field writes (R6), let-alias chains (R7), `ptr T` deref + `hePtrFamily`
  ##   hint (R8), recursive `ref object` walks halting at the heap-depth budget
  ##   (R9/R10, `heDepthExhausted`), and `cast[ptr]` classification
  ##   (`heUnsafeCast`, R11). R12 adds the heap-snapshot witness FORMAT (see the
  ##   `renderAsChoicesVersion` `"3"` note) and bumps the walker version so any
  ##   "9"-era verdict re-solves under the now-complete heap semantics. Cluster
  ##   R is the FINAL cluster.
  ## - "11" — Phase 15 CR-2 consolidated code-review fix bump. CR-1 (closure
  ##   heap write-back merge — false-UNSAT fix), CR-3 (float→int domain bounds —
  ##   unsound witness fix), CR-4 (int32 → svBV32 correct-width fix), CR-5
  ##   (closure liveRefs seeding — spurious aliasing fix), and CR-6 (mixed-float
  ##   compare crash fix) all changed the walker's verdict-producing semantics.
  ##   A single consolidated bump at CR-2 close-out rotates the cache so any
  ##   "10"-era verdict re-solves under the corrected semantics.
  ##
  ## RFC-chapulin-hardening R14 (CRITICAL soundness fix): 62→63. The
  ## `mkGuardedWhile` do-while rotation (landed as part of R1B, 61) re-ran a
  ## short-circuit while-guard's hoisted preamble as a TRAILING statement in
  ## the loop body (`<body>; <guardPre>`). `walkBlock` (runtime.nim) stops
  ## processing a block's remaining statements once a statement returns zero
  ## paths — exactly what `continue` does (siphons the path into
  ## `continuePaths`, returns `@[]`) — so a `continue` silently skipped the
  ## guard-refresh, the guard temp `sc` went stale, and the NEXT guard check
  ## ran against OLD loop-variable state: a false verdict (confirmed repro: a
  ## `continue` inside `while i < s.len and s[i] != 'z': inc i; continue`).
  ## `mkGuardedWhile` is DELETED and replaced by `mkShortCircuitWhile`
  ## (`dsl_parser.nim`), which PREFERS desugaring the short-circuit `and` at
  ## the LOOP level instead of hoisting a guard temp: `while (A and B): body`
  ## (B carrying the inline defect fork, e.g. `s[i]`) becomes `while A: <B's
  ## preamble>; if not B: break; body`. B is lowered INSIDE the body, entered
  ## only when guard A holds, so B's inline fault forks with A already in the
  ## path condition — sound "for free" by loop semantics, and continue-safe
  ## by construction (`continue` jumps to the top of `while A`, re-evaluating
  ## A and re-running B's preamble exactly like Nim does).
  ##
  ## A guard that is not a clean `and`-split (a plain guard whose parse
  ## hoists a preamble for ANY reason — not necessarily a short-circuit
  ## fault; e.g. `(a div b) > i` semchecks to a trivial `nnkStmtListExpr`
  ## wrapper that alone hoists a no-op preamble statement — an `or`-guard
  ## with a fault, or a fault nested inside the `and`'s own LHS) falls back
  ## to the pre-R14 do-while rotation (`mkRotatedGuardWhile`, the former
  ## `mkGuardedWhile` guarded path, kept as a controlled fallback) whenever
  ## the loop body PROVABLY contains no `continue` (`hasContinueShallow`) —
  ## the rotation is only unsound when a `continue` can skip its trailing
  ## refresh, so once that is ruled out structurally it is safe. Only when
  ## the body DOES contain a `continue` AND no clean and-split is available
  ## does this emit a classified `feUnsupportedOp` sound-degrade (`sxUnknown`)
  ## instead of ever risking a stale-guard false verdict. (An earlier
  ## iteration of this fix degraded ANY guard needing D1c-style hoisting,
  ## regardless of `continue`-safety — caught by `tsymex_r1_draingap.nim`'s
  ## `whileDivZero` regressing from `sxRaised` to a false `sxUnknown`; fixed
  ## before landing by adding the `hasContinueShallow` gate.)
  ## Verdict-surface change: any SUT whose `while`-guard's short-circuit RHS
  ## carries an inline defect fork AND whose body contains a `continue` moves
  ## from a possible false `sxUnknown`/false verdict to the correct one; the
  ## rare or-with-fault / nested-fault guard shapes WITH a `continue` in the
  ## body move from the old (silently wrong in that case) guarded rotation to
  ## an honest `sxUnknown` degrade — the same shapes WITHOUT a `continue`
  ## keep computing the correct real verdict via the rotation fallback, byte-
  ## identical to pre-R14 behaviour. `renderAsChoicesVersion` STAYS "7" — no new
  ## witness shape, only a verdict-correctness fix.
  ##
  ## Round-6 B7-rider (2026-08-16/17, ADR-0028 Leg 1 + Leg 2 — closes the B7
  ## exit-gate BLOCKER A): 86→87. LEG 1: `tryRecognizeScanIdiom`(Q1/B0)/
  ## `tryRecognizeScanPairIdiom`(B3)/`tryRecognizeAccumulatingScan`(B4)/
  ## `tryRecognizePairLoopIdiom`(B6) — `dsl_parser.nim` — WIDENED their
  ## receiver gate from itString-only to also accept a string-backed
  ## `seq[byte]` receiver (`ctx.stringBackedParams`, B1's shared classifier,
  ## consulted via the new shared `scanReceiverOk`/`scanDelimiterChar`); the
  ## delimiter gate widened in lockstep to accept a byte-range literal
  ## (`0'u8`/`byte(0)`/`0x00`, mapped to its char value) alongside the
  ## original char literal. `collectStringBackedByteSeqParams`'s own
  ## candidate walk — previously Q1-shape-only — now tries all four shape
  ## predicates per loop, closing a real gap: chapulin's actual
  ## `readCString`/`readOptions` shapes are B4/B6-shaped, never Q1-shaped, so
  ## their `seq[byte]` params were never classified string-backed at all
  ## regardless of how the four recognizers' own gates were widened. A NEW
  ## one-level call trace (mirroring `collectIntOffsetParamsImpl`'s own
  ## "wrapper" promotion) closes a companion composability gap: `runtime.nim`'s
  ## `isCall` arm binds a caller's lowered argument value directly into the
  ## callee's env with no representation bridge (`calleeEnv[formal.name] =
  ## argVals[i]`) — unlike `IRParam.isIntOffset` (int/BV are fungible via a
  ## proto), itString and itSeq are different Z3 sorts with no lossless
  ## reinterpretation, so a caller whose own top-level `seq[byte]` param has
  ## no qualifying loop of its own (the scan lives entirely inside a callee
  ## it invokes) now ALSO gets classified string-backed in its own scope, so
  ## its argument lowers as `svString` from entry, matching what the callee's
  ## inlined body expects. Verdict-surface change: a `seq[byte]` receiver
  ## through any of the four recognizer shapes moves from an unrecognized
  ## k-unroll (`sxUnknown` once the trip count exceeds budget) to the SAME
  ## real closed-form verdict an equivalent `string` receiver already gets.
  ##
  ## LEG 2 (companion char-widening witness-corruption bug, root-caused
  ## while landing this rider): the chapulin handoff's own hypothesis
  ## ("witness EXTRACTION corrupts") was investigated and found INCORRECT —
  ## `evalStrBytes`/`getStringContents` (the B4-rider extraction chokepoint)
  ## faithfully report whatever Z3's model actually contains; the real
  ## defect is a PARSE-TIME MODELING GAP, one call-site removed from
  ## extraction entirely. `char` is not a member of `intTyNames` and was
  ## never mapped by `normalizeIntTyName` the way `byte` is — so
  ## `isIntFamilyName("char")` was FALSE, and a widening conversion off a
  ## char (`uint16(s[i])`, the TFTP opcode-dispatch header-read shape)
  ## fell through `dsl_parser.nim`'s `nnkConv` arm to its bare
  ## `parseExpr(operand, ...)` pass-through — SILENTLY DROPPING the
  ## conversion, exactly the class of bug B2 itself fixed for narrowing/
  ## reinterpret conversions, just for a source type B2 never covered.
  ## Isolated repro (`let hi = uint16(s[0]); let lo = uint16(s[1]); let
  ## combined = (hi shl 8) or lo; combined == 0x4142'u16`): with the
  ## conversion dropped, `hi`/`lo`/`combined` all stayed 8-bit (`svBV8`) —
  ## Nim's own DECLARED 16-bit type on the `let` bindings notwithstanding
  ## (`isLet`'s walker arm binds whatever `lower()` returns for the RHS,
  ## with NO width coercion for a non-literal expression). Comparing an
  ## 8-bit `combined` to the 16-bit literal `0x4142'u16` truncated the
  ## literal to its low byte (`0x42`) at the literal-shaping step
  ## (`coerceIntLit`), so the CHECKED property silently degenerated to `lo
  ## == 0x42` with `hi` COMPLETELY UNCONSTRAINED. `sxSat` was technically
  ## correct (`'A','B'` genuinely satisfies the real, intended property),
  ## but the reported witness reflected Z3's free (don't-care) choice for
  ## `hi`'s underlying byte — confirmed empirically: the reported witness
  ## (`s[0] == 189` in one observed run) does NOT reproduce `combined ==
  ## 0x4142` when replayed through the real widen+shl+or expression, while
  ## a genuine solution (`s == "AB"`) does. Fix (`dsl_parser.nim`,
  ## `normalizeIntTyName`): `char` now normalizes to `"uint8"`, the SAME
  ## treatment `byte` already gets — `char` is ordinally an 8-bit UNSIGNED
  ## value (never sign-extends) under a distinct (non-alias) type name, so
  ## this is semantically exact, not an approximation. Every existing
  ## `isIntFamilyName`/`intTyWidth`/`intTySigned` call site now handles
  ## `char` for free: `uint16(<char>)` WIDENS (zero-extends) through B2's
  ## existing `iekConvIntWidth`; `char(<byte>)`/`char(<uint8>)` normalize
  ## to the same width+signedness on both sides and fall to the existing
  ## harmless identity pass-through (a `byte`↔`char` reinterpretation is
  ## bit-identical); `char(<a wider int>)` NARROWS and correctly
  ## classified-declines, mirroring `byte`'s own narrowing decline.
  ## Verdict-surface change (genuine, not merely cosmetic — this is why
  ## LEG 2 shares LEG 1's walker bump rather than only bumping
  ## `renderAsChoicesVersion`): a property whose truth genuinely depends on
  ## a char-widened value's FULL width — reachable and unreachable cases
  ## alike — was being checked at a silently truncated 8-bit width; both a
  ## false-negative (a real property, provable only through information
  ## the truncation discarded, wrongly declining) and the false-witness
  ## symptom this repro pins are instances of the same underlying gap.
  ## `renderAsChoicesVersion` bumps in lockstep, 10→11 (see above) — content
  ## for every affected already-`sxSat` witness changes from Z3's
  ## previously-free don't-care byte to the value the (now-sound) proof
  ## actually depends on.

const symexCacheKeyPrefix* = symexCacheKeyPrefixFor(symexWalkerVersion)
  ## RFC-0016 INT-34. What every key this build writes starts with.

proc canonicalize*(t: IRType): string =
  if t.isNil:
    return "Ty<nil>"
  case t.kind
  of itInt:
    # Issue #162: the declared bounds are part of the type's identity for
    # caching. Two programs differing only in a field's `range[lo..hi]` have
    # genuinely different verdicts, and this is the only encoding a FIELD's
    # bounds reach — `canonicalize(IRParam)`'s `;range=` covers params alone.
    # Absent bounds encode to nothing, so every pre-#162 key is unchanged.
    #
    # Issue #163 (rev item 1): `enumName` renders too, mirroring
    # `itTuple`'s own `objectName` treatment (the conservative default this
    # field's review round specifies for a witness-facing nominal-identity
    # field: the walker never reads the name, so no known verdict depends on
    # it, but rendering it costs nothing and forecloses any future doubt —
    # e.g. a generic/overload-dispatch mechanism someday keying off an
    # `itInt`'s origin type name). A bare Nim identifier can never contain
    # any of this encoding's reserved sigils (`<`/`>`/`;`/`:`), so no
    # escaping is needed — the same reasoning `distinctName`/`objectName`
    # rely on just below. Absent (the default "") encodes to nothing, so
    # every pre-existing key (every enum-free `itInt`, and every #162-era
    # key from before this field existed) is unchanged.
    # RFC-0005 S8am: `isChar` renders too, same "cheap, forecloses future
    # doubt" default as `enumName` just above -- see `IRType.isChar`'s own
    # field doc. Absent (the default `false`) encodes to nothing, so every
    # pre-existing key (every `itInt` that is not a Nim `char`) is unchanged.
    "Ty<I:" & $t.width & ":" & (if t.signed: "s" else: "u") &
      (if t.hasRange: ":r[" & $t.rangeLo & "," & $t.rangeHi & "]" else: "") &
      (if t.enumName.len > 0: ":e[" & t.enumName & "]" else: "") &
      (if t.isChar: ":c" else: "") &
      (if t.enumRange: ":er" else: "") &   # RFC-0005 S8bv: as `isChar`
      (if t.enumOrds.len > 0: ":eo" & $t.enumOrds else: "") & ">"   # INT-84
  of itBool:
    "Ty<B>"
  of itString:
    "Ty<S>"
  of itUninterp:
    "Ty<U:" & t.uninterpName &
      (if t.uninterpRefKey.len > 0: ":rk=" & t.uninterpRefKey else: "") & ">"
  # RFC-0016 INT-77: a float range's bounds by their bits (a decimal
  # rendering need not read back as the same float). Absent, nothing: every
  # earlier float key is unchanged.
  of itFloat32, itFloat64:
    "Ty<F" & (if t.kind == itFloat32: "32" else: "64") &
      (if t.floatRange:
         ":r[" & toHex(cast[uint64](t.floatLo)) & "," &
           toHex(cast[uint64](t.floatHi)) & "]"
       else: "") & ">"
  of itDistinct:
    # Phase 15 G4: nominal distinct-name + recursive base encoding. The
    # name is the type wall identity; the base recurses (nested chains).
    # RFC-0016 HRV-81f: a set element's probed borrowed `==`/`hash`; absent
    # when false, so every pre-existing key is unchanged.
    "Ty<D:" & t.distinctName & ":" & canonicalize(t.distinctBase) &
      (if t.distinctStdEq: ":stdeq" else: "") & ">"
  of itRef:   ## Phase 15 R1a: ref + recursive pointee. Distinct tag from ptr.
    # RFC-0016 HRV-81i: a set element's probed identity `hash`; absent when
    # false, so every pre-existing key is unchanged.
    "Ty<Rf:" & canonicalize(t.refPointeeTy) &
      (if t.refAddrHash: ":addrhash" else: "") & ">"
  of itPtr:   ## Phase 15 R1a: ptr + recursive pointee.
    "Ty<Pt:" & canonicalize(t.ptrPointeeTy) & ">"
  of itTuple:
    # Positional encoding: field order is significant; field-name
    # spelling is encoded only when present (named tuples / object
    # field accessors), since renaming an anonymous-tuple field is
    # by definition a no-op but renaming a named field changes
    # `iekField` lookups.
    var parts: seq[string]
    for i in 0 ..< t.fields.len:
      let nm = if i < t.fieldNames.len: t.fieldNames[i] else: ""
      parts.add nm & "=" & canonicalize(t.fields[i])
    # RFC-0005 S8bh (item 3): a hierarchy type's chain and field owners
    # key its sort and heaps; absent for a type without `of`, so every
    # pre-existing key is unchanged.
    let inh =
      if t.inheritChain.len == 0 and t.ownedFieldNames.len == 0: ""
      else: ":inh=[" & t.inheritChain.join(",") & "];own=[" &
            t.ownedFieldNames.join(",") & "|" & t.ownedFieldIds.join(",") & "]"
    # RFC-0016 HRV-81e: a record set element's probed structural `==`
    # (`recStdEq`); absent when false, so every pre-existing key is unchanged.
    let stdEq = if t.recStdEq: ":stdeq" else: ""
    "Ty<T:" & t.objectName & ":" & parts.join(";") & inh & stdEq & ">"
  of itArray:
    # RFC-0005 S8am: `lo` renders too (same "cheap, forecloses future
    # doubt" default as `IRType.lo`'s own field doc) -- absent (the
    # default 0) encodes to nothing, so every pre-existing key (every
    # zero-based array) is unchanged.
    "Ty<A:" & $t.size & ":" & canonicalize(t.elemTy) &
      (if t.lo != 0: ":lo=" & $t.lo else: "") & ">"
  of itSeq:
    "Ty<Sq:" & canonicalize(t.seqElemTy) &
      (if t.seqDeque: ":deque" else: "") & ">"   # PRC-42c: a seq's key is unchanged
  of itTable:
    "Ty<Tb:" & canonicalize(t.tabKeyTy) & ";" & canonicalize(t.tabValTy) &
      (case t.tabFlavor    # PRC-42b: a plain table's key is unchanged
       of tfPlain: ""
       of tfOrdered: (if t.tabOrdSet: ":ordset" else: ":ordered")
       of tfCount: ":count") & ">"
  of itSet:
    "Ty<Se:" & canonicalize(t.setElemTy) & ">"
  of itBitSet:   ## RFC-0005 S8bq: Nim's builtin `set[T]`
    "Ty<BS:" & canonicalize(t.bsElemTy) & ">"
  of itVariant:
    var plainParts: seq[string]
    for i in 0 ..< t.vPlainFieldNames.len:
      plainParts.add t.vPlainFieldNames[i] & "=" &
                     canonicalize(t.vPlainFieldTypes[i])
    var armParts: seq[string]
    for arm in t.vArms:
      var fParts: seq[string]
      for i in 0 ..< arm.fieldNames.len:
        fParts.add arm.fieldNames[i] & "=" & canonicalize(arm.fieldTypes[i])
      armParts.add $arm.tagOrdinal & ":" & arm.tagName &
                   (if arm.isElse: ":else" else: "") &
                   ":[" & fParts.join(";") & "]"
    # Phase 14 A2: encode `vDiscTags` so two variants with the same
    # of-arms but different else-coverage hash differently.
    var ordParts: seq[string]
    for dt in t.vDiscTags: ordParts.add dt.name & "=" & $dt.ord
    "Ty<Vr:" & t.vObjectName &
      ";plain=[" & plainParts.join(";") & "]" &
      ";disc=" & t.vDiscName & "=" & canonicalize(t.vDiscTy) &
      ";dtags=[" & ordParts.join(",") & "]" &
      ";[" & armParts.join(",") & "]" &
      # RFC-0005 S8bn (item 8): a case-object hierarchy's chain and owners
      # key its sort and heaps; absent for a variant without `of`.
      (if t.vInheritChain.len == 0: ""
       else: ";inh=[" & t.vInheritChain.join(",") & "];own=[" &
             t.vOwnedFieldNames.join(",") & "|" &
             t.vOwnedFieldIds.join(",") & "]") &
      # RFC-0016 PRC-07 B: a type with lifetime hooks carries no union image.
      (if t.vNoCopyMem: ";nocopymem" else: "") & ">"
  of itMultiVariant:
    # Phase 14 (ADR-0003 D1). Distinct prefix `MVr:` and distinct
    # axis-grouped format `;axes=[...]` ensure cache keys do not
    # collide with single-axis `itVariant` keys.
    var plainParts: seq[string]
    for i in 0 ..< t.mvPlainFieldNames.len:
      plainParts.add t.mvPlainFieldNames[i] & "=" &
                     canonicalize(t.mvPlainFieldTypes[i])
    var axisParts: seq[string]
    for ax in t.mvAxes:
      var armParts: seq[string]
      for arm in ax.arms:
        var fParts: seq[string]
        for i in 0 ..< arm.fieldNames.len:
          fParts.add arm.fieldNames[i] & "=" &
                     canonicalize(arm.fieldTypes[i])
        armParts.add $arm.tagOrdinal & ":" & arm.tagName &
                     (if arm.isElse: ":else" else: "") &
                     ":[" & fParts.join(";") & "]"
      var ordParts: seq[string]
      for dt in ax.discTags: ordParts.add dt.name & "=" & $dt.ord
      axisParts.add "axis(" & ax.discName & "=" & canonicalize(ax.discTy) &
                    ";dtags=[" & ordParts.join(",") & "]" &
                    # RFC-0016 PRC-NESTVAR: a nested axis names its parent.
                    (if ax.parentTags.len > 0:
                       ";under=" & $ax.parentAxis & ":" & $ax.parentTags
                     else: "") &
                    ";[" & armParts.join(",") & "])"
    "Ty<MVr:" & t.mvObjectName &
      ";plain=[" & plainParts.join(";") & "]" &
      ";axes=[" & axisParts.join(";") & "]" &
      # RFC-0016 PRC-NESTVAR-f: a type with lifetime hooks carries no byte
      # image (absent for a plain-bits type, so its key does not move).
      (if t.mvNoCopyMem: ";nocopymem" else: "") & ">"

# ---- Local-name rewriting ---------------------------------------------------
#
# Local let/assign names are encoded positionally so renames don't
# invalidate witnesses. `LocalEnv` walks the IR in declaration order
# (depth-first, syntactic) and assigns each `let` the next `$N` slot;
# every later `iekVar` that refers to a local gets rewritten through
# the same map. Free variables (params, top-level callees) are
# encoded by their original name — they're part of the program's
# external surface, not internal.
type LocalEnv = ref object
  slots: Table[string, int]   # original-name → de-Bruijn-style slot id
  next:  int

proc newLocalEnv(): LocalEnv =
  LocalEnv(slots: initTable[string, int](), next: 0)

proc bindLocal(env: LocalEnv, name: string): int =
  result = env.next
  env.slots[name] = result
  inc env.next

proc lookupLocal(env: LocalEnv, name: string): string =
  if name in env.slots:
    "$" & $env.slots[name]
  else:
    name  # free — encode by original name

proc varLocKeys(locs: seq[VarLoc]; env: LocalEnv): seq[string] =
  ## RFC-0005 S8bs. Where each copy-in/copy-out argument came from
  ## (`IRStmt.cVarLocs`; RFC-0005 S8bu: `IRExpr.ccVarLocs` too) decides
  ## whether the walk binds its formal to an address cell, so it keys the
  ## call.
  for l in locs:
    var steps: seq[string]
    for st in l.path:
      steps.add(if st.startsWith("["): "[" & lookupLocal(env, st[1 .. ^1])
                else: st)
    result.add lookupLocal(env, l.temp) & "@" & lookupLocal(env, l.root) &
               "/" & steps.join("/") & ":" & l.mode

# ---- IRExpr -----------------------------------------------------------------

proc binopTag(op: IRBinop): string =
  case op
  of bAdd: "+"
  of bSub: "-"
  of bMul: "*"
  of bDiv: "/"
  of bMod: "%"
  of bAnd: "&"
  of bOr:  "|"
  of bXor: "^"
  of bShl: "<<"
  of bShr: ">>"
  of bEq:  "=="
  of bNe:  "!="
  of bLt:  "<"
  of bLe:  "<="
  of bGt:  ">"
  of bGe:  ">="

proc unopTag(op: IRUnop): string =
  case op
  of uNot: "!"
  of uNeg: "~"

proc canonicalize(s: IRStmt, env: LocalEnv): string  ## fwd: Phase 15 C1
  ## (iekLambda folds its body's canonical form — mutual with the stmt arm).

proc canonicalize(e: IRExpr, env: LocalEnv): string =
  if e.isNil: return "Ex<nil>"
  case e.kind
  of iekIntLit:    "Ex<IL:" & $e.ival & ">"
  of iekFloatLit:  "Ex<FL:" & $e.fwidth & ":" & $e.fval & ">"
  of iekConvIntToFloat: "Ex<CIF:" & $e.convWidth & ":" & canonicalize(e.convOperand, env) & ">"
  of iekConvFloatToInt:
    # RFC-0005 S8g: signedness and a range target's bounds change the model.
    "Ex<CFI:" & $e.convWidth & ":" & $e.convSigned & ":" &
      (if e.convHasRange: $e.convLo & ".." & $e.convHi else: "-") & ":" &
      (if e.convSite.len > 0: e.convSite & ":" else: "") &
      canonicalize(e.convOperand, env) & ">"
  of iekConvIntWidth:
    # Round-6 B2. Every field that changes the encoding (source/target width
    # AND signedness — signedness picks zero- vs sign-extend, and steers the
    # result's own `signed` flag) is part of the key so two conversions that
    # differ only in signedness never collide.
    # RFC-0005 S8i: a `range` target's bounds change the model.
    "Ex<CIW:" & $e.ciwSrcWidth & ":" & $e.ciwSrcSigned & ":" &
      $e.ciwTgtWidth & ":" & $e.ciwTgtSigned & ":" &
      (if e.ciwHasRange: $e.ciwLo & ".." & $e.ciwHi & ":" else: "") &
      (if e.ciwHoley: "h:" else: "") &   # RFC-0016 INT-84
      canonicalize(e.ciwOperand, env) & ">"
  of iekConvFloatRange:
    # RFC-0016 int6: the bounds by their bits (a float's `$` rounds).
    "Ex<CFR:" & $e.cfrWidth & ":" & toHex(cast[uint64](e.cfrLo)) & "," &
      toHex(cast[uint64](e.cfrHi)) & ":" & canonicalize(e.cfrOperand, env) & ">"
  of iekConvIntReinterpret:
    # A1 adjudication: width + target signedness are both part of the key
    # (mirrors iekConvIntWidth) so a signed vs. unsigned reinterpret of the
    # same operand never collides.
    "Ex<CIR:" & $e.cirWidth & ":" & $e.cirTgtSigned & ":" &
      canonicalize(e.cirOperand, env) & ">"
  of iekMathCall:
    var parts: seq[string]
    for a in e.mathArgs: parts.add canonicalize(a, env)
    "Ex<MC:" & e.mathOp & ":" & parts.join(",") & ">"
  of iekBoolLit:   "Ex<BL:" & $e.bval & ">"
  of iekVar:
    # RFC-0005 S8bw: a global's declared type decides the value its unwritten
    # parts hold, so it is part of the program's form.
    if e.vGlobalTy == nil: "Ex<V:" & lookupLocal(env, e.vname) & ">"
    else: "Ex<V:" & lookupLocal(env, e.vname) & ":" &
            canonicalize(e.vGlobalTy) & (if e.vCopy: ":copy" else: "") & ">"
  of iekBinop:
    "Ex<Bn:" & binopTag(e.bop) & ";" &
      (if e.bsite.len > 0: e.bsite & ";" else: "") &
      (if e.bFloatChecks != {}: "@fc" & $e.bFloatChecks & ";" else: "") &
      (if e.bSiteDispatch: "@sd;" else: "") &   ## RFC-0016 HRV-07h
      canonicalize(e.lhs, env) & ";" & canonicalize(e.rhs, env) & ">"
  of iekUnop:
    "Ex<Un:" & unopTag(e.uop) & ";" &
      (if e.usite.len > 0: e.usite & ";" else: "") &
      canonicalize(e.operand, env) & ">"
  of iekBorrowOp:   ## Phase 15 G5: the distinct name + base op + operands
                    ## content-address the borrow distinctly.
    "Ex<Bw:" & (if e.borrowDistinctTy == nil: ""
                else: $e.borrowDistinctTy) & ";" & binopTag(e.borrowOp) & ";" &
      $e.borrowReturnsDistinct & ";" &
      (if e.borrowUnsigned > 0: "u" & $e.borrowUnsigned & ";" else: "") &
      (if e.borrowSite.len > 0: e.borrowSite & ";" else: "") &
      canonicalize(e.borrowLhs, env) & ";" & canonicalize(e.borrowRhs, env) & ">"
  of iekField:
    "Ex<F:" & $e.fieldIx & ";" & canonicalize(e.obj, env) & ">"
  of iekIndex:
    "Ex<Ix:" & canonicalize(e.arr, env) & ";" &
      canonicalize(e.idx, env) & ">"
  of iekArrayLit:
    var parts: seq[string]
    for x in e.lelems: parts.add canonicalize(x, env)
    "Ex<AL:" & canonicalize(e.lelemTy) & ";[" & parts.join(",") & "]>"
  of iekTupleLit:
    # RFC-chapulin-hardening P1. Distinct `TL:` prefix so a tuple literal
    # never cache-collides with `AL:` (array) or `SeqLit:` (seq) content-
    # addressing, even if the argument lists happened to canonicalize
    # identically otherwise.
    var parts: seq[string]
    for x in e.telems: parts.add canonicalize(x, env)
    "Ex<TL:" & canonicalize(e.ttupleTy) & ";[" & parts.join(",") & "]>"
  of iekVariantLit:
    # Round-6 A1. Distinct `VL:` prefix (never collides with `TL:`/`AL:`);
    # the tag ordinal is part of the key so two constructions of the same
    # variant type at different literal tags never cache-collide.
    var armParts: seq[string]
    for x in e.vlArmFields: armParts.add canonicalize(x, env)
    var plainParts: seq[string]
    for x in e.vlPlainFields: plainParts.add canonicalize(x, env)
    # RFC-0016 HRV-07e: a symbolic discriminator and its tag set
    let symDisc =
      if e.vlDiscExpr == nil: ""
      else: ";?" & canonicalize(e.vlDiscExpr, env) & "{" &
            e.vlTagSet.join(",") & "}"
    "Ex<VL:" & canonicalize(e.vlVariantTy) & ";" & $e.vlTagOrd & symDisc &
      ";[" & armParts.join(",") & "];[" & plainParts.join(",") & "]" &
      (if e.vlZeroFilled: "Z" else: "") & ">"
  of iekMultiVariantLit:
    # RFC-0005 S8p. Distinct `MVL:` prefix; every axis's tag is in the key.
    var axisParts: seq[string]
    for ai, t in e.mvlAxisTags:
      var fs: seq[string]
      for x in e.mvlAxisFields[ai]: fs.add canonicalize(x, env)
      # RFC-0016 HRV-07c: a symbolic discriminator is keyed by its expr
      let tk = if ai < e.mvlAxisDiscs.len and e.mvlAxisDiscs[ai] != nil:
                 "?" & canonicalize(e.mvlAxisDiscs[ai], env)
               else: $t
      axisParts.add tk & ":[" & fs.join(",") & "]"
    var plainParts: seq[string]
    for x in e.mvlPlainFields: plainParts.add canonicalize(x, env)
    "Ex<MVL:" & canonicalize(e.mvlTy) & ";[" & axisParts.join(";") & "];[" &
      plainParts.join(",") & "]" & (if e.mvlZeroFilled: "Z" else: "") & ">"
  of iekVariantFieldSet:
    # RFC-0005 S8s. Distinct `VFS:` prefix; the arm tags are in the key.
    var tags: seq[string]
    for t in e.vfsTags: tags.add $t
    "Ex<VFS:" & canonicalize(e.vfsRecv, env) & "." & e.vfsFieldName & ";[" &
      tags.join(",") & "];" & canonicalize(e.vfsVal, env) & ">"
  of iekSeqLen:    "Ex<SL:" & canonicalize(e.lenObj, env) & ">"
  of iekSeqSlice:  "Ex<SSL:" & canonicalize(e.ssBase, env) & ":" &
                   canonicalize(e.ssLo, env) & ":" &
                   canonicalize(e.ssHi, env) &
                   (if e.ssView: ":view" else: "") & ">"   ## v67; S8bu
  of iekSeqSplice: "Ex<SSP:" & canonicalize(e.spBase, env) & ":" &
                   canonicalize(e.spAt, env) & ":" &
                   canonicalize(e.spPart, env) & ">"   ## RFC-0005 S8bu
  of iekSeqConcat: "Ex<SCC:" & canonicalize(e.scLeft, env) & ":" &
                   canonicalize(e.scRight, env) &
                   (if e.scAppend: ":app" else: "") & ">"   ## RFC-0016 INT-80, HRV-85g
  of iekStrLit:    "Ex<S:" & e.sval.escape & ">"
  of iekContains:
    "Ex<C:" & canonicalize(e.container, env) & ";" &
      canonicalize(e.key, env) & ">"
  of iekTabRemovedSince:   # RFC-0005 S8bx (item 4)
    (if e.trHeld: "Ex<THd:" elif e.trMoved: "Ex<TMv:"   ## RFC-0016 PRC-05n
     else: "Ex<TRm:") &   ## RFC-0016 PRC-05m
      canonicalize(e.trCur, env) & ";" &
      canonicalize(e.trBase, env) & ">"
  of iekSeqAdd, iekSetIncl, iekSetExcl, iekTableDel:
    "Ex<" & $e.kind & ":" & canonicalize(e.mutRecv, env) & ";" &
      canonicalize(e.mutArg, env) & ">"
  of iekSeqDel:
    (if e.delShift: "Ex<SqDs:" else: "Ex<SqD:") &
      canonicalize(e.delSeq, env) & ";" &
      canonicalize(e.delIdx, env) & ">"
  of iekSeqInsert:
    "Ex<SqI" & (if e.insGrow: "g:" else: ":") &
      canonicalize(e.insSeq, env) & ";" &
      canonicalize(e.insVal, env) & ";" &
      canonicalize(e.insIdx, env) & ">"
  of iekSeqPop:    "Ex<SqP:" & canonicalize(e.popSeq, env) & ">"
  of iekTableSet:
    "Ex<TS:" & canonicalize(e.tabRecv, env) & ";" &
      canonicalize(e.tabKey, env) & ";" &
      canonicalize(e.tabVal, env) & ">"
  of StrOpKinds:
    # Phase 15 Cluster S (S1). Canonical tag keys on the IR kind + op name +
    # operands so distinct string ops get distinct content-addressed cache keys.
    var parts: seq[string]
    for a in e.strArgs: parts.add canonicalize(a, env)
    "Ex<St:" & $e.kind & ":" & e.strOp & ":[" & parts.join(",") & "]>"
  of iekGetCurrentExn:    "Ex<GCE>"      ## Phase 15 E8
  of iekGetCurrentExnMsg: "Ex<GCEM>"     ## Phase 15 E8
  of iekGetCurrentExnCell: "Ex<GCEC>"    ## RFC-0016 PRC-38h
  of iekInFlightExnOf:                   ## RFC-0016 PRC-38b, PRC-38c
    "Ex<GCEO:" & e.exnOfTy &
      (if e.exnOfSlot.len > 0: ";as=" & lookupLocal(env, e.exnOfSlot)
       else: "") & (if e.exnOfExact: ";exact" else: "") & ">"
  of iekLambda:                          ## Phase 15 C1 (ADR-0009 D3/D8): the
                                         ## site key + capture names + concrete
                                         ## param types content-address the
                                         ## lambda; the body is folded in so two
                                         ## site-colliding-but-different bodies
                                         ## (re-indented edits aside) differ.
    var caps = e.lambdaCaptures
    var ptys: seq[string]
    for p in e.lambdaParams: ptys.add canonicalize(p.ty)
    "Ex<Lam:site=" & $e.lambdaSite.siteHash & "/" & $e.lambdaSite.declOrder &
      ";caps=[" & caps.join(",") & "];params=[" & ptys.join(",") & "]" &
      ";byref=[" & e.lambdaMutCaptures.join(",") & "]" &   ## RFC-0005 S9
      ";retTy=" & canonicalize(e.lambdaRetTy) &
      ";body=" & canonicalize(e.lambdaBody, env) &
      # RFC-0005 S8bh: the effect summary (the alias bodies derive from the
      # body; their pairs, the local-pointer flags and the reach do not).
      ";alias=" & $e.lambdaAliasPairs & ";ptrLocal=" & $e.lambdaPtrLocal &
      ";outer=[" & e.lambdaOuter.join(",") & "]" &
      ";frame=" & e.lambdaFrameKey & ">"   ## RFC-0016 HRV-07h
  of iekClosureCall:                     ## Phase 15 C1: distinct partition from
                                         ## an isCall to the same name (Cn:) so a
                                         ## proc-valued-variable call never
                                         ## cache-collides with a named call.
    var argKeys: seq[string]
    for a in e.ccArgs: argKeys.add canonicalize(a, env)
    # RFC-0005 S8bh: the call's `var`/`addr` effects.
    var vts: seq[string]
    for t in e.ccVarTys: vts.add(if t.isNil: "-" else: canonicalize(t))
    # RFC-0005 S8bu: and where its arguments came from (`ccVarLocs`).
    "Ex<CC:" & e.ccCallee & "(" & argKeys.join(",") & ")" &
      ";var=[" & vts.join(",") & "];alias=" & $e.ccAlias &
      ";addr=" & $e.ccAddrArgs & ";touch=[" & e.ccTouch.join(",") & "]" &
      (if e.ccVarPtrSafe.len > 0: ";vps=" & $e.ccVarPtrSafe else: "") &
      (if e.ccRetTy.isNil: "" else: ";ret=" & canonicalize(e.ccRetTy)) &
      ";locs=[" & varLocKeys(e.ccVarLocs, env).join(",") & "]>"
  of iekSeqLit:                          ## Phase 15 C4
    var es: seq[string]
    for c in e.seqLitElems: es.add canonicalize(c, env)
    "Ex<SeqLit:" & canonicalize(e.seqLitElemTy) & ":[" & es.join(",") & "]>"
  of iekHofCall:                         ## Phase 15 C4
    let initKey = if e.hofInit != nil: canonicalize(e.hofInit, env) else: "_"
    "Ex<Hof:" & e.hofOp & ":" & canonicalize(e.hofSeq, env) & ":" &
      (if e.hofClosure != nil: canonicalize(e.hofClosure, env) else: "_") &
      ":" & initKey & ":" &
      canonicalize(e.hofRetElemTy) & ">"
  of iekNil:                             ## Phase 15 R5
    "Ex<Nil:" & canonicalize(e.nilPointee) & ">"
  of iekZeroValue:                       ## RFC-0005 S8u
    "Ex<Zero:" & canonicalize(e.zvTy) &
      (if e.zvCap != 0: ":slots:" & $e.zvCap else: "") &   ## W-19h
      (if e.zvCapVar.len > 0: ":size:" & e.zvCapVar else: "") & ">"   ## PRC-05m
  of iekSeqNew:                          ## RFC-0005 S8bc, S8bi
    "Ex<SeqNew:" & canonicalize(e.snElemTy) & ":" &
      (if e.snZeroed: "zero" else: "uninit") &
      (if e.snOfCap: ":cap:" else: ":len:") & canonicalize(e.snArg, env) & ">"
  of iekPtrCast:                         ## RFC-0016 INT-83
    "Ex<PtrCast:" & canonicalize(e.pcTy) & ":" & canonicalize(e.pcArg, env) & ">"
  of iekBitSet:                          ## RFC-0005 S8bq
    var parts: seq[string]
    for a in e.bsArgs: parts.add canonicalize(a, env)
    "Ex<BitSet:" & $e.bsOp & ":" & canonicalize(e.bsSetTy) & ":" &
      parts.join(",") & ">"

# ---- IRStmt -----------------------------------------------------------------

proc canonicalize(s: IRStmt, env: LocalEnv): string =
  if s.isNil: return "St<nil>"
  case s.kind
  of isBlock:
    # RFC-0005 S8m: a labelled block (a break target) binds its label like a
    # local, so the canonical form is independent of the synth counter.
    let lbl = if s.blkLabel.len > 0: "$" & $bindLocal(env, "@blk:" & s.blkLabel) & ":"
              else: ""
    var parts: seq[string]
    for x in s.stmts: parts.add canonicalize(x, env)
    # RFC-0016 W1-d2c: a routine body's arithmetic scope is part of its meaning.
    let ar = if s.blkArith.claims: "@" & keyText(s.blkArith) & ":" else: ""
    # RFC-0016 PRC-07: the checks a routine body is compiled with are its meaning.
    let ck = if s.blkScoped: "@on" & $s.blkOn & ":" else: ""
    "St<Bk:" & lbl & ar & ck & "["& parts.join(",") & "]>"
  of isIf:
    var parts: seq[string]
    for br in s.branches:
      parts.add "(" & canonicalize(br.cond, env) & "=>" &
        canonicalize(br.body, env) & ")"
    # RFC-0005 S8w: a joined short-circuit guard walks to one path where a
    # plain `if` walks to two, so the flag is part of the statement's
    # identity (`Ij`).
    (if s.ifJoin: "St<Ij:[" elif s.ifValue: "St<Iv:[" else: "St<If:[") & parts.join(",") & "];else=" &
      canonicalize(s.elseBody, env) & ">"
  of isLet:
    let slot = bindLocal(env, s.lname)
    # RFC-0016 PRC-05j: a `var` copy (`Lv`) and a `let` (`Lt`) walk apart.
    # RFC-0016 HRV-79p: a `var` copy of a plain formal (`Ld`) is stamped
    # with its capacity.
    (if s.lDupFormal: "St<Ld:$" elif s.lIsVarCopy: "St<Lv:$"
     else: "St<Lt:$") & $slot & ":" &
      canonicalize(s.lty) & "=" & canonicalize(s.lvalue, env) & ">"
  of isAssign:
    # RFC-0016 K9e: no `;aty=` -- a range target's check is the value's own
    # conversion, rendered with it.
    "St<As:" & lookupLocal(env, s.aname) & "=" &
      canonicalize(s.avalue, env) &
      # RFC-0016 HRV-79o S4: the move analysis' decision, when the parse
      # made one (`amUnknown` keeps the old bytes).
      (case s.aMove
       of amUnknown: ""
       of amCopy: ";mv=c"
       of amSink: ";mv=s") & ">"
  of isWhile:
    "St<W:" & canonicalize(s.wcond, env) & ";body=" &
      canonicalize(s.wbody, env) & ">"
  of isBreak:
    if s.brkLabel.len > 0: "St<Br:" & lookupLocal(env, "@blk:" & s.brkLabel) & ">"
    else: "St<Bk>"
  of isContinue: "St<Co>"
  of isReturn:
    "St<R:" & canonicalize(s.retExpr, env) & ">"
  of isCall:
    var args: seq[string]
    for a in s.cargs: args.add canonicalize(a, env)
    let retSlot =
      if s.retName.len > 0: "$" & $bindLocal(env, s.retName)
      else: ""
    # #163 slice 4: `;inert=` rides right after `;opaque=` — two programs
    # differing only in whether the walker treats an opaque call as inert
    # must not share a cache entry (the field changes the VERDICT: dropping
    # the taint can turn `sxUnknown` into `sxRaised`/`sxSat`).
    # RFC-0005 S8an: the guarded roots change the verdict (a callee that
    # touches one declines), so they key the call.
    var guards: seq[string]
    for g in s.cGuardRoots: guards.add lookupLocal(env, g)
    # RFC-0005 S8bs: where a copy-in/copy-out argument came from decides
    # whether the walk binds its formal to an address cell.
    let locs = varLocKeys(s.cVarLocs, env)
    # RFC-0005 S8bx (item 3): an mpairs view aliased to its table in the
    # callee changes what the callee reads, so it keys the call.
    var views: seq[string]
    for a in s.cViewAliases:
      views.add $a.viewArg & ":" & $a.tabArg & ":" & lookupLocal(env, a.keyName) &
        ":" & a.tabField &
        (if a.viewName.len > 0: ":" & lookupLocal(env, a.viewName) else: "") &
        (if a.byAddr: ":byaddr" else: "") &   ## RFC-0016 PRC-05l
        # RFC-0016 PRC-05n: the loop's gone state passes to the callee.
        (if a.goneName.len > 0:
           ":gone=" & lookupLocal(env, a.goneName) & ":len=" &
             lookupLocal(env, a.lenName)
         else: "")
    # RFC-0016 PRC-05n step 4d: the loop's simulated trace decides the
    # callee's removal fork, with the iteration it is read at.
    for t in s.cViewTraces:
      var st: seq[string]
      for x in t.states:
        st.add $x.iter & "/" & x.present.join(",") & "/" & $x.holds & "/" &
          $x.held & "/" & $x.reset
      views.add "trace" & $t.alias & ":" & lookupLocal(env, t.ivName) & ":" &
        $t.strs & ":" & $t.keyBool & ":" & st.join(";")
    # RFC-0016 PRC-05l-b: whether a formal a view may be handed on to is the
    # same location or a copy decides what the callee reads through it.
    for f in s.cFormalPass:
      views.add "pass" & $f.arg & (if f.byAddr: ":byaddr" else: ":copy")
    "St<Cl:" & s.callee & ";opaque=" & $s.opaque & ";inert=" & $s.opaqueInert &
      ";ret=" & retSlot &
      ";retTy=" & canonicalize(s.retTy) & ";args=[" & args.join(",") & "]" &
      (if guards.len > 0: ";guard=[" & guards.join(",") & "]" else: "") &
      (if locs.len > 0: ";locs=[" & locs.join(",") & "]" else: "") &
      # RFC-0005 S8as: an inert opaque call's effect summary rebinds the
      # names it lists, so it changes the verdict.
      (if s.opaqueHavoc.len > 0: ";havoc=[" & s.opaqueHavoc.join(",") & "]"
       else: "") &
      # RFC-0005 S8ax: the heaps it havocs, the raises it forks and the
      # defect check change the verdict too.
      (if s.opaqueHeapTys.len > 0:
         block:
           var hs: seq[string]
           for h in s.opaqueHeapTys: hs.add canonicalize(h)
           ";heaps=[" & hs.join(",") & "]"
       else: "") &
      (if s.opaqueHeapAll: ";heapAll" else: "") &
      (if s.opaqueRaises.len > 0: ";raises=[" & s.opaqueRaises.join(",") & "]"
       else: "") &
      (if s.opaqueUndefined != {}:   # RFC-0016 K10b
         ";undef=" & $ubMaskOf(s.opaqueUndefined)
       else: "") &
      (if s.opaqueUndefinedVia.len > 0:   # RFC-0016 W3-z R7
         ";undefFixed=" & $ubMaskOf(s.opaqueUndefinedFixed) &
           ";via=[" & s.opaqueUndefinedVia.join(",") & "]"
       else: "") &
      (if s.opaqueDefects.len > 0:   # RFC-0005 S8be
         ";defects=[" & s.opaqueDefects.join(",") & "]"
       else: "") &
      (if s.opaqueWhy.len > 0: ";why=" & s.opaqueWhy else: "") &
      # RFC-0005 S8bn: whether a `var` actual may be a pointer's target
      # changes the verdict (a deref in the callee declines or not).
      (if s.cVarPtrSafe.len > 0: ";vps=" & $s.cVarPtrSafe else: "") &
      (if views.len > 0: ";view=[" & views.join(",") & "]" else: "") & ">"
  of isIndex:
    let retSlot = "$" & $bindLocal(env, s.ixRetName)
    # RFC-0005 S8z: an array's first index changes which element a read
    # selects, so it is part of the key (`;lo=`, only when nonzero: every
    # key that has none stays byte-identical).
    "St<Ix:" & retSlot & "=" & canonicalize(s.ixArr, env) &
      "[" & canonicalize(s.ixIdx, env) & "];ety=" &
      canonicalize(s.ixElemTy) &
      (if s.ixLo != 0: ";lo=" & $s.ixLo else: "") &
      (if s.ixCheckOnly: ";check" else: "") &   # RFC-0005 S8bw
      (if s.ixUnchecked: ";raw" else: "") & ">"   # RFC-0016 PRC-07
  of isIndexAssign:
    # N14 (RFC-chapulin-hardening bucket-2). Distinct `IxA:` prefix (never
    # collides with `Ix:`'s read-side content-address) — `xs[i] = v` and
    # `let r = xs[i]` have DIFFERENT verdict semantics (one mutates the env
    # binding, one only reads it), mirroring the `At:`/`Am:` and `VR:`/
    # `VRS:` distinct-tag discipline elsewhere in this proc. `iaRecvName`
    # uses `lookupLocal` (an EXISTING binding being rebound), not
    # `bindLocal` (`isIndex`'s `ixRetName` is a fresh let-name instead).
    "St<IxA:" & lookupLocal(env, s.iaRecvName) & "[" &
      canonicalize(s.iaIdx, env) & "]=" & canonicalize(s.iaVal, env) &
      (if s.iaLo != 0: ";lo=" & $s.iaLo else: "") &
      (if s.iaUnchecked: ";raw" else: "") &
      (if s.iaEntryLen.len > 0: ";el=" & lookupLocal(env, s.iaEntryLen)
       else: "") &
      (case s.iaElemHook
       of ehUnknown: ""
       of ehPlain: ";eh=p"
       of ehPlainPtr: ";eh=r"
       of ehHooked: ";eh=h") & ">"
  of isTabKeys:
    # RFC-0005 S8bc (item 6). Distinct `TK:` prefix; the bound key sequence
    # is a fresh name (`bindLocal`), the table a content-addressed operand.
    let retSlot = "$" & $bindLocal(env, s.tkRetName)
    "St<TK:" & retSlot & "=" & canonicalize(s.tkRecv, env) & ";kty=" &
      canonicalize(s.tkKeyTy) & ">"
  of isSetLen:
    # RFC-0005 S8bl (item 1). Distinct `SL:` prefix; the resized value is a
    # fresh name (`bindLocal`), the operands content-addressed.
    let slSlot = "$" & $bindLocal(env, s.slRetName)
    "St<SL:" & slSlot & "=" & canonicalize(s.slBase, env) & "," &
      canonicalize(s.slLen, env) & ";ty=" & canonicalize(s.slTy) &
      (if s.slFresh: ";fresh" else: "") &
      (if s.slUninit: ";uninit" else: "") & ">"
  of isSeqPop:
    # N14. Distinct `SqP:` prefix; both operand NAMES are content-addressed
    # via `lookupLocal`/`bindLocal` exactly like `isIndexAssign`/`isIndex`
    # (`spRecvName` rebinds an EXISTING binding, `spRetName` is a fresh one).
    let retSlot = "$" & $bindLocal(env, s.spRetName)
    "St<SqP:" & retSlot & "=" & lookupLocal(env, s.spRecvName) & ".pop()>"
  of isVariantField:
    let retSlot = "$" & $bindLocal(env, s.vfRetName)
    var tags = ""
    for t in s.vfMatchingTags: tags.add $t & ","
    "St<VF:" & retSlot & "=" & canonicalize(s.vfRecv, env) & "." &
      s.vfFieldName & ";fty=" & canonicalize(s.vfFieldTy) &
      ";tags=[" & tags & "]>"
  of isVariantReassign:
    "St<VR:" & lookupLocal(env, s.vrObjName) & ".kind=" &
      $s.vrNewTag & ":" & s.vrTagName & ";br=" & $s.vrBranches &
      ";m=" & $s.vrMode & ">"
  of isVariantReassignSymbolic:
    # Phase 14 A4a: distinct prefix `VRS:` so cache keys can't
    # collide with static-tag `VR:` entries.
    "St<VRS:" & lookupLocal(env, s.vrsObjName) & "." &
      (if s.vrsDiscName.len == 0: "kind" else: s.vrsDiscName) &
      "=" & canonicalize(s.vrsRhs, env) & ";br=" & $s.vrsBranches &
      ";m=" & $s.vrsMode & ">"
  of isVariantConstructSym:
    # Round-6 A3 (ADR-0029). Distinct `VCS:` prefix (never collides with
    # `VRS:`/`VL:`). `vcsLoc` is DELIBERATELY excluded — it is pure
    # diagnostic metadata (a source location string for a walk-time decline
    # message), and the cache key is defined to be "stable across builds
    # (no source locations, ...)"; two logically-identical constructs at
    # different call sites already differ via `vcsResultVar`'s bound slot
    # and every operand below, so omitting `vcsLoc` costs no precision.
    let slot = bindLocal(env, s.vcsResultVar)
    var tagParts: seq[string]
    for t in s.vcsTagSet: tagParts.add $t
    var plainParts: seq[string]
    for x in s.vcsPlainFields: plainParts.add canonicalize(x, env)
    "St<VCS:$" & $slot & "=" & canonicalize(s.vcsVariantTy) & ";disc=" &
      canonicalize(s.vcsDiscExpr, env) & ";tags=[" & tagParts.join(",") &
      "];plain=[" & plainParts.join(",") & "]>"
  of isAssert:
    "St<At:" & canonicalize(s.acond, env) & ">"
  of isAssume:
    # Phase 16 SND-2 (round-2 finding): MUST be a distinct tag from `isAssert`
    # (`At:`) — `symexAssert(c)` and `symexAssume(c)` on the same `c` have
    # DIFFERENT verdict semantics (assert forks an AssertionDefect search;
    # assume never does), so sharing a cache-key tag would let one serve a
    # stale/wrong verdict for the other. Mirrors the `VR:`/`VRS:` and `Nw:`/
    # `Dr:` distinct-tag discipline above.
    "St<Am:" & canonicalize(s.acond, env) & ">"
  of isTargetLabel:
    "St<Tg:" & s.tname.escape & ">"
  of isRaise:
    # Phase 15 E1. Content-address by type + reraise flag + message.
    # RFC-0016 HRV-21b: a raise of a handler's binding names its slot.
    "St<Rs:" & s.raiseTypeId.escape & ";rr=" & $s.raiseIsReraise & ";msg=" &
      canonicalize(s.raiseMsg, env) &
      (if s.raiseCell != nil: ";cell=" & canonicalize(s.raiseCell, env)
       else: "") &                              # RFC-0016 PRC-38h
      (if s.raiseSlot.len > 0: ";as=" & lookupLocal(env, s.raiseSlot)
       else: "") &
      (if s.raiseCrash: ";crash" else: "") & ">"   # RFC-0016 HRV-07g
  of isTry:
    var hs: seq[string]
    for h in s.tryHandlers:
      # RFC-0016 HRV-21b: the slot a handler holds its exception in.
      let slot = if h.bindSlot.len > 0: ";as=$" & $bindLocal(env, h.bindSlot)
                 else: ""
      hs.add "(" & h.typeIds.join("|").escape & slot & "=>" &
        canonicalize(h.body, env) & ")"
    "St<Ty:body=" & canonicalize(s.tryBody, env) & ";h=[" & hs.join(",") &
      "];fin=" & canonicalize(s.tryFinally, env) & ">"
  of isDeref:
    # Phase 15 R1a. Content-address by family + pointee type + ptr expr; the
    # fresh let-name binds a new slot. Distinct tag from `isNew` (Nw).
    let slot = bindLocal(env, s.dRetName)
    "St<Dr:$" & $slot & ";fam=" & (if s.dPtrFamily: "ptr" else: "ref") &
      ";fld=" & s.dField & (if s.dCell: ";cell" else: "") &   # RFC-0005 S8an
      ";ety=" & canonicalize(s.dElemTy) &
      ";p=" & canonicalize(s.dPtr, env) & ">"
  of isNew:
    # RFC-0005 S8ax: an address cell names its local (a slot, or the
    # free name).
    let ofLocal = if s.nAddrOf.len > 0: ";of=" & canonicalize(mkVar(s.nAddrOf), env)
                  else: ""
    # RFC-0005 S8be: an element cell's index.
    let ofIdx = if s.nAddrIdx != nil: ";ix=" & canonicalize(s.nAddrIdx, env)
                else: ""
    # RFC-0005 S8bo: a field cell's arm field.
    let ofFld = if s.nAddrField.len > 0: ";fld=" & s.nAddrField else: ""
    # RFC-0016 PRC-07: a constructor's unzeroed allocation.
    let ofUninit = if s.nUninit: ";uninit" else: ""
    # RFC-0016 INT-93: an address into a local's own frame slot.
    let ofFrame = if s.nFrame: ";frame=" & $s.nFrameOff else: ""
    let slot = bindLocal(env, s.nRetName)
    "St<Nw:$" & $slot & ";ty=" & canonicalize(s.nRefTy) & ofLocal & ofIdx &
      ofFld & ofUninit & ofFrame & ">"
  of isDerefWrite:
    # Phase 15 R3. Content-address by family + pointee type + ptr expr + RHS.
    # No fresh let-name is bound (a write, not a read).
    "St<Dw:fam=" & (if s.dwPtrFamily: "ptr" else: "ref") &
      ";fld=" & s.dwField & (if s.dwInit: ";init" else: "") &   # RFC-0005 S8l
      (if s.dwCell: ";cell" else: "") &                          # RFC-0005 S8an
      (if s.dwInPlace: ";inplace" else: "") &                    # RFC-0005 S8ca
      ";ety=" & canonicalize(s.dwElemTy) &
      ";p=" & canonicalize(s.dwPtr, env) &
      ";v=" & canonicalize(s.dwValue, env) & ">"
  of isUnsupported:
    # RFC-0005 S1b: the node's classified kind is content-addressed alongside
    # the reason -- once S4-S6 reclassify, the kind alone decides the node's
    # `DegradeClass` (and so the verdict), so two nodes differing only in
    # kind must never share a cache entry.
    "St<Un:" & $s.unKind & ";" & s.reason.escape &
      (if s.unHalt: ";halt" else: "") &   # RFC-0016 INT-76
      (if s.unHidden.len > 0: ";hid=" & s.unHidden.join(",") else: "") & ">"   # HRV-22
  of isUndefined:
    "St<Ud:" & $s.udKind & ";" & s.udSite.escape & ">"
  of isUnsafeCast:
    # Phase 15 R11. Content-address by the routed pointer-materialisation reason.
    "St<Uc:" & s.ucReason.escape & ">"

# ---- Top-level overloads ---------------------------------------------------

proc canonicalize*(e: IRExpr): string =
  canonicalize(e, newLocalEnv())

proc canonicalize*(s: IRStmt): string =
  canonicalize(s, newLocalEnv())

# ---- IRParam ---------------------------------------------------------------

proc canonicalize*(p: IRParam): string =
  # Params live at the program's external boundary — their *position*
  # is the witness's identity (witness[0], witness[1], …), and their
  # *type* matters for encoding. The name is part of the program's
  # source-level surface; renaming a param doesn't affect the
  # witness's structural validity, so it's excluded from the canonical
  # form. `isVar` matters because it affects mutation propagation.
  # Range hints (rangeLo/rangeHi from Natural / range[...]) DO matter
  # because they're consumed by the abstraction layer.
  var range = ""
  if p.hasRange:
    range = ";range=[" & $p.rangeLo & "," & $p.rangeHi & "]"
  "Pm<" & canonicalize(p.ty) & ";isVar=" & $p.isVar & range & ">"

# ---- ProcSig ---------------------------------------------------------------

proc canonicalize*(sig: ProcSig): string =
  var params: seq[string]
  let env = newLocalEnv()
  for p in sig.params:
    discard bindLocal(env, p.name)  # so body's iekVar refs to params
                                    # resolve as locals positionally
    params.add canonicalize(p)
  "Pr<" & sig.name & ";retTy=" & canonicalize(sig.retTy) &
    ";isVoid=" & $sig.isVoid &
    ";cc=[" & sig.conceptConstraints.join(",") & "]" &   ## Phase 15 G6
    (if sig.captures.len > 0: ";cap=[" & sig.captures.join(",") & "]"
     else: "") &                                         ## RFC-0005 S8an
    ";params=[" & params.join(",") & "]" &
    ";body=" & canonicalize(sig.body, env) & ">"

# ---- SymexProgram ----------------------------------------------------------

proc canonicalize*(prog: SymexProgram): string =
  # Top-level body sees params as bound locals (positionally).
  let env = newLocalEnv()
  var paramParts: seq[string]
  for p in prog.params:
    discard bindLocal(env, p.name)
    paramParts.add canonicalize(p)
  # Callees sorted by name — `Table` iteration order isn't stable.
  var keys: seq[string]
  for k in prog.procs.keys: keys.add k
  sort(keys)
  var procParts: seq[string]
  for k in keys:
    procParts.add canonicalize(prog.procs[k])
  # RFC-0005 S8p: the SUT's return type keys the program (its zero value
  # is what an unwritten `result` reads); a void SUT's key is unchanged.
  let retPart = if prog.retTy == nil: "" else: ";ret=" & canonicalize(prog.retTy)
  # RFC-0005 S8as: each global's type and entry model (a `let`'s literal
  # initialiser, or none) decide what a read before any write is; a program
  # with no globals keys as before.
  var glParts: seq[string]
  for g in prog.globals:
    glParts.add g.name & ":" & canonicalize(g.ty) & "=" &
      (if g.init == nil: "free" else: canonicalize(g.init)) &
      (if g.hiddenRoute.len > 0: "!hidden" else: "") &   ## RFC-0005 S8cs
      (if g.readClosed: "!rc" else: "") &   ## RFC-0016 HRV-24g
      (if g.routineIds: "!ids" else: "") &   ## RFC-0016 HRV-07i (9)
      (if g.nonNil: "!nn" else: "") &   ## RFC-0016 PRC-15e
      (if g.carried: "!ca" else: "")   ## RFC-0016 K9d-gN5a
  let glPart = if glParts.len == 0: "" else: ";gl=[" & glParts.join(",") & "]"
  # RFC-0005 W1: the user exception hierarchy decides which handler catches a
  # raise and whether it is a defect, and is not in the IR (a type is named,
  # its parent is not), so it keys the program. Sorted: `Table` order is not
  # stable. A program with no user exception types keys as before.
  var uxhParts: seq[string]
  for child, parent in prog.userExnHierarchy:
    uxhParts.add child.escape & ">" & parent.escape
  sort(uxhParts)
  let uxhPart =
    if uxhParts.len == 0: "" else: ";uxh=[" & uxhParts.join(",") & "]"
  # RFC-0005 review R1-09: the source of the routines the SUT calls, which a
  # replay runs and the IR may hold only as a name (`impl_digest.nim`). A
  # program that calls none keys as before.
  let implPart =
    if prog.implDigest.len == 0: "" else: ";impl=" & prog.implDigest
  "Pg<params=[" & paramParts.join(",") & "];body=" &
    canonicalize(prog.body, env) &
    ";procs=[" & procParts.join(",") & "]" & retPart & glPart & uxhPart &
    implPart & ">"

# ---- SymexTarget -----------------------------------------------------------

proc canonicalize*(t: SymexTarget): string =
  case t.kind
  of stkLabel:              "Tg<L:" & t.label.escape & ">"
  of stkAssertionViolation: "Tg<AV>"
  of stkIndexError:         "Tg<IE>"
  of stkFieldDefect:        "Tg<FD>"
  of stkRaisedExn:          "Tg<RX:" & t.typeFilter.escape & ">"   ## Phase 15 E2a
  of stkNilAccess:          "Tg<NA>"                                ## Phase 15 R5
  of stkUndefined:                                                    ## RFC-0016 K10a-target
    var ks = "Tg<UD:"
    for k in t.ubKinds: ks.add $ord(k) & ","
    ks & ">"

# ---- SymexSettings ---------------------------------------------------------

const symexSettingsNeutral* = [
  "acceptUnknownAsCovered",
    # Governs `assertCoveredBy`'s raise/pass decision AFTER the walker
    # returns; it has no influence on what symex returns or what is persisted.
  "budget.maxInstantiationsPerProc",
    # Self-protected: the cap changes which procs are registered in
    # `prog.procs`, which is already part of the program's canonical key
    # (`canonicalize(prog)`).
  "replayConcurrency"
    # RFC-0016 INT-32 (item 8). How many replay children run at once: the
    # winner is the first in order that confirms whatever it is
    # (`replayInOrder`), so the verdict is the same at every value.
  ]
  ## RFC-0016 K5a (section 8.3). The `SymexSettings` fields (dotted for the
  ## ones inside `budget`) that are verdict-neutral and so NOT in the cache
  ## key: the two the hand-written list left out, and `replayConcurrency`
  ## (RFC-0016 INT-32). Every other field, and any field added later, is keyed by `canonicalize(SymexSettings)`
  ## iterating `fieldPairs`: a new setting cannot be silently unkeyed, and
  ## keeping one out of the key means naming it here with a reason.

proc addKeyed[T: object](res: var string; prefix: string; x: T) =
  for name, v in x.fieldPairs:
    let path = prefix & name
    when v is object:
      addKeyed(res, path & ".", v)
    else:
      if path notin symexSettingsNeutral:
        res.add ";" & path & "=" & $v

{.push warning[Deprecated]: off.}
static:
  # A neutral name that is no field (a rename, a typo) would silently stop
  # excluding anything and, worse, hide that the list is stale.
  proc neutralPaths(prefix: string; x: SymexSettings | ResourceBudget;
                    acc: var seq[string]) =
    for name, v in x.fieldPairs:
      when v is object:
        neutralPaths(prefix & name & ".", v, acc)
      else:
        acc.add prefix & name
  var paths: seq[string]
  neutralPaths("", SymexSettings(), paths)
  for n in symexSettingsNeutral:
    doAssert n in paths, "symexSettingsNeutral names no SymexSettings field: " & n
{.pop.}

proc canonicalize*(s: SymexSettings): string =
  ## RFC-0016 K5a (section 8.3). Every field of `SymexSettings`, by
  ## `fieldPairs` (the nested `budget` too), as `path=value`, except those
  ## named in `symexSettingsNeutral`. Replaces the audited hand list of the
  ## CR-2 close-out: a field is keyed unless it is excluded by name with a
  ## reason, so a new setting cannot be silently unkeyed. A removed
  ## field (`arithChecks`, K10d) is simply absent; the walker number moved.
  result = "St2<"
  {.push warning[Deprecated]: off.}
  addKeyed(result, "", s)
  {.pop.}
  result.add ">"

# ---- Cache key -------------------------------------------------------------

func replayModeSegment*(forks = replayForks; reexecs = replayReexecs;
                        panics = buildSemantics.panics): string =
  ## RFC-0005 0.9.1 (WA-8). How a build runs a verdict's replays, which decides
  ## verdicts the program and settings do not: a forked child (POSIX) copies
  ## the host and replays what a re-executed one (Windows,
  ## `-d:nelliReplayReexec`) must decline as not marshallable, a build with
  ## neither replays nothing, and under `--panics:on` a Defect ends the child
  ## at its raise, so its replay is classified there (`armReplayPanic`) and a
  ## label after it is never reached. So a database shared across platforms or builds must not
  ## serve one's `:unk` to another that would confirm. The defaults are this
  ## build's.
  (if forks: "fork" elif reexecs: "reexec" else: "none") &
    (if panics: "+panics" else: "")

proc symexCacheKey*(prog: SymexProgram, target: SymexTarget,
                    settings: SymexSettings,
                    z3Version, nimVersion, walkerVersion,
                    renderingVersion: string;
                    replayMode = replayModeSegment();
                    buildSeg = "";
                    toolchain = toolchainIdentity): string =
  ## Content-addressed key over every input that determines a
  ## witness's validity. Stable across builds (no source locations,
  ## no map-iteration order, no compiler-specific hashes). Returns
  ## `symexCacheKeyPrefixFor(walkerVersion) & <64-char SHA-256 hex>`
  ## (RFC-0016 INT-34; review R3, E10: SHA-256,
  ## `sha256.nim`, the hash the implementation digest uses too).
  ##
  ## `walkerVersion` covers walker semantics (what the walker
  ## computes from a given IR). `renderingVersion` covers the
  ## serialisation of sat witnesses to the choice-IR. Bumping one
  ## must not silently invalidate witnesses whose semantics under
  ## the other axis are unchanged. `replayMode` (RFC-0005 0.9.1, WA-8) is
  ## how the build runs replays; the default is this build's.
  ## RFC-0016 K5a: `buildSeg` is `buildSegment` of this build and host (the
  ## default, read for the Z3 `z3Version` names); it replaces the `|z3=`,
  ## `|pcre=` and `|bf=` segments.
  ## RFC-0016 INT-31: `toolchain` is `toolchainIdentity` (the default), a
  ## content digest of the compiler's `lib/` tree and binary. `nimVersion`
  ## alone let a toolchain republished under the same version serve the
  ## verdicts its old `lib/` made.
  let seg = if buildSeg.len > 0: buildSeg
            else: buildSegment(buildSemantics, readHost(z3Version))
  let canon =
    "K|" & canonicalize(prog) &
    "|" & canonicalize(target) &
    "|" & canonicalize(settings) &
    "|nim=" & nimVersion &
    "|tc=" & toolchain &
    "|w=" & walkerVersion &
    "|r=" & renderingVersion &
    # RFC-0005 0.9.1 (WA-8): how this build replays (`replayModeSegment`).
    "|rm=" & replayMode &
    # RFC-0016 K5a: the build and the host (`buildSegment`): the checks and
    # flags `fn` runs under, the Z3 and the libpcre (the engine std/re's
    # unanchored calls run on, which the walker reads differently).
    "|bs=" & seg
  symexCacheKeyPrefixFor(walkerVersion) & sha256Hex(canon)
