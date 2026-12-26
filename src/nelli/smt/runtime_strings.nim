# runtime_strings.nim -- Cluster S: the `lower()` dispatch arm for
# `iekStrLit` and `StrOpKinds` (Cluster S, Stage 7 / Stage 8, CR-7).
#
# A real module (RFC-0016 review D3c-7): it imports the leaves and names no
# `runtime.nim` symbol. `runtime.nim` imports it before `lower`'s body and
# calls `lowerStrArm` directly, inside the single try/except at `lower`'s
# dispatch (`degradeStrArm`). The verbs it needs that `runtime.nim` defines
# later (`lower`, `seqElemAt`, `allocateSym`, `depositStrIndexOob`) go through
# `lowerHooks`.
#   mkConcreteStrSeq, joinStrSeq -- Cluster S string-seq helpers.
#   `lowerStrArm(env, e)` -- the dispatch arm.
#   `regexFreshName` -- read by `runtime.nim` too.
#   `resetStringLowering` -- the per-run reset of `strCharsCounter`.
import std/tables
import std/options
import std/sets
import std/strutils
import z3
import ./types
import ./abstraction
import ./symval
import ./walk_state
import ./z3check
import ./heap_model
import ./string_lower_support
import ./regex_parser
import ./pcre_select
import ./pcre_engine
import ./pcre_syntax
import ./errorkind
import ./stdlib_rows
import ./runtime_floats

template requireStr(sv: SymVal, opName: string) =
  ## v65: classified totality guard for the string-op operand sites. A
  ## non-svString operand here is a walker MODELING GAP (an unmodeled
  ## lowering upstream), not a program invariant — observed in the field on
  ## the real `parseTftpUri` (`hostPort.rfind(':')` arrived with a
  ## non-string receiver and the former bare `doAssert` died as an
  ## AssertionDefect into the Defect net). Raise the classified carrier
  ## instead: → sxUnknown + `seUnsupportedStringOp` (Invariant 3), and the
  ## msg records the actual kind so round-4 can chase the upstream lowering.
  if sv.kind != svString:
    raise (ref SymexUnsupportedStringOpError)(op: opName,  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36)]
      msg: opName & ": operand lowered to " & plainEnglishSymValKind(sv.kind) &
           " — not svString (→ sxUnknown, Invariant 3)")

const strSetAtUnroll = 64
  ## RFC-0005 S8ca. The longest string of known length whose character
  ## write `iekStrSetAt` unrolls position by position.

var strCharsCounter {.threadvar.}: int
  ## RFC-0005 S8ca. Names the bound variables of `iekStrChars` /
  ## `iekStrFromChars`.

proc needleAsStr(sv: SymVal, opName: string): Z3String =
  ## v65 (chapulin round-4 backlog, first Defect-net field catch): the
  ## needle argument of `find`/`rfind`/`contains`/`startsWith`/`endsWith`
  ## is CHAR-typed in half of the strutils overloads (`s.find(']')`,
  ## `hostPort.rfind(':')`, …) and a Nim `char` lowers as svBV8 (S3's char
  ## repr) — the former bare `doAssert sub.kind == svString` at these sites
  ## was an uncaught AssertionDefect (surfaced as `weInternalWalkerFault`
  ## through the round-3 net on the real `parseTftpUri`). Bridge: a BV8
  ## char becomes the 1-char string via `(str.from_code codepoint)` —
  ## exact under the ≤0xFF byte-faithful constraint (ADR-0006), where the
  ## codepoint IS the byte value. Any other kind raises the classified
  ## `SymexUnsupportedStringOpError` (this file's established carrier —
  ## runSymex maps it to sxUnknown + seUnsupportedStringOp, Invariant 3).
  case sv.kind
  of svString: sv.str
  of svBV8, svBV16, svBV32, svBV64, svInt:
    # svBV8 is S3's canonical char repr; a char LITERAL parses as an int
    # literal and can arrive at any int width (observed: svBV64 for
    # `s.rfind(':')`) — all carry the codepoint, so `fromCode` is exact
    # for every one of them under the ≤0xFF byte-faithful domain.
    fromCode(toZ3Int(sv))
  else:
    raise (ref SymexUnsupportedStringOpError)(op: opName,  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36)]
      msg: opName & ": needle lowered to " & plainEnglishSymValKind(sv.kind) &
           " — expected a string or char (→ sxUnknown, Invariant 3)")

proc mkConcreteStrSeq(parts: seq[string]): SymVal =
  ## Phase 15 S5. Build a fully-concrete `svSeq` whose element type is
  ## `string`: a `Z3Array[Z3Int, Z3String]` constant defaulting to the empty
  ## string, with `parts[i]` stored at index `i`, and `seqLen` pinned to the
  ## part count. No free variables and no quantifier — the `split` special
  ## cases (empty-sep / concrete-inline) compute the decomposition in Nim and
  ## hand the literal parts here, so the result is decidable with no string-
  ## solver hang risk. Unstored slots are never read (len-bounded access).
  var arr = mkConstArray[Z3Int, Z3String](mkString(""))
  for i, part in parts:
    arr = store(arr, mkInt(i), mkString(part))
  SymVal(kind: svSeq, seqLen: mkInt(parts.len),
         seqDataRaw: toAnyAst(arr), seqElemTy: tString())

proc joinStrSeq(parts: SymVal, sep: Z3String): Z3String =
  ## Phase 15 S5. Lower `xs.join(sep)` over a CONCRETE-length `svSeq[string]`
  ## to a Z3 concat chain with `sep` interleaved:
  ##   join(@[p0,p1,…,pn], sep) == p0 ++ sep ++ p1 ++ … ++ sep ++ pn
  ## The seq length must be a Z3 numeral (concrete) so the chain is finite;
  ## the split special cases guarantee that.
  doAssert parts.kind == svSeq and parts.seqElemTy.kind == itString,
    "joinStrSeq: not an svSeq[string]"
  let n = parseInt(getNumeralString(parts.seqLen)) # [placeholder-audited]
  let typed = wrap[Z3Array[Z3Int, Z3String]](
    parts.seqDataRaw.ctx, parts.seqDataRaw.raw) # [placeholder-audited]
  if n <= 0:
    return mkString("")
  result = select(typed, mkInt(0))
  for i in 1 ..< n:
    result = concat(result, sep)
    result = concat(result, select(typed, mkInt(i)))

const splitUnrollParts* = 6
  ## RFC-0016 PRC-STRLIB-c (W-41c). The part count `boundedSplit` models
  ## exactly: a receiver with more separators than this is the model's
  ## overflow path, tainted (`boundedSplit`).

proc boundedSplit(recv: Z3String; sep: string; maxsplit: int): SymVal =
  ## RFC-0016 PRC-STRLIB-c (W-41c). `strutils.split` of a SYMBOLIC receiver
  ## by a non-empty literal char or string separator, unrolled to `splitUnrollParts`
  ## parts through `str.indexof` / `str.substr`: part `i` is the text before
  ## the first separator of what the earlier parts left, the last part the
  ## rest (Nim's `split`, `maxsplit` splits at most, an empty part kept).
  ## Exact while the receiver has fewer than `splitUnrollParts` separators.
  ## The one execution it cannot read, one more separator past the last part
  ## it models, is the deposit `overflow`: `drainUninitReads` forks the
  ## continuation, clean where it does not hold (this value, exact) and
  ## tainted where it does (the value is a fresh seq, `dcFreshSymbol`), so an
  ## UNSAT is withheld and a SAT replay-gated on those paths only.
  let parts = if maxsplit >= 0: min(maxsplit + 1, splitUnrollParts)
              else: splitUnrollParts
  var rest = recv
  var alive = mkBool(true)
  var arr = mkConstArray[Z3Int, Z3String](mkString(""))
  var count = mkInt(1)
  var overflow = mkBool(false)
  for i in 0 ..< parts:
    let mayCut = maxsplit < 0 or i < maxsplit
    let cutLen = mkInt(sep.len)
    let cutAt = if mayCut: indexOf(rest, mkString(sep), mkInt(0))
                else: mkInt(-1)
    let found = mkBool(mayCut) and cutAt >= mkInt(0)
    arr = store(arr, mkInt(i),
                ite(alive, ite(found, substr(rest, mkInt(0), cutAt), rest),
                    mkString("")))
    if i == parts - 1:
      overflow = alive and found
    else:
      alive = alive and found
      count = count + ite(alive, mkInt(1), mkInt(0))
      rest = ite(found,
                 substr(rest, cutAt + cutLen, len(rest) - cutAt - cutLen),
                 mkString(""))
  let exact = SymVal(kind: svSeq, seqLen: count, seqDataRaw: toAnyAst(arr),
                     seqElemTy: tString())
  if foldedBoolValue(overflow) == Z3_L_FALSE:
    return exact
  syncUninitReadCond(overflow, seZ3StringIncomplete,
    "split of a symbolic receiver with more than " & $splitUnrollParts &
    " parts is not modelled: the unrolling stops at " & $parts &
    " parts, and past them the result is a fresh seq (" &
    facetNote("strutils.split/symbolicReceiver") & ")")
  var facts: seq[Z3Bool]
  let fresh = allocateSym(tSeq(tString()), freshDegradeName("__splitOverflow"),
                          facts, false, @[])
  for f in facts: stripDecompConds.add f
  iteSV(overflow, fresh, exact)

proc byteSetRegex(inSet: set[char]): Z3Regex[Z3String] =
  ## The regex over the one-byte strings whose byte is in `inSet` (a union of
  ## the maximal byte ranges, `\x00` .. `\xff`); `inSet` must be non-empty.
  var rs: seq[Z3Regex[Z3String]]
  var i = 0
  while i < 256:
    if char(i) in inSet:
      var j = i
      while j + 1 < 256 and char(j + 1) in inSet: inc j
      rs.add (if i == j: mkRegex(mkString($char(i)))
              else: range(mkString($char(i)), mkString($char(j))))
      i = j + 1
    else: inc i
  if rs.len == 1: rs[0] else: union(rs)

proc boundedSplitSet(recv: Z3String; seps: set[char]; maxsplit: int): SymVal =
  ## RFC-0016 PRC-STRLIB-e (W-41e). `strutils.split` of a SYMBOLIC receiver
  ## by a non-empty `set[char]`, unrolled to `splitUnrollParts` parts over
  ## fresh strings, as `boundedSplitWs`. What is left of the receiver before
  ## part `i` is either free of the set (the last part, `found` false) or
  ## `part ++ sep ++ next`, `part` free of the set and `sep` one byte of it:
  ## the three are fixed by the receiver. `maxsplit` splits at most. The
  ## execution past the last part, one more separator, is the deposit
  ## `overflow` (tainted, as `boundedSplit`).
  let setRe = byteSetRegex(seps)
  let notSet = star(byteSetRegex({'\0' .. '\xff'} - seps))
  let parts = if maxsplit >= 0: min(maxsplit + 1, splitUnrollParts)
              else: splitUnrollParts
  var rest = recv
  var alive = mkBool(true)
  var arr = mkConstArray[Z3Int, Z3String](mkString(""))
  var count = mkInt(1)
  var overflow = mkBool(false)
  for i in 0 ..< parts:
    let mayCut = maxsplit < 0 or i < maxsplit
    let found = if mayCut: not matches(rest, notSet) else: mkBool(false)
    inc stripSynthCounter
    let tag = "__splitset" & $stripSynthCounter
    var alloc: seq[Z3Bool]
    let part = allocateSym(tString(), tag & "_part", alloc, false, @[]).str
    let sepc = allocateSym(tString(), tag & "_sep", alloc, false, @[]).str
    let next = allocateSym(tString(), tag & "_next", alloc, false, @[]).str
    for c in alloc: stripDecompConds.add c
    # found: rest = part ++ sep ++ next, part free of the set, sep in it;
    # else: the part is all of rest and the remainder is empty
    stripDecompConds.add (not found) or
      ((rest == concat(part, concat(sepc, next))) and matches(part, notSet) and
       matches(sepc, setRe))
    stripDecompConds.add found or ((part == rest) and (next == mkString("")))
    arr = store(arr, mkInt(i), ite(alive, part, mkString("")))
    if i == parts - 1:
      overflow = alive and found
    else:
      alive = alive and found
      count = count + ite(alive, mkInt(1), mkInt(0))
      rest = next
  let exact = SymVal(kind: svSeq, seqLen: count, seqDataRaw: toAnyAst(arr),
                     seqElemTy: tString())
  if foldedBoolValue(overflow) == Z3_L_FALSE:
    return exact
  syncUninitReadCond(overflow, seZ3StringIncomplete,
    "split of a symbolic receiver by a set with more than " &
    $splitUnrollParts & " parts is not modelled: the unrolling stops at " &
    $parts & " parts, and past them the result is a fresh seq (" &
    facetNote("strutils.split/symbolicReceiver") & ")")
  var facts: seq[Z3Bool]
  let fresh = allocateSym(tSeq(tString()), freshDegradeName("__splitOverflow"),
                          facts, false, @[])
  for f in facts: stripDecompConds.add f
  iteSV(overflow, fresh, exact)

proc lowerFindSet(recv: Z3String; op: string; last: bool): SymVal =
  ## RFC-0016 HRV-81b. `s.find(chars, start)` / `s.rfind(chars, start)` of a
  ## literal `set[char]` (`op` is `find:set:<start>:<chars>`; `last` for
  ## `rfind`): the first (last) index at or after `start` whose byte is in the
  ## set, or -1. A fresh Int `ix`; the tail `t = s[start ..]` (empty past the
  ## end, as the loop `for i in start .. s.high` is) is `pre ++ c ++ post`
  ## when some byte is in the set, `ix = start + len(pre)`, with `c` one byte
  ## of the set and `pre` (`post` for `rfind`) free of it; otherwise `ix` is
  ## -1. The set bytes the tail lacks fix `pre`, `c` and `post`, so the value
  ## is the same in every model.
  let body = op[op.find(':', op.find(":set:") + 5) + 1 .. ^1]
  let startTxt = op[op.find(":set:") + 5 ..< op.find(':', op.find(":set:") + 5)]
  var cs: set[char]
  for c in body: cs.incl c
  let startAt = parseInt(startTxt)
  let tail = if startAt == 0: recv
             else: substr(recv, mkInt(startAt), len(recv) - mkInt(startAt))
  let setRe = byteSetRe(cs)
  let notSet = star(byteSetRe({'\0' .. '\xff'} - cs))
  inc stripSynthCounter
  let tag = "__findset" & $stripSynthCounter
  var alloc: seq[Z3Bool]
  let pre = allocateSym(tString(), tag & "_pre", alloc, false, @[]).str
  let hit = allocateSym(tString(), tag & "_hit", alloc, false, @[]).str
  let post = allocateSym(tString(), tag & "_post", alloc, false, @[]).str
  for c in alloc: stripDecompConds.add c
  let ix = mkIntVar(tag & "_ix")
  let found = not matches(tail, notSet)
  stripDecompConds.add (not found) or
    ((tail == concat(pre, concat(hit, post))) and matches(hit, setRe) and
     matches(if last: post else: pre, notSet) and
     (ix == mkInt(startAt) + len(pre)))
  stripDecompConds.add found or (ix == mkInt(-1))
  SymVal(kind: svInt, zi: ix)

const splitWsUnrollParts* = 4
  ## RFC-0016 PRC-STRLIB-d (W-41d). The part count `boundedSplitWs` models.

proc boundedSplitWs(recv: Z3String; maxsplit = -1): SymVal =
  ## RFC-0016 PRC-STRLIB-d (W-41d). `splitWhitespace` of a SYMBOLIC receiver
  ## (no `maxsplit`), unrolled to `splitWsUnrollParts` parts. What is left of
  ## the receiver before part `i` is `pre ++ core ++ post` over fresh strings
  ## (`stripDecompConds`, as `strip`): `pre` is whitespace, `core` the next
  ## run of non-whitespace (empty only when the rest is all whitespace) and
  ## `post` is empty or starts with whitespace, which fixes all three. The
  ## parts are the non-empty cores; one more run past the last part is the
  ## deposit `overflow` (tainted, as `boundedSplit`). RFC-0016 PRC-STRLIB-e
  ## (W-41e): with a `maxsplit` (>= 0) the part numbered `maxsplit` is what
  ## remains from the start of its run to the end, trailing whitespace kept
  ## (`oldSplit`: `last = len(s)` at `splits == 0`), and nothing follows it.
  let ws = union(@[mkRegex(mkString(" ")), mkRegex(mkString("\t")),
                   mkRegex(mkString("\x0b")), mkRegex(mkString("\x0c")),
                   mkRegex(mkString("\r")), mkRegex(mkString("\n"))])
  let wsStar = star(ws)
  let nws = union(@[range(mkString("\x00"), mkString("\x08")),
                    range(mkString("\x0e"), mkString("\x1f")),
                    range(mkString("\x21"), mkString("\xff"))])
  let nwsStar = star(nws)
  var rest = recv
  var arr = mkConstArray[Z3Int, Z3String](mkString(""))
  var count = mkInt(0)
  var capped = false   ## the part numbered `maxsplit` was reached
  for i in 0 ..< splitWsUnrollParts:
    inc stripSynthCounter
    let tag = "__splitws" & $stripSynthCounter
    var alloc: seq[Z3Bool]
    let pre = allocateSym(tString(), tag & "_pre", alloc, false, @[]).str
    let core = allocateSym(tString(), tag & "_core", alloc, false, @[]).str
    let post = allocateSym(tString(), tag & "_post", alloc, false, @[]).str
    for c in alloc: stripDecompConds.add c
    stripDecompConds.add rest == concat(pre, concat(core, post))
    stripDecompConds.add matches(pre, wsStar)
    stripDecompConds.add matches(core, nwsStar)
    stripDecompConds.add (core != mkString("")) or (post == mkString(""))
    stripDecompConds.add (post == mkString("")) or
      matches(substr(post, mkInt(0), mkInt(1)), ws)
    if maxsplit >= 0 and i == maxsplit:
      arr = store(arr, mkInt(i), concat(core, post))
      count = count + ite(core != mkString(""), mkInt(1), mkInt(0))
      capped = true
      break
    arr = store(arr, mkInt(i), core)
    count = count + ite(core != mkString(""), mkInt(1), mkInt(0))
    rest = post
  let overflow = if capped: mkBool(false) else: not matches(rest, wsStar)
  let exact = SymVal(kind: svSeq, seqLen: count, seqDataRaw: toAnyAst(arr),
                     seqElemTy: tString())
  syncUninitReadCond(overflow, seZ3StringIncomplete,
    "splitWhitespace of a symbolic receiver with more than " &
    $splitWsUnrollParts & " parts is not modelled: the unrolling stops at " &
    $splitWsUnrollParts & " parts, and past them the result is a fresh seq (" &
    facetNote("strutils.splitWhitespace/symbolicReceiver") & ")")
  var facts: seq[Z3Bool]
  let fresh = allocateSym(tSeq(tString()), freshDegradeName("__splitWsOverflow"),
                          facts, false, @[])
  for f in facts: stripDecompConds.add f
  iteSV(overflow, fresh, exact)

proc runeToUtf8Sym(r: Z3Int): Z3String =
  ## Phase 16 A7-S2; RFC-0016 INT-72. Encode a Rune value r (Z3Int, an int32:
  ## `classifyType`'s Rune range) as std/unicode's `toUTF8` does
  ## (`fastToUTF8Copy`, unicode.nim:207), using a branch ITE on the value.
  ## Every fromCode() call takes a BYTE VALUE in [0,0xFF] — never the raw
  ## value — so all output chars are ≤0xFF (byte-faithful, ADR-0006).
  ##
  ## The byte-level approach is MANDATORY for two reasons (ADR-0017 §context):
  ##   1. `fromCode(codepoint)` is NOT a UTF-8 encoder: it creates a single Z3Char
  ##      (probe P3c: fromCode(0x20AC) ≠ "\xE2\x82\xAC").
  ##   2. Z3 chars are BV18 (max codepoint 0x3FFFF); fromCode(codepoint) overflows
  ##      for high-plane runes (probe P6d). Byte values ≤0xFF fit BV18 trivially.
  ##   The byte-level form recovered r=0x40000 correctly (probe P7c).
  ##
  ## `fastToUTF8Copy` compares the int32 UNSIGNED (`<=%`) against 127, 0x7FF,
  ## 0xFFFF, 0x1FFFFF, 0x3FFFFFF and 0x7FFFFFFF, writing 1..6 bytes, and a
  ## negative value meets none of them: its `else: discard` leaves the
  ## string empty. Surrogates and values above 0x10FFFF are encoded by the
  ## same rule (native, Nim 2.2.10: 0x110000 is F4 90 80 80, 0x200000 is
  ## F8 88 80 80 80, 0x7FFFFFFF is FD BF BF BF BF BF, -1 is ""). INT-72: the
  ## encoder covered [0, 0x10FFFF] only, under the parameter pin that range
  ## once was. Byte arithmetic (constant div/mod; every branch's r ≥ 0):
  ##   1-byte (r < 0x80):        fromCode(r)
  ##   2-byte (r < 0x800):       lead=0xC0+r/64, cont=0x80+r mod 64
  ##   3-byte (r < 0x10000):     lead=0xE0+r/4096, then 2 continuation bytes
  ##   4-byte (r < 0x200000):    lead=0xF0+r/2^18, then 3
  ##   5-byte (r < 0x4000000):   lead=0xF8+r/2^24, then 4
  ##   6-byte (r < 2^31):        lead=0xFC+r/2^30, then 5
  ##   else (no int32 value):    "", as a negative one
  ## Hang-free (probes P5a–d, P7a–c incl. r=0x1F600 > 0x3FFFF).
  proc cont(r: Z3Int; shift: int): Z3String =
    ## The continuation byte holding bits [shift, shift+6) of r.
    fromCode(mkInt(0x80) + (r div (1 shl shift)) mod 64)
  proc enc(r: Z3Int; n: int; leadBase: int): Z3String =
    ## n bytes: a lead byte of leadBase + r >> 6(n-1), then n-1 continuations.
    result = fromCode(mkInt(leadBase) + r div (1 shl (6 * (n - 1))))
    for k in countdown(n - 2, 0):
      result = concat(result, cont(r, 6 * k))
  ite(r < mkInt(0), mkString(""),
    ite(r < mkInt(0x80), fromCode(r),
      ite(r < mkInt(0x800), enc(r, 2, 0xC0),
        ite(r < mkInt(0x10000), enc(r, 3, 0xE0),
          ite(r < mkInt(0x200000), enc(r, 4, 0xF0),
            ite(r < mkInt(0x4000000), enc(r, 5, 0xF8),
              ite(r < mkBigInt("2147483648"), enc(r, 6, 0xFC),
                mkString(""))))))))

proc lowerStrOperand(env: Env, e: IRExpr,
                     proto: Option[SymVal] = none(SymVal)): SymVal =
  ## RFC-0005 S8bc (item 2). A string op's operand, a `distinct string`
  ## ejected to its base: a borrowed `len`/`contains`/... on one lowers as
  ## the base routine on the unwrapped argument, and the unwrap is a value
  ## pass-through (Nim's `string(d)`), so the operand arrives as the
  ## `svDistinct`. It met `requireStr` and declined (`seUnsupportedStringOp`).
  ## The identity for every other operand (`ejectBase`).
  ejectBase(lowerHooks.lower(env, e, proto))

# ---- RFC-0005 S8aw: regex replace, the walker's own lowering ---------------
#
# `replace(s, re"p", by)` (std/re) appends `by` for EVERY leftmost,
# non-overlapping PCRE match, scanning on from the match's end. Z3's
# `str.replace_re` is first-match only and picks the SHORTEST leftmost match
# (PCRE's `+` is greedy), and Z3 answers `unknown` on it even for concrete
# operands, so it is not used. Three pattern shapes fix PCRE's match
# selection by the shape alone, and are lowered position by position:
#   * a fixed-length sequence of byte sets (a literal; one class): every
#     match has length m, so a window match at `k` is a match iff no earlier
#     match covers `k` -- leftmost-first, non-overlapping;
#   * one byte set and a greedy `+`: every maximal run is one match.
# Never matching the empty string, none of the three meets Nim's
# NOTEMPTY_ATSTART retry.
#
# RFC-0005 S8ay: the shape is read off `pcre_syntax`'s tree, not the
# pattern text, so the byte sets are PCRE's (`.` excludes `\n`, `\s` is
# {HT LF VT FF CR SP}, `\D \W \S` are complements, `\h \v`, POSIX
# classes, escapes) and `rex` ignores whitespace and `#` comments -- the
# IR now carries `re` vs `rex` (S8aw declined whitespace for want of it).

const
  regexReplaceMaxKnown = 256
    ## A receiver of known length up to this unrolls exactly, untainted
    ## (RFC-0005 S8aw); any other receiver takes `regexReplaceRec` (S8ay).

type RegexReplaceShape = object
  atoms: seq[set[char]]   ## one byte set per matched byte
  plus: bool              ## a single atom under a greedy `+`

proc regexDecline(sp: RegexSpec; why: string) {.noreturn.} =
  raise (ref SymexZ3StringIncompleteError)(  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36)]
    msg: "regex replace(s, " & sp.flag & "\"" & sp.pattern & "\", by) is " &
         "not modeled: " & why & " (RFC-0005 S8bb lowers every pattern " &
         "PCRE's priority run reads; the result is a fresh string, " &
         "replay-gated)")

proc regexReplaceShape(pr: PcreParse): (bool, RegexReplaceShape) =
  ## RFC-0005 S8aw; S8ay reads `pcre_syntax`'s tree. One of the shapes
  ## lowered by the unroll / `regexReplaceRec`, or `false`: RFC-0005 S8bb
  ## lowers every other pattern by the priority run
  ## (`regex_parser.replaceRunZ3`).
  var sh: RegexReplaceShape
  # RFC-0005 S8bt (item 7): a pattern that is one byte set as a whole (an
  # alternation of sets, `[0-9]|x`) is the one-set shape: its matches are
  # its single bytes, whichever alternative PCRE tries first.
  let (oneSet, cs1) = asSet(pr.root)
  if oneSet:
    sh.atoms.add cs1
    return (true, sh)
  let (fine, edges, _) = splitEdges(pr.root)
  if not fine or edges.len != 1: return (false, sh)
  let e = edges[0]
  if e.bol or e.eol != rxCat or lenRange(e.body)[0] == 0: return (false, sh)
  let items = flattenCat(e.body)
  for it in items:
    let (isSet, cs) = asSet(it)
    if isSet:
      sh.atoms.add cs
      continue
    if it.kind == rxRep:
      let (subSet, ss) = asSet(it.sub)
      if subSet and it.lo == it.hi:
        for _ in 0 ..< it.lo: sh.atoms.add ss
        continue
      if subSet and items.len == 1 and it.lo == 1 and it.hi < 0 and
         not it.lazy:
        sh.atoms.add ss
        sh.plus = true
        continue
    return (false, sh)
  (true, sh)

proc inByteSet(code: Z3Int; cs: set[char]): Z3Bool =
  ## `code` (a `toCode(at(s, k))`: -1 past the end) is a byte in `cs`, as a
  ## disjunction over the set's runs.
  var parts: seq[Z3Bool]
  var b = 0
  while b <= 255:
    if char(b) notin cs:
      inc b
      continue
    var e = b
    while e + 1 <= 255 and char(e + 1) in cs: inc e
    parts.add(if b == e: code == mkInt(b)
              else: (code >= mkInt(b)) and (code <= mkInt(e)))
    b = e + 1
  if parts.len == 0: return mkBool(false)
  result = parts[0]
  for j in 1 ..< parts.len: result = result or parts[j]

proc regexReplaceUnrolled(s, by: Z3String; sh: RegexReplaceShape;
                          n: int): Z3String =
  ## RFC-0005 S8aw. Nim's `replace(s, re, by)` for a receiver of at most `n`
  ## bytes, as the concatenation of one piece per position `k < n`. Past
  ## `len(s)`, `toCode(at(s, k))` is -1, in no byte set, so every piece there
  ## is "". Fixed length m: `start(k)` is a window match at `k` that no
  ## earlier start within `m - 1` covers; the piece is `by` at a start, ""
  ## inside a match, the byte elsewhere. `+`: the piece is `by` at the first
  ## byte of a run of the set, "" at the rest of the run.
  let empty = mkString("")
  let lenS = len(s)
  var codes: seq[Z3Int]
  for k in 0 ..< n: codes.add toCode(at(s, mkInt(k)))
  result = empty
  if sh.plus:
    var prevIn = mkBool(false)
    for k in 0 ..< n:
      let inK = inByteSet(codes[k], sh.atoms[0])
      let piece = ite(mkInt(k) < lenS,
                      ite(inK, ite(prevIn, empty, by), at(s, mkInt(k))), empty)
      result = if k == 0: piece else: concat(result, piece)
      prevIn = inK
  else:
    let m = sh.atoms.len
    var starts: seq[Z3Bool]
    for k in 0 ..< n:
      var covered = mkBool(false)
      for j in max(0, k - m + 1) ..< k: covered = covered or starts[j]
      var start = mkBool(false)
      if k + m <= n:
        start = inByteSet(codes[k], sh.atoms[0])
        for j in 1 ..< m: start = start and inByteSet(codes[k + j], sh.atoms[j])
        start = start and not covered
      starts.add start
      let piece = ite(mkInt(k) < lenS,
                      ite(start, by, ite(covered, empty, at(s, mkInt(k)))), empty)
      result = if k == 0: piece else: concat(result, piece)

proc regexFreshName*(tag: string): string =
  ## RFC-0005 S8ay. A per-run-unique name for a constant the regex lowering
  ## fixes by definitional constraints (`stripDecompConds`; the
  ## `stripSynthCounter` precedent -- two sites must never share one).
  inc stripSynthCounter
  tag & "#" & $stripSynthCounter

proc regexReplaceRec(s, by: Z3String; sh: RegexReplaceShape): Z3String =
  ## RFC-0005 S8ay (item 5). Nim's `replace(s, re, by)` for a receiver of
  ## any length, as a recursive function of the remaining suffix `u` (a
  ## fresh `define-fun-rec` per lowering; its body reads `by` as a free
  ## term). Fixed length m: a window match at the head of `u` emits `by`
  ## and skips m bytes, else the head byte is kept and the scan moves one
  ## byte -- leftmost-first, non-overlapping, exactly the unroll's `start` /
  ## `covered`. `+`: `prevIn` is "the previous byte was in the set", so a
  ## run emits `by` once at its first byte. Measured against index
  ## recursion, a hybrid with the 16-byte unroll and `seq.foldli` (which
  ## crashes Z3 5.1 in `Z3_mk_seq_foldli`); this decided the most.
  ## RFC-0005 S8bi: each definition carries a `fuel` argument, `len(s) + 1`
  ## at the call and one less per unfolding, which a real run never
  ## exhausts (every call drops at least one byte). Z3 unfolds a recursive
  ## definition without spending `rlimit` (S8bb item 6), so a recursion
  ## Z3 cannot see shrinking must not depend on the argument alone;
  ## `tests/tsymex_rfc0005_s8bi_remainder.nim` scans the source for a
  ## recursive definition without one.
  let ctx = s.ctx
  let empty = mkString("")
  if sh.plus:
    let cs = sh.atoms[0]
    let f = defineRecFun[Z3String, Z3Bool, Z3Int, Z3String](ctx,
      regexFreshName("__regexReplaceRun"),
      proc (self: Z3FuncDecl[(Z3String, Z3Bool, Z3Int), Z3String];
            u: Z3String; prevIn: Z3Bool; fuel: Z3Int): Z3String =
        let h = at(u, mkInt(0))
        let inH = inByteSet(toCode(h), cs)
        let rest = substr(u, mkInt(1), len(u) - mkInt(1))
        let f1 = fuel - mkInt(1)
        ite(fuel <= mkInt(0), empty,
          ite(len(u) == mkInt(0), empty,
              concat(ite(inH, ite(prevIn, empty, by), h),
                     self(rest, inH, f1)))))
    return f(s, mkBool(false), len(s) + mkInt(1))
  let atoms = sh.atoms
  let m = atoms.len
  let f = defineRecFun[Z3String, Z3Int, Z3String](ctx,
    regexFreshName("__regexReplaceFixed"),
    proc (self: Z3FuncDecl[(Z3String, Z3Int), Z3String]; u: Z3String;
          fuel: Z3Int): Z3String =
      var win = len(u) >= mkInt(m)
      for j in 0 ..< m: win = win and inByteSet(toCode(at(u, mkInt(j))), atoms[j])
      let f1 = fuel - mkInt(1)
      ite(fuel <= mkInt(0), empty,
        ite(len(u) == mkInt(0), empty,
          ite(win, concat(by, self(substr(u, mkInt(m), len(u) - mkInt(m)), f1)),
                   concat(at(u, mkInt(0)),
                          self(substr(u, mkInt(1), len(u) - mkInt(1)), f1))))))
  f(s, len(s) + mkInt(1))

# ---- RFC-0005 S8ay: the `std/re` entry points --------------------------------

proc regexRejected(msg: string; kind: SVKind): SymVal =
  ## RFC-0005 S8ay. A pattern PCRE rejects: `re` raises `RegexError` with
  ## `msg` (Nim's exact message) whenever the call runs. Deposited in the
  ## `regexRaiseMsgs` sink -- `drainRegexRaises` routes it and ends the
  ## path -- and the call's value is a placeholder of its sort, never
  ## observed (no continuation survives the raise).
  syncRegexRaiseMsg(msg)
  case kind
  of svBool: SymVal(kind: svBool, bo: mkBool(false))
  of svInt: SymVal(kind: svInt, zi: mkInt(0))
  else: SymVal(kind: svString, str: mkString(""))

proc regexOutcomeGate(sp: RegexSpec; pr: PcreParse) =
  ## RFC-0005 S8ay. A pattern whose validity the reader leaves undecided
  ## (an escape or construct it does not read) is ⊤ -- whether `re` even
  ## raises is unknown (`seUnsupportedRegex`); a valid pattern holding an
  ## unmodelled construct (a lookaround, a back-reference) has a value the
  ## walker cannot compute, a fresh one (`seZ3StringIncomplete`).
  case pr.status
  of psUnknown:
    raise (ref SymexUnsupportedRegexError)(  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36)]
      msg: "regex " & sp.entry & "(s, " & sp.flag & "\"" & sp.pattern &
           "\"): " & pr.reason & " (seUnsupportedRegex: whether PCRE " &
           "accepts the pattern is not decided)")
  of psUnmodelled:
    raise (ref SymexZ3StringIncompleteError)(  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36)]
      msg: "regex " & sp.entry & "(s, " & sp.flag & "\"" & sp.pattern &
           "\") is not modeled: " & pr.reason & " (RFC-0005 S8ay; the " &
           "value is a fresh one, replay-gated)")
  else: discard

proc foldedLiteral[T](t: T): bool =
  ## RFC-0005 S8cf. `t` is a constant: a site's substitution would hit every
  ## other occurrence of it, and its value does not read the subject.
  let v = toAnyAst(t)
  getAstKind(v) == akNumeral or isNumeralAst(v.ctx, v.raw) or
    Z3_get_bool_value(v.ctx.raw, v.raw) != Z3_L_UNDEF or
    Z3_is_string(v.ctx.raw, v.raw)

var regexReachCache {.threadvar.}: Table[string, LimitReach]

proc regexReach(sp: RegexSpec; pr: PcreParse): LimitReach =
  ## RFC-0005 S8cf. `pcre_select.limitReach` of the call's pattern, per thread.
  let key = sp.flag & ":" & sp.pattern
  if key in regexReachCache: return regexReachCache[key]
  result = limitReach(pr)
  regexReachCache[key] = result

proc regexLimitSite[T](sp: RegexSpec; pr: PcreParse; subject: Z3String;
                       exact, err: T; errConds: seq[Z3Bool] = @[];
                       guarded: seq[int] = @[]; missOnly = false) =
  ## RFC-0005 S8cf. Records a call that can reach a limit (`checkCapped`).
  ## RFC-0016 S8co (item 10): `missOnly`, the call's error value is its miss
  ## value (`contains`, `startsWith`): where it makes one attempt, the site
  ## starts only where that attempt can stop at a limit and still match.
  if foldedLiteral(exact): return
  let reach = regexReach(sp, pr)
  if reach.never: return
  var safe = reach.safe
  if missOnly and pr.limitMatch < 0 and pr.limitRecursion < 0:
    let anchoredCall = sp.entry == "startsWith"
    if anchoredCall or reach.anchored:
      # An anchored call runs on the interpreter (`pcreExec`).
      let m = missBound(reach,
        not anchoredCall and pcreSearchEngine() == peJit837)
      if m.never: return
      safe = m.safe
  let lenS = simplifyBounded(len(subject))
  if isNumeralAst(lenS.ctx, lenS.raw) and
     parseBiggestInt(getNumeralString(lenS)) <= safe:
    return
  regexLimitSites.add RegexLimitSite(exact: toAnyAst(exact), err: toAnyAst(err),
    errConds: errConds, subject: subject, safe: safe, guarded: guarded,
    what: sp.entry & "(s, " & sp.flag & "\"" & sp.pattern & "\")")

proc regexPointSite[T](sp: RegexSpec; pr: PcreParse; subject, by: Z3String;
                       start: Z3Int; exact: T; defs: seq[int];
                       declined = false; light = false) =
  ## RFC-0005 S8cf. Records a call `checkCapped` reads at points first.
  if foldedLiteral(exact): return
  let reach = regexReach(sp, pr)
  regexPointSites.add RegexPointSite(exact: toAnyAst(exact), defs: defs,
    subject: subject, by: by, start: start, sp: sp, pr: pr,
    safe: (if reach.never: high(int) else: reach.safe), declined: declined,
    light: light)

proc literalCall(sp: RegexSpec; pr: PcreParse; subject, by: Z3String;
                 start: Z3Int): RegexPoint =
  ## RFC-0005 S8cf (item 10). The call's value at walk time, when its operands
  ## are literals within the safe length: a concrete subject costs Z3 nothing.
  let s = literalStringBytes(subject)
  if not s.ok: return
  let reach = regexReach(sp, pr)
  if not reach.never and s.s.len > reach.safe: return
  let st = simplifyBounded(start)
  if not isNumeralAst(st.ctx, st.raw): return
  let b = literalStringBytes(by)
  if sp.entry == "replace" and not b.ok: return
  concreteEntry(sp, pr, s.s, int(parseBiggestInt(getNumeralString(st))), b.s)

type PastSafe = object
  ## RFC-0016 WIN-F1, WIN-F1b. `literalPastSafe`'s reading of a call.
  unrun: bool          ## a literal past the safe length, a call that is neither linear nor one attempt
  point: RegexPoint    ## its no-limit value, when the automaton was run

proc literalPastSafe(sp: RegexSpec; pr: PcreParse; subject: Z3String;
                     start: Z3Int): PastSafe =
  ## RFC-0016 WIN-F1. `literalCall` where the literal subject is PAST the
  ## safe length: the call's value in the world where PCRE stops at no limit
  ## (`concreteEntry`, the automaton the Z3 encoding is verified against).
  ## The limit world stays a site (`regexLimitOfCall`) over the value this
  ## stands in for. The encoding it replaces, a `str.in_re` over the whole
  ## literal, is a term Z3's simplifier takes minutes over on 4.13.4 (no
  ## rlimit poll; `guardLiteral`), and a call that is a ground fact needs no
  ## search.
  ## RFC-0016 WIN-F1d: an unanchored search call is read in one pass over
  ## the subject (`linearEntry`: the search language the encoding is
  ## verified against), exact at any length. A call that is not linear
  ## (the language is not built, a counted limit, `endsWith`, `replace`) is
  ## run only where it makes ONE attempt, which is one pass
  ## (`concreteAttempts`); a call of more attempts is `unrun`, never a
  ## quadratic re-run: its value is then any the call could have, which the
  ## registered limit site (the subject is past `reach.safe` and the
  ## pattern can reach a limit, checked here) declines wherever a verdict
  ## rests on it.
  let s = literalStringBytes(subject)
  if not s.ok: return
  let reach = regexReach(sp, pr)
  if reach.never or s.s.len <= reach.safe: return
  let st = simplifyBounded(start)
  if not isNumeralAst(st.ctx, st.raw): return
  let at = int(parseBiggestInt(getNumeralString(st)))
  let lin = linearEntry(sp, pr, s.s, at)
  if lin.ok: return PastSafe(point: lin)
  if concreteAttempts(sp, pr, s.s, at) > 1:
    return PastSafe(unrun: true)
  PastSafe(point: concreteEntry(sp, pr, s.s, at, ""))

proc regexLimitInt(): tuple[v: Z3Int; c: seq[Z3Bool]] =
  ## RFC-0005 S8cf. The `int` result a call stopped at a limit returns:
  ## PCRE_ERROR_MATCHLIMIT, _RECURSIONLIMIT or _JIT_STACKLIMIT, as is.
  let v = mkIntVar(regexFreshName("__regexLimitCode"))
  (v, @[(v == mkInt(pcreErrMatchLimit)) or (v == mkInt(pcreErrRecursionLimit)) or
        (v == mkInt(pcreErrJitStackLimit))])

proc regexLimitOfCall(sp: RegexSpec; pr: PcreParse; subject: Z3String;
                      r: RxResult; kind: SVKind; old: Z3String;
                      oldI: Z3Int) =
  ## RFC-0005 S8cf. std/re's value when `pcre_exec` stops at a limit
  ## (lib/impure/re.nim, Nim 2.2.10, probed): nothing is written to `matches`;
  ## `contains` and `startsWith` are false; `match` is true (`matchLen != -1`);
  ## `find`, `matchLen` and `findBounds`' first return the code. `endsWith` is
  ## many calls, so either value.
  let capture = sp.entry.startsWith("capture")
  if sp.flag == "nre":
    # RFC-0016 HRV-73e. nre's `matchImpl` raises `RegexInternalError` where
    # `pcre_exec` stops at a limit (std/re returns the code): no error value
    # stands for it, so a path whose subject can reach a limit declines and
    # one within the safe length keeps the exact value (HRV-73f: the
    # declined side only where some execution reaches it, `prune`).
    # (the value of the call's own kind: `r.b` is nil for an int or string
    # entry -- reading it crashed `getAstKind`, HRV-73f)
    let folded = case kind
                 of svBool: foldedLiteral(r.b)
                 of svString: foldedLiteral(r.s)
                 else: foldedLiteral(r.i)
    if folded: return
    let reach = regexReach(sp, pr)
    if reach.never: return
    syncUninitReadCond(len(subject) > mkInt(reach.safe), seUnsupportedRegex,
      "nre's " & sp.entry & " on a subject longer than " & $reach.safe &
      " bytes can stop at one of PCRE's own limits, where nre raises " &
      "RegexInternalError; that raise is not modelled", prune = true)
    return
  case kind
  of svBool:
    case sp.entry
    of "contains", "startsWith":
      regexLimitSite(sp, pr, subject, r.b, mkBool(false), missOnly = true)
    of "match":
      regexLimitSite(sp, pr, subject, r.b, mkBool(true))
    else:
      regexLimitSite(sp, pr, subject, r.b,
                     mkBoolVar(regexFreshName("__regexLimitValue")))
  of svString:
    regexLimitSite(sp, pr, subject, r.s, old)
  else:
    if capture:
      regexLimitSite(sp, pr, subject, r.i, oldI)
    elif sp.entry == "findBoundsLast":
      regexLimitSite(sp, pr, subject, r.i, mkInt(0))
    elif sp.entry == "findBoundsFirstCap":
      regexLimitSite(sp, pr, subject, r.i, mkInt(-1))
    else:
      let (v, c) = regexLimitInt()
      regexLimitSite(sp, pr, subject, r.i, v, c)

proc lowerRegexCall(env: Env, e: IRExpr): SymVal =
  ## RFC-0005 S8ay. `match` / `contains` / `startsWith` / `endsWith`
  ## (`iekStrMatch`, svBool) and `find` / `matchLen` / `findBounds`'s two
  ## halves (`iekStrFindRe`, svInt), per `regex_parser.lowerRegexEntry`.
  ## Before S8ay `match` and `contains` were both full-string membership
  ## with `start` dropped, and `find` declined.
  let sp = decodeRegexSpec(e.strOp)
  let kind =
    case e.kind
    of iekStrMatch: svBool
    of iekStrCaptureRe: svString   # RFC-0005 S8bb: a capture group
    else: svInt
  let recv = lowerStrOperand(env, e.strArgs[0])   # RFC-0005 S8bc
  requireStr(recv, $e.kind)
  let pr = walkerSpec(sp)
  if pr.status == psRejected:
    return regexRejected(pr.errMsg, kind)
  var start = mkInt(0)
  if e.strArgs.len >= 2:
    start = toZ3Int(lowerHooks.lower(env, e.strArgs[1], none(SymVal)))
  # RFC-0005 S8bb: a captures overload's group reads the call's own
  # operands (atoms the parser bound) after the call: the call's
  # `RangeDefect` is already forked, so the group adds none.
  if e.strArgs.len >= 2 and not sp.entry.startsWith("capture"):
    # Nim passes `start.cint` to PCRE: outside int32 it raises RangeDefect
    # (`findBounds` first clamps to `MaxReBufSize`, high(cint), so only
    # below). Gated with every range check by `drainRangeRaises`.
    let below = start < mkInt(-2147483648'i64)
    let outside =
      if sp.entry in ["findBoundsFirst", "findBoundsFirstCap",
                      "findBoundsLast"]: below
      else: below or (start > mkInt(2147483647'i64))
    syncRangeDefectCond(outside)
  regexOutcomeGate(sp, pr)
  if sp.flag == "nre" and pr.utf:
    # RFC-0016 HRV-73f. In UTF mode `pcre_exec` reports a subject that is not
    # valid UTF-8, or a start inside a character, by a code
    # (PCRE_ERROR_BADUTF8, _BADUTF8_OFFSET): std/re reads a miss or the
    # code, nre raises `InvalidUnicodeError`, which no value stands for, so
    # that path declines (it read as the miss: a false verdict). The
    # declined side is kept only where some execution reaches it (`prune`):
    # a path that already holds a valid subject stays exact.
    let lenS = len(recv.str)
    let invalid = not matches(recv.str, utf8ValidRe())
    let inside = (start > mkInt(0)) and (start < lenS) and
                 matches(substr(recv.str, start, mkInt(1)),
                         byteSetRe({'\x80'..'\xBF'}))
    syncUninitReadCond(invalid or inside, seUnsupportedRegex,
      "nre's " & sp.entry & " in UTF mode on a subject that is not valid " &
      "UTF-8, or from a start inside a character, raises " &
      "InvalidUnicodeError; that raise is not modelled", prune = true)
  # RFC-0005 S8bb: a captures overload's group carries the length of its
  # `matches` argument and the element's value before the call.
  # (`findBounds`' bounds overload: an svInt field, `iekStrFindRe`.)
  let capture = sp.entry.startsWith("capture")
  var arrLen = mkInt(0)
  var old = mkString("")
  var oldI = mkInt(0)
  if capture:
    arrLen = toZ3Int(lowerHooks.lower(env, e.strArgs[2], none(SymVal)))
    let o = lowerHooks.lower(env, e.strArgs[3], none(SymVal))
    if e.kind == iekStrCaptureRe:
      requireStr(o, $e.kind)
      old = o.str
    else:
      oldI = toZ3Int(o)
  if not capture:
    let lit = literalCall(sp, pr, recv.str, mkString(""), start)
    if lit.ok:
      return case kind
             of svBool: SymVal(kind: svBool, bo: mkBool(lit.b))
             else: SymVal(kind: svInt, zi: mkInt(lit.i))
  var r: RxResult
  let past = if capture or kind notin {svBool, svInt}: PastSafe()
             else: literalPastSafe(sp, pr, recv.str, start)
  if past.unrun or past.point.ok:
    # RFC-0016 WIN-F1: a literal subject past the safe length, read at its
    # value (a fresh constant, so the call stays one site the limit world
    # reads) and not as a membership over the literal. RFC-0016 WIN-F1b:
    # where the value is not computed, the constant is bare.
    r = RxResult(outcome: roValue)
    if kind == svBool:
      r.b = mkBoolVar(regexFreshName("__regexLitCall"))
      if past.point.ok: r.defs.add (r.b == mkBool(past.point.b))
    else:
      r.i = mkIntVar(regexFreshName("__regexLitCall"))
      if past.point.ok: r.defs.add (r.i == mkInt(past.point.i))
  else:
    r = lowerRegexEntry(sp, pr, recv.str, start, regexFreshName, arrLen,
                        old, oldI)
  if r.outcome == roUnmodelled and not capture and
     concreteEntry(sp, pr, "", 0).ok:
    # RFC-0005 S8cf (item 9): the encoding is past its size cap, the automaton
    # is not: a fresh value, read at the points the search proposes.
    r = RxResult(outcome: roValue)
    if kind == svBool:
      r.b = mkBoolVar(regexFreshName("__regexPointCall"))
      regexPointSite(sp, pr, recv.str, mkString(""), start, r.b, @[],
                     declined = true)
    else:
      r.i = mkIntVar(regexFreshName("__regexPointCall"))
      regexPointSite(sp, pr, recv.str, mkString(""), start, r.i, @[],
                     declined = true)
  case r.outcome
  of roValue:
    var defIds: seq[int]
    for d in r.defs:
      stripDecompConds.add d
      defIds.add astId(d.ctx, d.raw)
    if not capture:
      if kind == svBool:
        regexPointSite(sp, pr, recv.str, mkString(""), start, r.b, defIds,
                       light = not r.heavy)
      else:
        regexPointSite(sp, pr, recv.str, mkString(""), start, r.i, defIds,
                       light = not r.heavy)
    let sites0 = regexLimitSites.len
    regexLimitOfCall(sp, pr, recv.str, r, kind, old, oldI)
    if (past.unrun or past.point.ok) and not capture and
       regexLimitSites.len == sites0 + 1 and past.point.ok:
      # RFC-0016 WIN-F1f: the site of a literal read at its value names its
      # definition and the values a limit can give it, which lets a SAT model
      # that holds in every limit world stand (`checkCapped`).
      var vals: seq[Z3AnyAst]
      if kind == svBool:
        case sp.entry
        of "contains", "startsWith": vals = @[toAnyAst(mkBool(false))]
        of "match": vals = @[toAnyAst(mkBool(true))]
        else: vals = @[toAnyAst(mkBool(false)), toAnyAst(mkBool(true))]
      elif sp.entry == "findBoundsLast": vals = @[toAnyAst(mkInt(0))]
      elif sp.entry == "findBoundsFirstCap": vals = @[toAnyAst(mkInt(-1))]
      else:
        vals = @[toAnyAst(mkInt(pcreErrMatchLimit)),
                 toAnyAst(mkInt(pcreErrRecursionLimit)),
                 toAnyAst(mkInt(pcreErrJitStackLimit))]
      regexLimitSites[^1].litDefs = defIds
      regexLimitSites[^1].errVals = vals
    case kind
    of svBool: SymVal(kind: svBool, bo: r.b)
    of svString: SymVal(kind: svString, str: r.s)
    else: SymVal(kind: svInt, zi: r.i)
  of roRejected: regexRejected(r.msg, kind)
  of roUnknown:
    raise (ref SymexUnsupportedRegexError)(msg: r.msg)  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36)]
  of roUnmodelled:
    raise (ref SymexZ3StringIncompleteError)(  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36)]
      msg: "regex " & sp.entry & "(s, " & sp.flag & "\"" & sp.pattern &
           "\") is not modeled: " & r.msg & " (RFC-0005 S8ay; the value " &
           "is a fresh one, replay-gated)")

proc lowerRegexDecline(env: Env, e: IRExpr): SymVal =
  ## RFC-0005 S8ay. A `std/re` call the walker declines (findAll, split,
  ## replacef, multiReplace, the captures overloads; RFC-0005 S8bb: no
  ## longer findBounds over a compound operand, which the parser binds to a
  ## temporary). The receiver is lowered first, keeping its raise
  ## forks; a rejected pattern is still the `RegexError` raise. The
  ## captures overloads write their `matches` argument, which no fresh
  ## value covers, so they are ⊤ (`seUnsupportedRegex`); the rest return
  ## a fresh value of the call's type (`seZ3StringIncomplete`).
  let sp = decodeRegexSpec(e.strOp[6 .. ^1])
  let recv = lowerStrOperand(env, e.strArgs[0])   # RFC-0005 S8bc
  requireStr(recv, "regex " & sp.entry)
  let pr = walkerSpec(sp)
  if pr.status == psRejected:
    syncRegexRaiseMsg(pr.errMsg)
    var unused: seq[Z3Bool]
    return allocateSym(e.strRetTy, freshDegradeName("__regexRejected"), unused, false, @[])
  regexOutcomeGate(sp, pr)
  let what = "regex " & sp.entry & "(s, " & sp.flag & "\"" & sp.pattern & "\")"
  if not sp.entry.endsWith("Captures"):
    raise (ref SymexZ3StringIncompleteError)(  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36)]
      msg: what & " is not modeled (RFC-0005 S8ay: " & sp.entry & " needs " &
           "every match; the value is a fresh one, replay-gated)")
  raise (ref SymexUnsupportedRegexError)(  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36)]
    msg: what & " with a captures array is not modeled: the call writes " &
         "its `matches` argument (RFC-0005 S8ay, seUnsupportedRegex)")

proc replaceAtPoints(sp: RegexSpec; pr: PcreParse; recv, by: Z3String;
                     n: Nfa): SymVal =
  ## RFC-0005 S8cf (item 9). A `replace` whose table is past its size cap: a
  ## fresh value with its valid facts, read at the points the search proposes.
  let r = mkStringVar(regexFreshName("__regexReplaceValue"))
  var guarded: seq[int]
  for d in replaceLemmas(recv, by, r, replaceFacts(n, pr.root), regexFreshName):
    regexRecFactConds.add d
    guarded.add astId(d.ctx, d.raw)
  regexLimitSite(sp, pr, recv, r,
                 mkStringVar(regexFreshName("__regexLimitValue")),
                 guarded = guarded)
  regexPointSite(sp, pr, recv, by, mkInt(0), r, @[], declined = true)
  SymVal(kind: svString, str: r)

proc replaceAtPointsPlain(sp: RegexSpec; pr: PcreParse;
                          recv, by: Z3String): SymVal =
  ## RFC-0005 S8cf (item 4). `replaceAtPoints` where the automaton's facts are
  ## not read: a fresh value alone.
  let r = mkStringVar(regexFreshName("__regexReplaceValue"))
  regexLimitSite(sp, pr, recv, r,
                 mkStringVar(regexFreshName("__regexLimitValue")))
  regexPointSite(sp, pr, recv, by, mkInt(0), r, @[], declined = true)
  SymVal(kind: svString, str: r)

proc radixDigits(v: Z3Int; negative: bool; maxDigits, radix: int;
                 upper: bool): Z3String =
  ## RFC-0016 PRC-STRLIB-f (W-41f). The digits of `v` in any radix of 2, 8,
  ## 10 or 16: digits in [0, radix - 1] with `m = sum d_j radix^j`, the digit
  ## above 9 the letter `mkDigit` writes (`a`-`f`, or `A`-`F` when `upper`).
  ## Measured on Z3 alone (rlimit 20M): a 64-bit hex render against a literal
  ## 2.7M (sat) to 3.9M (unsat), its negative refutation over 20M; against a
  ## literal the walker does not put this term to the solver (`catLitCmp`),
  ## so the term carries the other uses (a symbolic comparand, `find`).
  let m = if negative: ite(v < mkInt(0), mkInt(0) - v, v) else: v
  var ds: seq[Z3Int]
  var sum = mkInt(0)
  var pw = 1'u64
  for j in 0 ..< maxDigits:
    let d = mkIntVar(freshDegradeName("__fmtDigit"))
    stripDecompConds.add d >= mkInt(0)
    stripDecompConds.add d <= mkInt(radix - 1)
    sum = sum + mkBigInt($pw) * d
    ds.add d
    if j < maxDigits - 1: pw = pw * uint64(radix)
  stripDecompConds.add m == sum
  proc digitChar(d: Z3Int): Z3String =
    if radix <= 10: fromCode(mkInt(48) + d)
    else: fromCode(ite(d < mkInt(10), mkInt(48) + d,
                       mkInt(if upper: 55 else: 87) + d))
  var texts = @[digitChar(ds[0])]
  for k in 1 ..< maxDigits:
    texts.add concat(digitChar(ds[k]), texts[k - 1])
  var body = texts[maxDigits - 1]
  var bound = pw
  for k in countdown(maxDigits - 2, 0):
    body = ite(m < mkBigInt($bound), texts[k], body)
    bound = bound div uint64(radix)
  if negative: concat(ite(v < mkInt(0), mkString("-"), mkString("")), body)
  else: body

proc magnitudeDigits(width: int; signed: bool; radix = 10): int =
  ## The digits, in `radix`, of the largest magnitude of a `width`-bit value.
  var mx = if signed: 1'u64 shl (width - 1)
           elif width == 64: high(uint64) else: (1'u64 shl width) - 1
  result = 1
  while mx >= uint64(radix):
    mx = mx div uint64(radix)
    inc result

proc bitRadixDigits(m: Z3AnyAst; width, radix: int; upper: bool): Z3String =
  ## RFC-0016 PRC-STRLIB-f (W-41f). The digits of the `width`-bit magnitude `m`
  ## in radix 2, 8 or 16: each digit one bit group of `m` (an extract), its
  ## character `str.from_code`, the text the `ite` on `m < radix^k` over the
  ## suffixes of the digit string. A term of `m` alone: no fresh variable and
  ## no fact on the path (`radixDigits` adds a sum over digit variables to
  ## every path that renders, 16 of them for a 64-bit hex: its refutations
  ## ran out `seqQueryRLimit` on the facts alone, though a comparison with a
  ## literal never reads the term, `catLitCmp`).
  let ctx = m.ctx
  ## RFC-0016 INT-144: radix 10 too, each digit a `bvudiv`/`bvurem` of `m`
  ## by constants (the `$` of an 8- or 16-bit value).
  let bits = case radix
    of 2: 1
    of 8: 3
    else: 4
  let nd = magnitudeDigits(width, false, radix)
  let bvSort = ctx.checkErr Z3_mk_bv_sort(ctx.raw, cuint(width))
  var texts: seq[Z3String]
  var pw = 1'u64
  for j in 0 ..< nd:
    # CRH-07: `ex` owns its digit term on both arms. The radix-10 arm once
    # kept the `.raw` of a wrapper destroyed at the end of this statement
    # (a released node).
    let ex =
      if radix == 10:
        # RFC-0016 INT-144: decimal digit `j` is `(m div 10^j) mod 10`, a
        # term of `m` alone (`bvudiv`/`bvurem` by constants)
        # (each step held by a wrapper: a bare intermediate is unreferenced)
        let pwN = wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_numeral(ctx.raw,
          cstring($pw), bvSort))
        let tenN = wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_numeral(ctx.raw,
          "10", bvSort))
        let q = wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_bvudiv(ctx.raw, m.raw,
                                                              pwN.raw))
        wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_bvurem(ctx.raw, q.raw,
                                                      tenN.raw))
      else:
        let hi = min(bits * j + bits - 1, width - 1)
        wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_extract(ctx.raw, cuint(hi),
                                                       cuint(bits * j), m.raw))
    if j < nd - 1: pw = pw * 10'u64
    let d = wrap[Z3Int](ctx, ctx.checkErr Z3_mk_bv2int(ctx.raw, ex.raw, false))
    let ch =
      if radix <= 10: fromCode(mkInt(48) + d)
      else: fromCode(ite(d < mkInt(10), mkInt(48) + d,
                         mkInt(if upper: 55 else: 87) + d))
    texts.add(if j == 0: ch else: concat(ch, texts[j - 1]))
  # All `nd` digits (leading zeros), cut to the magnitude's own count: a flat
  # term, not an `ite` chain over the suffixes (two of those in one text
  # outran `walkRLimit` in the rewriter alone).
  var bound = 1'u64
  for _ in 0 ..< nd - 1: bound = bound * uint64(radix)
  var count = mkInt(nd)
  for k in countdown(nd - 1, 1):
    let lt = wrap[Z3Bool](ctx, ctx.checkErr Z3_mk_bvult(ctx.raw, m.raw,
      ctx.checkErr Z3_mk_numeral(ctx.raw, cstring($bound), bvSort)))
    count = ite(lt, mkInt(k), count)
    bound = bound div uint64(radix)
  substr(texts[nd - 1], mkInt(nd) - count, count)

proc bvMagnitude(bv: SymVal): SymVal =
  ## RFC-0016 PRC-STRLIB-f. `|bv|` as an UNSIGNED bit-vector of `bv`'s width
  ## (`-low` is `2^(w-1)`, as `formatInt`'s `uint64(not n) + 1`); an unsigned
  ## `bv` is itself.
  if not bv.signed: return bv
  template mag(f: untyped; W: static int): untyped =
    let zero = mkBitVec[W](0)
    ite(bvslt(bv.f, zero), -bv.f, bv.f)
  case bv.kind
  of svBV8: SymVal(kind: svBV8, bv8: mag(bv8, 8), signed: false)
  of svBV16: SymVal(kind: svBV16, bv16: mag(bv16, 16), signed: false)
  of svBV32: SymVal(kind: svBV32, bv32: mag(bv32, 32), signed: false)
  of svBV64: SymVal(kind: svBV64, bv64: mag(bv64, 64), signed: false)
  else: bv

proc fmtSepByteStr(sep: SymVal): Z3String =
  ## RFC-0016 W-36n. `formatFloat`'s `decimalSep` that is not a literal, as
  ## the one-byte string: a case term over its 256 byte values, each a
  ## constant (no `str.from_code` of a converted bit-vector). Any other kind
  ## is `needleAsStr`'s bridge (a char literal at another width).
  if sep.kind != svBV8: return needleAsStr(sep, "formatFloat decimalSep")
  result = simplifyBounded(fromCode(mkInt(255)))
  for k in countdown(254, 0):
    result = ite(sep.bv8 == mkBitVec[8](uint8(k)),
                 simplifyBounded(fromCode(mkInt(k))), result)

proc lowerIntToStr(operand: SymVal; strOp = "$";
                   point = none(Z3String)): SymVal =
  ## `$n` of an int-typed `operand`: the walker's `iekIntToStr` term, and the
  ## rendering registered for `strLenOf`, `renderCmp` and `strByteAt`.
  ## Private (the module's one entry is `lowerStrArm`): the proofs
  ## (`tsymex_0016_int74_renderslice`, `tsymex_0016_int57_orderproof`) reach
  ## it as the walker does, through an `iekIntToStr` over a bound variable.
  ## RFC-0016 PRC-STRLIB-f (W-41f): `strOp` `$mag:<radix>:<typ>` is `fmt`'s
  ## `formatInt` digit loop: the digits of `|n|` in `radix` (2, 8, 10, 16),
  ## no sign, `typ` `X` upper-case; the rendering registered as the unsigned
  ## magnitude in that radix. RFC-0016 W-36n: `point`, `$fgen`'s point
  ## where `formatFloat`'s `decimalSep` is not a literal (its op then ends
  ## `:v`).
  if strOp == "$fsepc":
    # RFC-0016 W-36n: the variable `decimalSep` as its one-byte string
    return SymVal(kind: svString, strBuf: sbOwned,
                  str: fmtSepByteStr(operand))
  if strOp.startsWith("$fscaled:"):
    # RFC-0016 W-41h. `{x:.<p>f}` of a finite float: `N = round_half_even(
    # |x| * 10^p)` (`fmtScaledRound`), split `N = Q * 10^p + R`; `$fscaled:
    # <p>:q` is the digits of `Q` (the integer part) and `:r` those of `R`
    # (the fraction, to be zero-padded to `p` digits), each the rendering of
    # an unsigned 64-bit magnitude (`$mag`), registered as one.
    doAssert operand.kind in {svFloat32, svFloat64},
      "$fscaled: operand is not a float: " & $operand.kind
    let f = strOp.split(':')
    let p = parseInt(f[1])
    let n = fmtScaledRound(operand, p)
    let ten = mkBitVec[64](fmtPow10(p))
    let part = if f[2] == "q": bvudiv(n, ten) else: bvurem(n, ten)
    return lowerIntToStr(SymVal(kind: svBV64, bv64: part, signed: false),
                         "$mag:10:d")
  if strOp.startsWith("$fscaledw:"):
    # RFC-0016 W-41j. `{x:.<p>f}` of a finite float below 2^53 where the
    # 64-bit `N` of `$fscaled` is too narrow (`|x| * 10^p >= 2^62`, or a
    # precision above 16): `N` at 128 bits (192 above precision 16),
    # `fmtScaledRoundBig`, split by a constant divisor. `Q < 2^53` is one
    # unsigned 64-bit `$mag` rendering (registered, as `$fscaled`'s are: a
    # rendering of a bit-vector the solver keeps at bit-vector level, where
    # two bare `str.from_int` of one text ran out the budget), and so is
    # the fraction `R < 10^p` up to precision 16 (`:r`); above it `R`
    # (below 10^32) is two 16-digit halves, `:rh` (`R div 10^16`, `p - 16`
    # digits) and `:rl` (`R mod 10^16`, 16), the caller padding each.
    doAssert operand.kind in {svFloat32, svFloat64},
      "$fscaledw: operand is not a float: " & $operand.kind
    let f = strOp.split(':')
    let p = parseInt(f[1])
    template part(W: static int): Z3BitVec[64] =
      let (q, r) = fmtScaledRoundBig[W](operand, p)
      case f[2]
      of "q": extract(q, 63, 0)
      of "r": extract(r, 63, 0)
      of "rh": extract(bvudiv(r, mkBigBitVec[W](fmtPow10Dec(16))), 63, 0)
      else: extract(bvurem(r, mkBigBitVec[W](fmtPow10Dec(16))), 63, 0)
    let v = if p <= fmtFloatPrecCap: part(128) else: part(192)
    return lowerIntToStr(SymVal(kind: svBV64, bv64: v, signed: false),
                         "$mag:10:d")
  if strOp == "$fint":
    # RFC-0016 W-41j. `{x:.<p>f}` of a finite float of 2^53 and above is an
    # integer: the digits of `m << e` (`fmtIntegerBits`), the fraction `p`
    # zeros the caller lays.
    doAssert operand.kind in {svFloat32, svFloat64},
      "$fint: operand is not a float: " & $operand.kind
    # RFC-0016 W-41l: registered as a wide rendering of the same integer at
    # the width the path allows, so its length and a suffix of it are
    # formulas over the value (`registerWideRender`)
    let text = fmtBvDecimal(fmtIntegerBits(operand))
    let n = fmtIntegerNarrow(operand)
    registerWideRender(text, n.v, n.bits, n.dLo, n.dHi)
    return SymVal(kind: svString, strBuf: sbOwned, str: text)
  if strOp.startsWith("$fsci:") or strOp.startsWith("$fsciH:") or
     strOp.startsWith("$fsciT:"):
    # RFC-0016 W-41i. `{x:.<p>e}` of a finite nonzero float: `N` and the
    # decimal exponent `E` of `fmtSciRound`; `$fsci:<p>:q` is the lead digit
    # (`N div 10^p`), `:r` the rest (`N mod 10^p`, to be zero-padded to `p`
    # digits), `:x` the digits of `|E|` (to be zero-padded to two), each an
    # unsigned 64-bit `$mag` rendering; `:s` is the exponent's sign, `-` or
    # `+`.
    doAssert operand.kind in {svFloat32, svFloat64},
      "$fsci: operand is not a float: " & $operand.kind
    # RFC-0016 W-41k: above precision 16 `N` is 128 bits
    # (`fmtSciRoundWide`) and the rest `N mod 10^p` (below 10^32) is two
    # 16-digit halves, `:rh` (`p - 16` digits) and `:rl` (16), each a
    # registered 64-bit rendering the caller pads, as `$fscaledw`'s are.
    let f = strOp.split(':')
    let p = parseInt(f[1])
    template parts(sr: untyped; WN: static int): Z3BitVec[64] =
      let (n, e, _) = sr
      let neg = bvslt(e, mkBitVec[64](0'u))
      if f[2] == "s":
        return SymVal(kind: svString, strBuf: sbOwned,
                      str: ite(neg, mkString("-"), mkString("+")))
      let ten = mkBigBitVec[WN](fmtPow10Dec(p))
      let half = mkBigBitVec[WN](fmtPow10Dec(16))
      let wide =
        case f[2]
        of "q": bvudiv(n, ten)
        of "r": bvurem(n, ten)
        of "rh": bvudiv(bvurem(n, ten), half)
        of "rl": bvurem(bvurem(n, ten), half)
        else: mkBitVec[WN](0'u)
      if f[2] == "x": ite(neg, mkBitVec[64](0'u) - e, e)
      else: extract(wide, 63, 0)
    # RFC-0016 W-41k: `$fsciH` is a value from 2^63 up (`fmtSciRoundHuge`),
    # `$fsciT` a nonzero one below 2^-100 (`fmtSciRoundTiny`)
    let part =
      if f[0] == "$fsciH": parts(fmtSciRoundHuge(operand, p), 128)
      elif f[0] == "$fsciT": parts(fmtSciRoundTiny(operand, p), 128)
      elif p <= fmtFloatPrecCap: parts(fmtSciRound(operand, p), 64)
      else: parts(fmtSciRoundWide(operand, p), 128)
    return lowerIntToStr(SymVal(kind: svBV64, bv64: part, signed: false),
                         "$mag:10:d")
  if strOp == "$fnan":
    # RFC-0016 W-36f. C prints a NaN as `nan` or `-nan` by its sign bit
    # (glibc, probed: `0.0 / 0.0` is `-nan` on x86-64), and the IEEE theory
    # has one NaN with no sign: the text is a fresh choice of the two, so a
    # refutation holds for every NaN and a hit is replayed natively.
    queueDegrade(feUnsupportedOpHavoc,
      "a NaN formatted by C's `snprintf`: `nan` or `-nan` by its sign bit, " &
      "which the IEEE theory does not hold; a fresh choice, a candidate is " &
      "replayed (feUnsupportedOpHavoc)")
    let neg = mkBoolVar(freshDegradeName("__fmtNanSign"))
    return SymVal(kind: svString, strBuf: sbOwned,
                  str: ite(neg, mkString("-nan"), mkString("nan")))
  if strOp.startsWith("$fgen:") or strOp.startsWith("$fgenH:") or
     strOp.startsWith("$fgenT:"):
    # RFC-0016 W-41i. `{x:g}` of a finite nonzero float, unsigned: C's
    # `%#.<P>g` (`$fgen:<P>:0:<L>`, a precision given) or `%g`
    # (`$fgen:6:1:<L>`, none: trailing fraction zeros stripped, and the point
    # with them); `<L>` is the exponent letter, `e` or `E`. With `N`
    # and `X` of `fmtSciRound` at `P - 1` (`X` the exponent after the
    # rounding, as C reads it): `-4 <= X < P` is the `f` style with `d = P -
    # 1 - X` fraction digits (`Q = N div 10^d`, `R = N mod 10^d`, the same
    # digits `%f` prints there), else the `e` style (`d = P - 1`, the tail
    # `e` sign and at least two exponent digits). The text is `Q "."
    # zeros(d - len R) R tail` (no `R` at `d = 0`), or once stripped `Q "."
    # zeros R'` with `R' = R` less its trailing zeros, and `Q tail` at `R =
    # 0`.
    doAssert operand.kind in {svFloat32, svFloat64},
      "$fgen: operand is not a float: " & $operand.kind
    let f = strOp.split(':')
    let pP = parseInt(f[1])
    let strip = f[2] == "1"
    let letter = f[3]
    # RFC-0016 W-36f: `:<ord>` names `formatFloat`'s `decimalSep` (`.` when
    # absent), the byte C's one `.` is replaced by
    # RFC-0016 W-36n: `:v`, a variable `decimalSep`, the term `point`
    doAssert point.isSome or f.len <= 4 or f[4] != "v",
      "$fgen: a variable decimalSep with no point term"
    let pointS =
      if point.isSome: point.get
      elif f.len > 4: mkString($chr(parseInt(f[4])))
      else: mkString(".")
    # RFC-0016 W-41k: from `P = 17` up `N`, `Q`, `R` and the powers `10^d`
    # (`d` up to `P + 3`, past 2^64 at 20) are 128-bit values, `N`, `Q` and
    # `R` below 10^32, each rendered as two registered 16-digit halves
    # (`render`); up to 16 all of it is 64-bit, as W-41i built it.
    template gen(sr: untyped; WN: static int; eOnly: bool): Z3String =
      let (n, x, carried) = sr
      let b64 = proc (v: int): Z3BitVec[64] = mkBitVec[64](uint64(v))
      let bw = proc (v: int): Z3BitVec[WN] = mkBitVec[WN](uint64(v))
      let pow = proc (i: int): Z3BitVec[WN] = mkBigBitVec[WN](fmtPow10Dec(i))
      let render64 = proc (v: Z3BitVec[64]): Z3String =
        lowerIntToStr(SymVal(kind: svBV64, bv64: v, signed: false),
                      "$mag:10:d").str
      let render = proc (v: Z3BitVec[WN]): Z3String =
        when WN == 64: render64(v)
        else:
          let hiW = bvudiv(v, pow(16))
          let lo = extract(bvurem(v, pow(16)), 63, 0)
          var lz = mkString(repeat('0', 15))
          for i in countdown(15, 1):
            # the zeros before `lo`: 16 less its digit count
            lz = ite(bvuge(lo, mkBitVec[64](fmtPow10(16 - i))),
                     mkString(repeat('0', i - 1)), lz)
          ite(hiW == bw(0), render64(lo),
              concat(render64(extract(hiW, 63, 0)), concat(lz, render64(lo))))
      let xNeg = bvslt(x, b64(0))
      # RFC-0016 W-41k: `eOnly`, the caller's range has no `f` style: below
      # 2^-100 `X <= -30`, from 2^63 `X >= 18` (`E0` at the field 1086 is
      # 18 and the carry only raises it), so from there `X < P` is false up
      # to `P = 18`. The `e` tail is then the text's own, a literal `e` the
      # string solver reads without the circuit: a refutation by a text
      # with no exponent (`g` == "1.50") is no longer a search through it.
      let fStyle = if eOnly: mkBool(false)
                   else: bvsge(x, mkBitVec[64](0'u) - b64(4)) and
                         bvslt(x, b64(pP))
      let maxD = pP + 3
      let d = ite(fStyle, b64(pP - 1) - x, b64(pP - 1))
      var pw = bw(1)
      for i in countdown(maxD, 1):
        pw = ite(d == b64(i), pow(i), pw)
      let q = bvudiv(n, pw)
      let r = bvurem(n, pw)
      var rr = r
      var dd = d
      var hasPt = mkBool(true)
      if strip:
        # the trailing zeros of `r > 0`: fewer than `d`
        var t = b64(0)
        for i in 1 .. maxD - 1:
          t = ite(bvurem(r, pow(i)) == bw(0), b64(i), t)
        var pt = bw(1)
        for i in countdown(maxD - 1, 1):
          pt = ite(t == b64(i), pow(i), pt)
        rr = bvudiv(r, pt)
        dd = d - t
        hasPt = r != bw(0)
      # glibc (probed, Nim 2.2.10 on Linux): where the value before the
      # rounding has `P` integer digits, so `f` style is chosen with no
      # fraction digit, and the rounding carries to `10^P` (`.3g` of 999.5,
      # `.6g` of 999999.5, `.2g` of 99.95), the text turns to `e` style but
      # keeps the fraction digit count, 0: `1.e+03`, not C's `1.00e+03`.
      # Stripped it is `1e+03` either way. A carry from any other exponent
      # follows C (`.3g` of 9.996 is `10.0`, of 99999.95 `1.00e+05`, of
      # 9.9996e-5 `0.000100`).
      let quirk = carried and (x == b64(pP))
      dd = ite(quirk, b64(0), dd)
      # the digits of `rr` (one for zero), and the zeros before them
      var nd = b64(1)
      for i in 1 .. maxD:
        nd = nd + ite(bvuge(rr, pow(i)), b64(1), b64(0))
      let c = dd - nd
      var zeros = mkString("")
      for i in countdown(maxD, 1):
        zeros = ite(c == b64(i), mkString(repeat('0', i)), zeros)
      let ax = ite(xNeg, b64(0) - x, x)
      let tail = ite(fStyle, mkString(""),
        concat(concat(mkString(letter), ite(xNeg, mkString("-"), mkString("+"))),
               concat(ite(bvult(ax, b64(10)), mkString("0"), mkString("")),
                      render64(ax))))
      let frac = ite(hasPt and (dd != b64(0)), concat(zeros, render(rr)),
                     mkString(""))
      concat(concat(render(q), ite(hasPt, pointS, mkString(""))),
             concat(frac, tail))
    let body =
      if f[0] == "$fgenH":
        gen(fmtSciRoundHuge(operand, pP - 1), 128, pP <= 18)
      elif f[0] == "$fgenT": gen(fmtSciRoundTiny(operand, pP - 1), 128, true)
      elif pP <= fmtFloatPrecCap: gen(fmtSciRound(operand, pP - 1), 64, false)
      else: gen(fmtSciRoundWide(operand, pP - 1), 128, false)
    return SymVal(kind: svString, str: body, strBuf: sbOwned)
  if strOp.startsWith("$mag:"):
    let f = strOp.split(':')
    let radix = parseInt(f[1])
    let upper = f[2] == "X"
    var bv = operand
    if bv.kind == svDistinct: bv = ejectBase(bv)
    if bv.kind == svInt:
      let back = bvOfInt(bv)
      if back.isSome: bv = back.get
    if bv.kind in {svBV8, svBV16, svBV32, svBV64}:
      let m = bvMagnitude(bv)
      let width = bvKindWidth(m.kind)
      let mv = toZ3Int(m)
      let mAst = wrap[Z3AnyAst](mv.ctx, rawAnyAstOf(m))
      let rendered =
        if radix == 10 and m.kind in {svBV32, svBV64}: toStr(mv)
        elif radix != 10: bitRadixDigits(mAst, width, radix, upper)
        else: radixDigits(mv, false, magnitudeDigits(width, false, radix),
                          radix, upper)
      registerIntRender(rendered, mAst, width, false, radix, upper)
      return SymVal(kind: svString, str: rendered, strBuf: sbOwned)
    # an Int with no bit-vector behind it: a Nim int, so 64 bits of magnitude
    let v = toZ3Int(operand)
    let mv = ite(v < mkInt(0), mkInt(0) - v, v)
    let rendered =
      if radix == 10: toStr(mv)
      else: radixDigits(mv, false, magnitudeDigits(64, true, radix), radix, upper)
    return SymVal(kind: svString, str: rendered, strBuf: sbOwned)
  # Phase 15 S10a. `$n` (system.`$` on an int) → Z3 `(str.from-int n)`
  # (`Z3_mk_int_to_str`), exposed by nim-z3 as `toStr` on `Z3Int`. Result is a
  # decimal-string svString. (Z3's `int.to.str` is the empty string for a
  # negative `n`.) strArgs = [n].
  # An int param is a BV under the abstraction layer (ADR-0001), so coerce to
  # Z3Int via `toZ3Int` (svInt passes through; a BV lifts via bv2int). The
  # surrounding `$n == "lit"` is an equality goal (low F5 mixed-theory hang
  # risk — F5's pathology was ORDERING goals over int2bv(bv2int(x))).
  #
  # RFC-0005 S8cb (item 5). SOUNDNESS: a value that may be negative is
  # `"-"` and the digits of its magnitude, computed in Int (exact at
  # `low(int)`). Z3's empty string made `$x == "-5"` a false `sxUnsat` and
  # `$x == ""` a false `sxSat`.
  let v = toZ3Int(operand)
  let mayBeNegative =
    case operand.kind
    of svInt: true
    of svBV8, svBV16, svBV32, svBV64: operand.signed
    else: true
  # RFC-0016 INT-57: the rendering of a bit-vector is registered, so its
  # length and its order against another (`strLenOf`, `renderCmp`) are
  # decided as bit-vector formulas, not by the sequence solver.
  var bv = operand
  if bv.kind == svDistinct: bv = ejectBase(bv)
  if bv.kind == svInt:
    let back = bvOfInt(bv)
    if back.isSome: bv = back.get
  if bv.kind in {svBV32, svBV64}:
    # RFC-0016 INT-144: an extension of an 8- or 16-bit value (`$int(a)` for
    # an `int8` `a`) renders as that value (`narrowRenderKind`, the kind
    # `registerIntRender` records): the same integer, so the same text, and
    # the same term as the narrow kind's own rendering.
    let n = narrowRenderKind(wrap[Z3AnyAst](v.ctx, rawAnyAstOf(bv)),
                             bvKindWidth(bv.kind), bv.signed)
    if n.width == 8:
      bv = SymVal(kind: svBV8, bv8: wrap[Z3BitVec[8]](v.ctx, n.v.raw),
                  signed: n.signed)
    elif n.width == 16:
      bv = SymVal(kind: svBV16, bv16: wrap[Z3BitVec[16]](v.ctx, n.v.raw),
                  signed: n.signed)
  let rendered =
    if bv.kind in {svBV8, svBV16}:
      # RFC-0016 PRC-STRLIB-e (W-41e): the digits of a value of at most five
      # digits, not `str.from_int`: two `str.from_int` renders in one equality were
      # `sxUnknown`. A 32- or 64-bit value keeps `str.from_int` (W-41f:
      # two such renders in one query are still `sxUnknown`).
      #
      # RFC-0016 INT-144: the digits are a term of the value alone
      # (`bitRadixDigits` in radix 10, a `bvudiv`/`bvurem` per digit), not
      # fresh digit variables tied by a path fact: the fact-bound digits
      # left the walker's term undetermined by the value (a byte of `$x`
      # with `x` substituted did not evaluate, the
      # `tsymex_0016_int74_renderslice` evaluation pin), and put a digit sum
      # on every path that renders.
      let width = if bv.kind == svBV8: 8 else: 16
      let m = bvMagnitude(bv)
      let body = bitRadixDigits(wrap[Z3AnyAst](v.ctx, rawAnyAstOf(m)),
                                width, 10, false)
      if mayBeNegative and bv.signed:
        let neg = case bv.kind
          of svBV8: bvslt(bv.bv8, mkBitVec[8](0))
          else: bvslt(bv.bv16, mkBitVec[16](0))
        concat(ite(neg, mkString("-"), mkString("")), body)
      else:
        body
    elif mayBeNegative:
      ite(v < mkInt(0), concat(mkString("-"), toStr(mkInt(0) - v)), toStr(v))
    else:
      toStr(v)
  if bv.kind in {svBV8, svBV16, svBV32, svBV64}:
    registerIntRender(rendered, wrap[Z3AnyAst](rendered.ctx, rawAnyAstOf(bv)),
                      bvKindWidth(bv.kind), bv.signed)
  # RFC-0016 SND-STRLIT: `$n` allocates (probed), its memory is its own.
  SymVal(kind: svString, str: rendered, strBuf: sbOwned)

proc termReadsArrayOrLambda(t: Z3AnyAst): bool =
  ## RFC-0016 INT-126. Whether `t` holds a quantifier node (a `lambda`:
  ## `seq.mapi`'s function) or an array `select` anywhere in its term. No
  ## term is made; subterms are visited once, by id.
  var seen = initHashSet[int]()
  var work = @[t]
  while work.len > 0:
    let a = work.pop()
    if seen.containsOrIncl(astId(a.ctx, a.raw)): continue
    let k = getAstKind(a)
    if k == akQuantifier: return true
    if k == akApp:
      if getAppNumArgs(a) == 2 and
         declName(a.ctx, getAppDecl(a)) == "select": return true
      for i in 0 ..< getAppNumArgs(a): work.add getAppArg(a, i)
  false

proc strSetAtValue*(s: Z3String; i: Z3Int; cv: SymVal): SymVal =
  ## RFC-0005 S8ca; RFC-0016 W-42. `s` with the byte at `i` replaced by `cv`:
  ## the term `iekStrSetAt` lowers to, without its bounds sink (a caller that
  ## has read `s[i]` already forked the IndexDefect).
  # A string of known length (at most `strSetAtUnroll`): one splice per
  # position, chosen by `i` (`ite`), each at constant offsets. The
  # splice at a symbolic `i` took Z3 minutes to refute an UNSAT query
  # (`s[k] = 'z'` then `s[k] != 'z'`: 110-350 s each, measured, and as
  # long through `seq.mapi`); the unrolled form decides it at once.
  # RFC-0016 PRC-05u': the length is read off the string's structure
  # (`knownStrLen`), not only `Z3_simplify`'s fold, which leaves a byte's
  # one-character string (`gstr[0] = gstr[0]`) unknown. `swap(p[][0],
  # p[][n])` over "ab" then took `seq.mapi`, which Z3 5.1 left undecided
  # at the full 20M `seqQueryRLimit` (a SAT the unrolled form finds in
  # 0.46M units); it had been decided only because the query also held an
  # input cell's unrelated well-formedness facts, until 114mt dropped them.
  block:
    let n = knownStrLen(requireCurrentContext(), s)
    if n >= 0 and n <= strSetAtUnroll:
      let ctx = requireCurrentContext()
      let c = needleAsStr(cv, "iekStrSetAt")
      var acc = s
      for j in countdown(n - 1, 0):
        let w = concat(concat(substr(s, mkInt(0), mkInt(j)), c),
                       substr(s, mkInt(j + 1), mkInt(n - j - 1)))
        let pick = i == mkInt(j)
        acc = wrap[Z3String](ctx, checkedIte(ctx, pick.raw, w.raw, acc.raw))
      return SymVal(kind: svString, strBuf: sbOwned, str: acc)
  if cv.kind == svBV8 and not termReadsArrayOrLambda(wrap[Z3AnyAst](
       requireCurrentContext(), rawAnyAstOf(cv))):
    # `seq.mapi` over `s`: char `j` is `c` where `j == i`, else `s`'s
    # (quantifier-free, as `iekStrFromChars`). RFC-0016 INT-126: only for a
    # char term that reads no array and holds no lambda. A char read out of
    # a seq's string (`q[k][0] = q[k][0]`) is a `select` of the seq's data
    # array, and the lambda built over it leaves Z3 "Formulas should not
    # contain unbound variables" once the string is stored back into that
    # array (the PRC-05g-d shape); that char takes the splice
    # below, as a string needle (`needleAsStr`), the form PRC-05g-d uses.
    let ctx = requireCurrentContext()
    inc strCharsCounter
    let jVar = mkIntVar("__strset_j" & $strCharsCounter)
    let xVar = mkCharVar("__strset_x" & $strCharsCounter)
    let wide = wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_zero_ext(ctx.raw,
      uint32(UnicodeCharWidth - 8), cv.bv8.raw))
    let ch = wrap[Z3AnyAst](ctx,
      ctx.checkErr Z3_mk_char_from_bv(ctx.raw, wide.raw))
    let hit = jVar == i
    let body = wrap[Z3AnyAst](ctx, checkedIte(ctx, hit.raw, ch.raw,
                                               xVar.raw))
    let lam = lambdaOver2(ctx, jVar, xVar, body)
    let zero = mkInt(0)
    return SymVal(kind: svString, strBuf: sbOwned,
           str: wrap[Z3String](ctx, ctx.checkErr Z3_mk_seq_mapi(ctx.raw,
                                     lam.raw, zero.raw, s.raw)))
  let c = needleAsStr(cv, "iekStrSetAt")
  SymVal(kind: svString, strBuf: sbOwned,
         str: concat(concat(substr(s, mkInt(0), i), c),
                     substr(s, i + mkInt(1), len(s) - i - mkInt(1))))

const runeWalkCap* = 64
  ## RFC-0016 W-41g. The most rune steps `runeOffsets` unrolls: `fmt`'s
  ## widest width (`fmtWidthCap`) and its widest exact precision.

proc runeOffsets(s: Z3String; n: int): seq[Z3Int] =
  ## RFC-0016 W-41g. `unicode.runeLen`'s byte offsets over `s`, `n + 1` of
  ## them: `o[0] = 0` and `o[k + 1] = o[k] + runeLenAt(s, o[k])` while
  ## `o[k] < len(s)` (unicode.nim:54, the step 1 for a byte up to 0x7f, 2 for
  ## 0b110xxxxx, 3, 4, 5, 6 for the longer lead patterns and 1 for any other
  ## byte), else `o[k]`. Rune `k` (from 0) exists iff `o[k] < len(s)`, so the
  ## rune count capped at `n` is the number of those, and `runeOffset(s, p)`
  ## below the count is `o[p]`. A byte is a character up to 0xFF (the
  ## byte-faithful model), so the step reads every byte Nim reads.
  let byteLen = len(s)
  result = @[mkInt(0)]
  for k in 0 ..< n:
    let o = result[^1]
    let c = toCode(at(s, o))
    let step = ite(c < mkInt(0x80), mkInt(1),
               ite(c < mkInt(0xC0), mkInt(1),
               ite(c < mkInt(0xE0), mkInt(2),
               ite(c < mkInt(0xF0), mkInt(3),
               ite(c < mkInt(0xF8), mkInt(4),
               ite(c < mkInt(0xFC), mkInt(5),
               ite(c < mkInt(0xFE), mkInt(6), mkInt(1))))))))
    result.add ite(o < byteLen, o + step, o)

proc alignRuneCount(s: Z3String; w: int): Z3Int =
  ## RFC-0016 W-41g. The count `strformat.alignString` pads a width `w` by
  ## (strformat.nim:346), capped at `w` (a count of `w` or more pads nothing,
  ## so `w - count <= 0` either way): `runeLen` where `validateUtf8`
  ## (unicode.nim:176) finds the string valid, else its byte length. Read at
  ## fixed byte indices, so no offset depends on another:
  ## - a valid rune is at most 4 bytes, so a string longer than `4 (w - 1)`
  ##   has `w` runes or more if valid, and `w` bytes or more if not: `w`;
  ## - otherwise validity is local: a byte up to 0x7f; a lead `C2-DF`,
  ##   `E0-EF` or `F0-F7` followed inside the string by 1, 2 or 3
  ##   continuation bytes (`80-BF`); a continuation byte 1, 2 or 3 bytes
  ##   after a lead that long with continuation bytes between; nothing else
  ##   (`C0`, `C1`, `F8-FF`). A lead checks its continuations forward and a
  ##   continuation its lead backward, so the runs are exactly `validateUtf8`'s.
  ##   A valid string's rune count (`runeLen`'s walk takes the same steps
  ##   there) is its bytes that are not continuation bytes.
  let byteLen = strLenOf(s)
  let n = 4 * (w - 1)
  proc inR(c: Z3Int; lo, hi: int): Z3Bool = c >= mkInt(lo) and c <= mkInt(hi)
  var code: seq[Z3Int]
  for i in 0 ..< n + 3:
    code.add toCode(at(s, mkInt(i)))     # -1 past the end
  proc cont(i: int): Z3Bool = inR(code[i], 0x80, 0xBF)
  proc lead2(i: int): Z3Bool = inR(code[i], 0xC2, 0xDF)
  proc lead3(i: int): Z3Bool = inR(code[i], 0xE0, 0xEF)
  proc lead4(i: int): Z3Bool = inR(code[i], 0xF0, 0xF7)
  var valid = mkBool(true)
  var runes = mkInt(0)
  for i in 0 ..< n:
    var ok = inR(code[i], 0x00, 0x7F) or (lead2(i) and cont(i + 1)) or
             (lead3(i) and cont(i + 1) and cont(i + 2)) or
             (lead4(i) and cont(i + 1) and cont(i + 2) and cont(i + 3))
    var back = mkBool(false)
    if i >= 1: back = back or lead2(i - 1) or lead3(i - 1) or lead4(i - 1)
    if i >= 2: back = back or (cont(i - 1) and (lead3(i - 2) or lead4(i - 2)))
    if i >= 3: back = back or (cont(i - 1) and cont(i - 2) and lead4(i - 3))
    ok = ok or (cont(i) and back)
    let inside = mkInt(i) < byteLen
    valid = valid and (not inside or ok)
    runes = runes + ite(inside and not cont(i), mkInt(1), mkInt(0))
  ite(byteLen > mkInt(n), mkInt(w), ite(valid, runes, byteLen))

proc replaceAllRec(s, sub, by: Z3String): SymVal =
  ## RFC-0016 HRV-86c. `strutils.replace(s, sub, by)` on every build (under
  ## `-d:z3WithSeqReplaceAll` Z3's `str.replace_all` is only a fact of the
  ## value, where the loaded Z3 has it). strutils' loop (2.2.10,
  ## `lib/pure/strutils.nim`): an empty `sub` returns `s`; otherwise
  ## `j = s.find(sub, i)`, `s[i ..< j] & by`, `i = j + sub.len`, until no
  ## occurrence is left, then the rest of `s`: leftmost, non-overlapping,
  ## and the scan never rereads a written `by` ("aabb" with "ab" -> "" is
  ## "ab"). The same loop as a recursive definition over the unread suffix,
  ## as `count`'s (S8cf): each step consumes at least one byte, so `len(s) +
  ## 1` steps of fuel never run out and the fuel arm is never the value.
  ## The value is a fresh `r` defined in `regexRecDefConds`, with the facts
  ## of a `replace` value (`regex_parser.replaceLemmas`) in
  ## `regexRecFactConds`: a literal needle of `n` bytes removes `n` bytes
  ## per occurrence and starts at its first byte, and a one-byte needle
  ## leaves none of that byte outside a copy of `by`.
  let ctx = s.ctx
  let f = defineRecFun[Z3String, Z3Int, Z3String](ctx,
    regexFreshName("__strReplaceAll"),
    proc (self: Z3FuncDecl[(Z3String, Z3Int), Z3String]; u: Z3String;
          fuel: Z3Int): Z3String =
      let at0 = indexOf(u, sub, mkInt(0))
      let past = at0 + len(sub)
      ite(fuel <= mkInt(0) or at0 < mkInt(0), u,
          substr(u, mkInt(0), at0) & by &
            self(substr(u, past, len(u) - past), fuel - mkInt(1))))
  let term = ite(len(sub) == mkInt(0), s, f(s, len(s) + mkInt(1)))
  var facts = ReplaceFacts(mn: 0, mx: -1, first: pcreAnyByte)
  let subS = simplifyBounded(sub)
  let subLen = simplifyBounded(len(sub))
  if foldedLiteral(subS):
    let codes = getStringContents(subS)
    if codes.len >= 1 and codes[0] <= 0xFF:
      facts.mn = codes.len
      facts.mx = codes.len
      facts.first = {char(codes[0])}
      if codes.len == 1: facts.sure = {char(codes[0])}
  elif getAstKind(subLen) == akNumeral:
    let n = parseInt(getNumeralString(subLen))
    if n >= 1:
      facts.mn = n
      facts.mx = n
  let r = mkStringVar(regexFreshName("__strReplaceAllValue"))
  regexRecDefConds.add r == term
  for d in replaceLemmas(s, by, r, facts, regexFreshName):
    regexRecFactConds.add d
  SymVal(kind: svString, str: r)

proc lowerStrArm*(env: Env, e: IRExpr): SymVal =
  ## Stage 7 (CR-7) Cluster S extraction. Called from `lower`'s case arm for
  ## `iekStrLit` and `StrOpKinds`. Params: `env` and `e` are the same as
  ## `lower`'s; `proto` is NOT used by any string arm. Calls `lower`
  ## recursively (forward-declared above).
  ##
  ## Shared-symbol dependencies for Stage 8 include-ordering:
  ##   mkString, mkInt, at, toCode, substr, contains, startsWith, endsWith,
  ##   indexOf, replaceAll, joinStrSeq, mkConcreteStrSeq,
  ##   parseNimRegexToZ3Regex, intToBv, mkConstArray, store, toStr, toInt,
  ##   ite, len, concat, liftBV, toZ3Int, syncParseIntRaiseCond,
  ##   parseIntRaiseConds,
  ##   syncStrIndexOobCond, strIndexOobConds,
  ##   SymexUnsupportedStringOpError, SymexZ3StringIncompleteError,
  ##   SymexUnsupportedRegexError, StrOpKinds
  case e.kind
  of iekStrLit:
    SymVal(kind: svString, str: mkString(e.sval), strBuf: sbLiteral)
  of iekStrLen:
    # Phase 15 S3. `s.len` → Z3 `(str.len s)`. Under the ≤0xFF byte-faithful
    # constraint (asserted at allocation, ADR-0006) the Z3 character count
    # equals the Nim byte length, so this is exact.
    let recv = lowerStrOperand(env, e.strArgs[0])
    requireStr(recv, "iekStrLen")
    if e.strOp.startsWith("alignLen:"):
      # RFC-0016 W-41g. `alignString`'s count, capped at the width
      # (`alignRuneCount`). Exact on every byte string.
      let w = parseInt(e.strOp["alignLen:".len .. ^1])
      return SymVal(kind: svInt, zi: alignRuneCount(recv.str, w))
    if e.strOp.startsWith("runeCut:") and
       parseInt(e.strOp["runeCut:".len .. ^1]) <= runeWalkCap:
      # RFC-0016 W-41g. `formatValue` of a string with a precision `p`
      # (strformat.nim:624): below the rune count it keeps the bytes before
      # rune `p` (`runeOffset`), else all of them. Rune `p` exists iff its
      # offset is inside the string, and is then that offset. Exact on every
      # byte string (no `validateUtf8` here: `runeLen` and `runeOffset` step
      # the same way over invalid bytes).
      let p = parseInt(e.strOp["runeCut:".len .. ^1])
      let byteLen = strLenOf(recv.str)
      let op = runeOffsets(recv.str, p)[p]
      return SymVal(kind: svInt, zi: ite(op < byteLen, op, byteLen))
    if e.strOp.startsWith("runeCut:"):
      # RFC-0016 PRC-STRLIB-f (W-41f). A precision `p` above `runeWalkCap`
      # (the exact form is above): `formatValue` keeps the first `p` RUNES
      # (`runeOffset`) when `p` is below the rune count, `min(p, len)` bytes
      # where every byte is ASCII. A string with a byte above 0x7f is the
      # deposit `nonAscii`: `drainUninitReads` forks the continuation, clean
      # where it does not hold (exact) and tainted where it does, the count
      # there a fresh one in [min(p, len), len] (a rune is at least one byte),
      # so an UNSAT is withheld and a SAT replay-gated on those paths only.
      let byteLen = strLenOf(recv.str)
      let nonAscii = not matches(recv.str,
                                 star(range(mkString("\x00"), mkString("\x7f"))))
      syncUninitReadCond(nonAscii, seZ3StringIncomplete,
        "a precision above " & $runeWalkCap & " over a string with a byte " &
        "above 0x7f keeps a byte count the model does not read: the cut " &
        "text past it is a fresh count (" &
        facetNote("strformat.alignString/nonAscii") & ")")
      let fresh = mkIntVar(freshDegradeName("__fmtRuneLen"))
      let p = parseInt(e.strOp["runeCut:".len .. ^1])
      let kept = ite(mkInt(p) < byteLen, mkInt(p), byteLen)
      stripDecompConds.add fresh >= kept
      stripDecompConds.add fresh <= byteLen
      return SymVal(kind: svInt, zi: ite(nonAscii, fresh, kept))
    SymVal(kind: svInt, zi: strLenOf(recv.str))   # RFC-0016 INT-57
  of iekStrAt:
    # Phase 15 S3 / RFC-chapulin-hardening SND-4 (ADR-0024). `s[i]` (read) → a
    # Nim `char` (svBV8 unsigned). The Z3 bridge: `at(s, i)` is a 1-char
    # Z3String; `toCode(.)` is its codepoint as Z3Int, which under ≤0xFF is
    # exactly the byte value 0..255 (== Nim byte index == Z3 position). We
    # narrow that Z3Int to a BV8 char. `char` classifies (Z3c) to unranged
    # tInt(8, unsigned), i.e. svBV8 — so `s[i] == 'c'` compares two svBV8
    # values via the existing path.
    #
    # SND-4: an out-of-range `i` (< 0 or >= s.len) is a REAL Nim `IndexDefect`
    # — deposit the OOB predicate into `strIndexOobConds` (mirroring the
    # `parseIntRaiseConds`/`divByZeroConds`/`overflowConds` lowering-sink →
    # drain-fork pattern; `drainStrIndexRaises`, folded into
    # `drainScalarRaiseForks`, forks the raise at the statement boundary).
    # The value computed below (`toCode(at(...))` — which, per Z3 spec,
    # degenerates an OOB `i` to the empty string / -1 → BV8 0xFF) is left
    # UNCHANGED and is only ever OBSERVED on the in-bounds survivor path (the
    # OOB predicate's negation is asserted there via `defectSurvivorPc`).
    let recv = lowerStrOperand(env, e.strArgs[0])
    requireStr(recv, "iekStrAt")
    let idx = lowerStrOperand(env, e.strArgs[1])
    let idxZi = toZ3Int(idx)
    let strLenZi = strLenOf(recv.str)      # RFC-0016 INT-74
    let inLoCond = idxZi >= mkInt(0)
    let inHiCond = idxZi < strLenZi
    let oob = not (inLoCond and inHiCond)
    if e.strOp == cstringIndexOp: lowerHooks.depositUndefinedOob(oob)   # RFC-0016 INT-87
    else: lowerHooks.depositStrIndexOob(oob)
    # RFC-0016 INT-74: a byte of a rendering (or of a slice or concatenation
    # over one) at a fixed index is a bit-vector formula (`strByteAt`).
    liftBV(strByteAt(recv.str, idxZi), false)
  of iekStrSubstr:
    # Phase 15 S3. `s[a..b]` → Z3 `(seq.extract s a (b-a+1))` (substr's
    # (offset, length) convention). Byte-offset slice. The parser already
    # adjusted `..<` to an inclusive `b`. strArgs = [recv, lo, hi] (`substr`'s
    # one-bound overload: [recv, lo]). RFC-0005 S8g: the slice forks its
    # IndexDefect / RangeDefect, and `substr` clamps (below).
    let recv = lowerStrOperand(env, e.strArgs[0])
    requireStr(recv, "iekStrSubstr")
    if e.strOp == "runePrefix":
      # RFC-0016 W-41g. `fmt`'s precision cut, `substr(s, 0, kept - 1)` with
      # `0 <= kept <= len(s)` (strOp "runeCut:<p>"): a fresh string `pre`
      # with `s = pre & post` and `len(pre) = kept`, the same value. A
      # constant, so a comparison with a literal reads it as one slice
      # (`catLitCmp`) and the alignment's byte reads are of it, not of a
      # slice at a computed length.
      let kept = toZ3Int(lowerStrOperand(env, e.strArgs[2])) + mkInt(1)
      let pre = mkStringVar(freshDegradeName("__fmtCutPre"))
      let post = mkStringVar(freshDegradeName("__fmtCutPost"))
      stripDecompConds.add recv.str == concat(pre, post)
      stripDecompConds.add len(pre) == kept
      return SymVal(kind: svString, str: pre, strBuf: sbOwned)
    # v66 (round-4 Slice A, CR-17 class): a slice BOUND that lowered as a
    # BITVECTOR (a free int param — BV64-allocated) would bridge via bv2int
    # into a String+Int+BV mixed query — EMPIRICALLY a Z3 non-terminator on
    # the UNSAT side (bisected while landing v66: `len(s[0 ..< i]) == i + 1`
    # with a BV-sorted `i` hung > 3 h; the identical query with an
    # Int-sorted bound decides instantly). Field-realistic bounds — `find`
    # results, `len` arithmetic, int literals — are Int-sorted and PROVE.
    # Decline the BV shape classified (Invariant 3); the Int-representation
    # pre-pass for string-adjacent int params is the recorded round-5 lift.
    # Bounds are lowered with an svInt PROTO so int LITERALS (and any
    # proto-adaptable expression) arrive Int-sorted; only a genuinely
    # BV-allocated variable ignores the proto and reaches the decline.
    #
    # Round-6 N31 (walker v100): the decline USED TO `raise` a
    # `SymexUnsupportedStringOpError` directly, which is exactly the
    # C-backend goto-exception hazard ADR-0023/SND-3 was written to ban from
    # `lower()` (see `loweringDidDegrade`'s doc comment and the CR-17(a)
    # ordering-comparison guard a few hundred lines up in runtime.nim, which
    # already uses the in-band pattern for the identical reason). A `raise`
    # reached from inside two or more nested `walkBlock` frames (e.g. this
    # closed form built for a scan loop sitting inside an explicit `block:`,
    # itself inside the proc body's own top-level block) is silently LOST by
    # Nim's C-backend goto-based unwind — `lower()` returns as if nothing
    # happened, no `SymexErrorInfo` is recorded, `w.sawUnknown` is never set,
    # and the caller's `seq[Path]` ends up with zero survivors for that
    # branch, which the walker then reports as genuine UNSAT rather than the
    # honest decline (container-verified: a two-hop literal-seeded local
    # feeding this closed form's counter, wrapped in a `block:`, made a
    # concretely-reachable post-block target report false `sxUnsat` on the
    # `c` backend). Fixed by degrading IN-BAND: record the classified error,
    # set the SND-1 taint signal, and return a fresh unconstrained `svString`
    # so the walk continues soundly — `drainPendingLowerEffects` (the
    # mandatory drain at every `lower()` call site inside `walk`) forks the
    # path `uncertain` and sets `w.sawUnknown` regardless of nesting depth,
    # so the verdict is now `sxUnknown` + `seUnsupportedStringOp` at ANY
    # nesting depth, exactly matching the shallow (unnested) case this
    # already worked for.
    #
    # CORRECTION (Round-6 N36, walker v101): the claim two lines above this
    # comment's PRIOR wording made — "degrading IN-BAND like every other
    # `lower()` site in this class" — was FALSE when N31 landed: this
    # `iekStrSubstr` site (and the unrelated CR-17(a) ordering-comparison
    # guard/`cmpString` fallback it drew the analogy from) were the ONLY
    # in-band string-family degrades at the time; every OTHER raw raise in
    # this file (`requireStr`, `needleAsStr`, the join/split/regex/bytes/
    # radix/case-fold arms, the "not modeled" catch-all — enumerated in
    # N36's handoff) was still a raw, unconverted `raise` carrying the exact
    # same hazard this comment describes. N36 (walker v101) closes that gap
    # for the WHOLE class at once — NOT by converting each of those sites
    # in-band the way this one is, but by catching every classified carrier
    # `lowerStrArm` can raise at the SINGLE call site in `lower`'s dispatch
    # (`degradeStrArm`, `runtime.nim`, immediately above `lower`'s
    # definition) — so the claim is now actually true, file-wide, though by
    # a different (chokepoint, not per-site) mechanism than this comment
    # originally implied.
    let intProto = some(SymVal(kind: svInt, zi: mkInt(0)))
    let loSV = lowerStrOperand(env, e.strArgs[1], intProto)
    # RFC-0005 S8g: `substr(s, first)` (the one-bound overload) has no
    # `last`; it is `high(s)`.
    let hiSV = if e.strArgs.len >= 3: lowerStrOperand(env, e.strArgs[2], intProto)
               else: SymVal(kind: svInt, zi: len(recv.str) - mkInt(1))
    if not isIntBridgeableBound(loSV) or not isIntBridgeableBound(hiSV):
      queueDegrade(seUnsupportedStringOp,
        "iekStrSubstr: slice bound lowered as " & plainEnglishSymValKind(loSV.kind) & "/" &
             plainEnglishSymValKind(hiSV.kind) & " — a bitvector-represented bound would bv2int-" &
             "bridge into Sequence theory, a Z3 non-termination shape " &
             "(CR-17 class; bounds from find/len/literals prove) " &
             "(→ sxUnknown, Invariant 3)")
      var fresh: seq[Z3Bool]
      return allocateSym(tString(), "__strSubstrBoundDegrade", fresh, false, @[])
    # RFC-0016 W-36h: a bound that is a bit-vector (a `var` local, a field,
    # a call result) is its signed Int view (`isIntBridgeableBound`).
    let lo = toZ3Int(loSV)
    let hi = toZ3Int(hiSV)
    let lenS = strLenOf(recv.str)          # RFC-0016 INT-74
    if e.strOp == "substr":
      # RFC-0005 S8g: `substr` CLAMPS (system.nim: `first = max(first, 0)`,
      # `L = max(min(last, high(s)) - first + 1, 0)`) and never raises:
      # `substr("abc", -2, 1) == "ab"`, `substr("abc", 1, 9) == "bc"`. It
      # was the raw Z3 extract, whose negative offset gives "" -- a false
      # `sxUnsat` for every target reachable through a clamped bound.
      let first = ite(lo < mkInt(0), mkInt(0), lo)
      let last = ite(hi < lenS - mkInt(1), hi, lenS - mkInt(1))
      let l0 = (last - first) + mkInt(1)
      let length = ite(l0 < mkInt(0), mkInt(0), l0)
      SymVal(kind: svString, str: substr(recv.str, first, length))
    else:
      # RFC-0005 S8g: `s[a .. b]` (system's `[]`(s, HSlice)) builds
      # `newString(L)` with `L = b - a + 1` a `Natural` -- `L < 0` raises
      # `RangeDefect` -- then copies `s[i + a]` for `i in 0 ..< L`, so an
      # out-of-bounds bound raises `IndexDefect` only when `L > 0` (an
      # empty slice reads nothing). It raised nothing at all: the Z3
      # extract clamped, so `s[1 .. 7]` of a 3-byte string was "bc".
      let length = (hi - lo) + mkInt(1)
      let idxOob = (length > mkInt(0)) and ((lo < mkInt(0)) or (hi >= lenS))
      syncStrIndexOobCond(idxOob)
      let negLen = length < mkInt(0)
      syncRangeDefectCond(negLen)
      SymVal(kind: svString, str: substr(recv.str, lo, length))
  of iekStrContains:
    # Phase 15 S4. `s.contains(sub)` / `sub in s` → Z3 `(seq.contains s sub)`.
    # `sub in s` semchecks to `contains(s, sub)`; the parser's itString call-guard
    # routes BOTH to iekStrContains (NOT iekContains, the seq/table/set path).
    # strArgs = [recv, sub].
    let recv = lowerStrOperand(env, e.strArgs[0])
    requireStr(recv, "iekStrContains")
    # v65: char needle bridged via needleAsStr (s.contains('x') lowers svBV8).
    let sub = needleAsStr(lowerStrOperand(env, e.strArgs[1]), "iekStrContains")
    SymVal(kind: svBool, bo: contains(recv.str, sub))
  of iekStrStartsWith:
    # Phase 15 S4. `s.startsWith(prefix)` → Z3 `(seq.prefixof prefix s)`. nim-z3's
    # `startsWith(a, prefix)` arg order already matches Nim's `(s, prefix)`.
    # strArgs = [recv, prefix].
    let recv = lowerStrOperand(env, e.strArgs[0])
    requireStr(recv, "iekStrStartsWith")
    # v65: char needle bridged via needleAsStr (strutils has a char overload).
    let prefix = needleAsStr(lowerStrOperand(env, e.strArgs[1]), "iekStrStartsWith")
    SymVal(kind: svBool, bo: startsWith(recv.str, prefix))
  of iekStrEndsWith:
    # Phase 15 S4. `s.endsWith(suffix)` → Z3 `(seq.suffixof suffix s)`. nim-z3's
    # `endsWith(a, suffix)` arg order matches Nim's `(s, suffix)`.
    # strArgs = [recv, suffix].
    let recv = lowerStrOperand(env, e.strArgs[0])
    requireStr(recv, "iekStrEndsWith")
    # v65: char needle bridged via needleAsStr (strutils has a char overload).
    let suffix = needleAsStr(lowerStrOperand(env, e.strArgs[1]), "iekStrEndsWith")
    # RFC-0016 W-41l: a literal suffix of a concatenation of renderings,
    # literals and fills (a `fmt` text) is a formula over the parts' values
    let byParts = catSuffixLit(recv.str, suffix)
    if byParts.isSome: return SymVal(kind: svBool, bo: byParts.get)
    SymVal(kind: svBool, bo: endsWith(recv.str, suffix))
  of iekStrFind:
    # Phase 15 S4 (+ RFC-chapulin-hardening Q1, ADR-0025: optional 3rd `start`
    # operand). `s.find(sub)` / `s.find(sub, start)` (strutils.find) → Z3
    # `indexOf(s, sub[, start])` (`Z3_mk_seq_index`), the BYTE offset of the
    # first occurrence AT OR AFTER `start` (default 0), or -1 when absent.
    # Under the ≤0xFF byte-faithful constraint (ADR-0006) a Z3 position offset
    # equals a Nim byte index, so no codepoint adjustment is needed. The
    # absent case (-1) is a valid SMT integer, never a crash.
    # strArgs = [recv, sub] (2-arg form, offset-0 `indexOf` overload) OR
    # [recv, sub, start] (3-arg form, `start` toZ3Int'd — Q1's dependent-scan
    # closed form emits this arity to encode `find(s, delim, currentIndex)`).
    # Before Q1, a caller-written 3-arg `s.find(sub, start)` already parsed
    # (the strArgs-collection loop is arity-agnostic) but `start` was
    # SILENTLY DROPPED here — a latent unsoundness (wrong verdict, not even a
    # clean degrade) fixed as part of this same slice.
    let recv = lowerStrOperand(env, e.strArgs[0])
    requireStr(recv, "iekStrFind")
    if e.strOp.startsWith("find:set:"):
      return lowerFindSet(recv.str, e.strOp, last = false)
    # v65: char needle bridged via needleAsStr — `rest.find(']')` was the
    # first walker-backlog entry the round-3 Defect net caught in the field
    # (the real parseTftpUri).
    let sub = needleAsStr(lowerStrOperand(env, e.strArgs[1]), "iekStrFind")
    # RFC-0005 S8ag: a one-character literal needle -- every closed form
    # of the scan idiom (Q1's `tryRecognizeScanIdiom`, B3's
    # `tryRecognizeScanPairIdiom`, B4's `tryRecognizeAccumulatingScan`)
    # finds one, as does a caller's `s.find(':')` -- lowers to a fresh Int
    # with the split axioms (`lowerIndexSplit`, `indexSplitAxioms`), which
    # every query reaching it asserts (`indexSplitRoots`). The same value
    # in every model; Z3's own `str.indexof` ran out of 20M units on a
    # five-deep readCString chain the split decides in under 5M.
    # RFC-0005 S8au: every needle splits -- a literal of any length and a
    # computed one (`splitNeedle`; the axioms cover the empty needle and
    # the overlap of a longer one, `indexSplitAxioms`).
    let start = if e.strArgs.len >= 3: toZ3Int(lowerStrOperand(env, e.strArgs[2]))
                else: mkInt(0)
    SymVal(kind: svInt, zi: lowerIndexSplit(recv.str, splitNeedle(sub), start))
  of iekStrRfind:
    # RFC Cluster 3 M3. `s.rfind(sub)` (strutils.rfind) → Z3 `lastIndexOf(s,
    # sub)` (`Z3_mk_seq_last_index`), the BYTE offset of the LAST occurrence, or
    # -1 when absent — a near-clone of `iekStrFind` above, but native
    # `lastIndexOf` instead of `indexOf` (nim-z3 `src/z3/sequence.nim:199`, a
    # Sequence-theory primitive, not a bounded scan). Same byte-faithful
    # (ADR-0006) offset convention as `find`; strArgs = [recv, sub].
    let recv = lowerStrOperand(env, e.strArgs[0])
    requireStr(recv, "iekStrRfind")
    if e.strOp.startsWith("rfind:set:"):
      return lowerFindSet(recv.str, e.strOp, last = true)
    # v65: char needle bridged via needleAsStr (`hostPort.rfind(':')`).
    let sub = needleAsStr(lowerStrOperand(env, e.strArgs[1]), "iekStrRfind")
    # RFC-0005 S8au: split like `find` (`lowerIndexSplit`, `last`): the
    # last occurrence `s = pre ++ c ++ post` with no `c` past it. Z3's
    # `seq.last_indexof` and Nim's `rfind` agree, the empty needle
    # included (`len(s)`, probed on both Z3 versions).
    SymVal(kind: svInt, zi: lowerIndexSplit(recv.str, splitNeedle(sub),
                                            mkInt(0), last = true))
  of iekStrCount:
    # RFC-0005 S8cf (item 11). `strutils.count(s, sub)`, non-overlapping: a
    # recursive definition (`fuel` as S8bi's) with the facts Z3's unfolding
    # does not reach. The value is a fresh `v` whose definition sits in
    # `regexRecDefConds`, as `replace`'s does, so step 0 decides the query
    # on the facts alone. RFC-0016 CRH-07: S8cf had inlined the term instead,
    # because a second definition naming the first (`count` over a `replace`
    # value) crashed in `checkExact`'s substitution, which held an unowned
    # `Z3_substitute` result; that is fixed there. RFC-0016 S8co (PRC-33
    # item 9): `count:over`, the
    # overlapping count, steps past the occurrence's first byte instead of
    # its end; `count:set:<chars>` counts the receiver's bytes in the set,
    # one byte per step. strutils' loops, read off `lib/pure/strutils.nim`
    # (2.2.10): `i = s.find(sub, i)`, then `inc i` or `i += sub.len`; and
    # `for c in s: if c in subs: inc result`.
    let recv = lowerStrOperand(env, e.strArgs[0])
    requireStr(recv, "iekStrCount")
    let ctx = recv.str.ctx
    if e.strOp.startsWith("count:set:"):
      var cs: set[char]
      for c in e.strOp["count:set:".len .. ^1]: cs.incl c
      let member = byteSetRe(cs)
      let f = defineRecFun[Z3String, Z3Int, Z3Int](ctx,
        regexFreshName("__strCountSet"),
        proc (self: Z3FuncDecl[(Z3String, Z3Int), Z3Int]; u: Z3String;
              fuel: Z3Int): Z3Int =
          ite(fuel <= mkInt(0) or len(u) <= mkInt(0), mkInt(0),
            ite(matches(substr(u, mkInt(0), mkInt(1)), member), mkInt(1),
                mkInt(0)) +
              self(substr(u, mkInt(1), len(u) - mkInt(1)), fuel - mkInt(1))))
      let s = recv.str
      let v = f(s, len(s) + mkInt(1))
      # The bounds; none counted exactly when no byte of `s` is in the set
      # (as `contains` facts for a small set, as `replaceLemmas` states
      # `first`), all of them exactly when every byte is.
      let anyB = star(byteSetRe(pcreAnyByte))
      var some = matches(s, concat(@[anyB, member, anyB]))
      if cs.card <= 32:
        var first = true
        for c in cs:
          let hit = contains(s, simplifyBounded(fromCode(mkInt(ord(c)))))
          some = (if first: hit else: some or hit)
          first = false
      regexRecFactConds.add (v >= mkInt(0)) and (v <= len(s)) and
        (some == (v >= mkInt(1))) and (matches(s, star(member)) == (v == len(s)))
      return SymVal(kind: svInt, zi: v)
    let sub = needleAsStr(lowerStrOperand(env, e.strArgs[1]), "iekStrCount")
    let over = e.strOp == "count:over"
    let f = defineRecFun[Z3String, Z3Int, Z3Int](ctx,
      regexFreshName("__strCount"),
      proc (self: Z3FuncDecl[(Z3String, Z3Int), Z3Int]; u: Z3String;
            fuel: Z3Int): Z3Int =
        let at0 = indexOf(u, sub, mkInt(0))
        let past = at0 + (if over: mkInt(1) else: len(sub))
        ite(fuel <= mkInt(0), mkInt(0),
          ite(at0 < mkInt(0), mkInt(0),
              mkInt(1) + self(substr(u, past, len(u) - past), fuel - mkInt(1)))))
    let v = mkIntVar(regexFreshName("__strCountValue"))
    regexRecDefConds.add v == f(recv.str, len(recv.str) + mkInt(1))
    # Occurrences start at distinct positions, at most `len(s) - len(sub) +
    # 1` of them; without overlap they are disjoint as well.
    let bound = (if over: implies(v >= mkInt(1),
                                  v + len(sub) <= len(recv.str) + mkInt(1))
                 else: v * len(sub) <= len(recv.str))
    regexRecFactConds.add (v >= mkInt(0)) and bound and
      implies(contains(recv.str, sub), v >= mkInt(1)) and
      implies(v >= mkInt(1), contains(recv.str, sub))
    SymVal(kind: svInt, zi: v)
  of iekStrReplaceAll:
    # Phase 15 S5 / RFC-0005 S8c. `strutils.replace(s, sub, by)` replaces
    # EVERY occurrence (both overloads: `string` and `char` sub/by), so it is
    # Z3 `(seq.replace_all s sub by)` (`Z3_mk_seq_replace_all`). S8c deleted
    # the first-occurrence model the stdlib call used to reach (a false
    # verdict: `"foofoo".replace("foo","bar")` is `"barbar"`, not
    # `"barfoo"`) and the name-only `replaceAll` entry that reached this one
    # (Nim's stdlib has no `replaceAll`). strArgs = [recv, sub, by]; a `char`
    # sub/by is bridged to its 1-char string by `needleAsStr` (exact under
    # the byte-faithful domain), exactly as the `char` overload behaves.
    #
    # Operands are lowered first (RFC-0005 S5), so an operand's raise fork is
    # kept on every build.
    let recv = lowerStrOperand(env, e.strArgs[0])
    requireStr(recv, "iekStrReplaceAll")
    let old = needleAsStr(lowerStrOperand(env, e.strArgs[1]), "iekStrReplaceAll")
    let neu = needleAsStr(lowerStrOperand(env, e.strArgs[2]), "iekStrReplaceAll")
    if e.strArgs[1].kind == iekStrLit and e.strArgs[1].sval.len == 0:
      # strutils: `if subLen == 0: result = s` -- an empty `sub` returns the
      # receiver unchanged. Exact, and needs no Z3 op (so no version gate).
      # (SMT-LIB's `str.replace_all` agrees; Z3's first-occurrence `replace`
      # would PREPEND `by`.)
      recv
    else:
      # RFC-0016 HRV-86c. strutils' loop itself as a recursive definition,
      # on every build (it was a fresh string, `seZ3VersionMissing`).
      let v = replaceAllRec(recv.str, old, neu)
      when defined(z3WithSeqReplaceAll):
        # The opt-in native op, where the loaded Z3 exports it, is one more
        # fact of the value (`regexRecFactConds`: asserted only in the
        # definition-free first step, whose UNSAT is the query's own), not
        # its definition. As the definition it left `s.len == 6 and
        # s.replace("foo", "bar") == "barbar"` `unknown` on Z3 5.1.0
        # (incomplete theory seq), which the recursive term decides `sat`
        # (`tsymex_0016_hrv86c_z3gate`). A Z3 without
        # `Z3_mk_seq_replace_all` (4.13.4) gets no such fact: nim-z3's
        # `replaceAll` would raise `Z3FeatureUnavailableError` there.
        if Z3_mk_seq_replace_allAvailable():
          regexRecFactConds.add v.str == replaceAll(recv.str, old, neu)
      v
  of iekStrJoin:
    # Phase 15 S5. `xs.join(sep)` → Z3 concat of `xs` with `sep` interleaved.
    # strArgs = [recv(seq[string]), sep]. Tractable only over a CONCRETE-length
    # seq (the split special cases produce one); a symbolic-length join would
    # need an unbounded fold — classified seZ3StringIncomplete.
    let recv = lowerStrOperand(env, e.strArgs[0])
    if recv.kind != svSeq or recv.seqElemTy.kind != itString:
      # RFC-0005 S8bw (item 1): the stand-in of an earlier in-band decline
      # (a `seq[string]` global read before any write was an int). This was
      # a `doAssert`, a `weInternalWalkerFault` (`gStrs.join(",")`).
      return degradeAlloc(tString(), feUnsupportedExprKind,
        "join: receiver lowered to " & plainEnglishSymValKind(recv.kind) &
          ", not a seq[string] -- degraded to sxUnknown " &
          "(feUnsupportedExprKind)", "__joinRecvDegrade")
    let sep = lowerStrOperand(env, e.strArgs[1])
    requireStr(sep, "iekStrJoin")
    if getAstKind(recv.seqLen) != akNumeral: # [placeholder-audited]
      raise (ref SymexZ3StringIncompleteError)(  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36)]
        msg: "join over a symbolic-length seq[string] is not bounded-encodable " &
             "(general path → sxUnknown)")
    SymVal(kind: svString, str: joinStrSeq(recv, sep.str))
  of iekStrSplit:
    # Phase 15 S5; RFC-0016 PRC-STRLIB (W-41). `strutils.split(s, sep,
    # maxsplit)`, the parser's `split:<c|s|t>:<maxsplit>:<separator>` (a char,
    # a `set[char]` or a string separator, each a literal, and a literal
    # `maxsplit`). Three cases:
    #   (a) an empty string separator: Nim's `split` never matches an empty
    #       separator (`substrEq` of "" is false, strutils.nim:509-538), so
    #       the result is one part, the receiver, for ANY receiver and
    #       `maxsplit` (RFC-0005 S8g; pinned natively, `maxsplit` included).
    #   (b) a receiver that is a literal at walk time (a literal, or a name
    #       bound to one): the split is computed here by Nim's own `split`
    #       with the same arguments, exact by construction, no quantifier.
    #   (c) a symbolic receiver: the parts are a symbolic-length seq of
    #       strings free of the separator, a universal quantifier over a
    #       symbolic seq (a Z3 string-solver hang risk), so the call declines
    #       by the `strutils.split/symbolicReceiver` facet (STY-06).
    let parts4 = e.strOp.split(':', 3)
    if parts4.len != 4 or parts4[0] != "split":
      # a `split` whose separator is not a char, a set or a string (the
      # parser's route above takes those): not modelled
      raise (ref SymexUnsupportedStringOpError)(op: e.strOp,  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36)]
        msg: "string op `" & e.strOp & "` is not modeled: its separator is " &
             "not a char, a set or a string")
    let mode = parts4[1]
    let maxsplit = parseInt(parts4[2])
    let sepText = parts4[3]
    # The receiver is lowered BEFORE any decline: the kind is
    # `dcFreshSymbol`, so the receiver's raise forks may not be dropped with
    # the op (`s.split($(a div b))`, RFC-0005 S5).
    let recv = lowerStrOperand(env, e.strArgs[0])
    requireStr(recv, "iekStrSplit")
    if mode == "t" and sepText.len == 0:
      let arr = store(mkConstArray[Z3Int, Z3String](mkString("")), mkInt(0),
                      recv.str)
      return SymVal(kind: svSeq, seqLen: mkInt(1), seqDataRaw: toAnyAst(arr),
                    seqElemTy: tString())
    var sepVar = sepText
    var sepKnown = mode != "v"
    if mode == "v":
      # a string separator that is an operand: lowered here, after the
      # receiver, as Nim evaluates them
      let sepSym = lowerStrOperand(env, e.strArgs[1])
      requireStr(sepSym, "iekStrSplit")
      let sl = literalStringBytes(sepSym.str)
      if sl.ok:
        sepVar = sl.s
        sepKnown = true
        if sepVar.len == 0:
          let arr = store(mkConstArray[Z3Int, Z3String](mkString("")),
                          mkInt(0), recv.str)
          return SymVal(kind: svSeq, seqLen: mkInt(1),
                        seqDataRaw: toAnyAst(arr), seqElemTy: tString())
    let lit = literalStringBytes(recv.str)
    if mode == "w":
      # RFC-0016 PRC-STRLIB-b (W-41b): `splitWhitespace`, folded for a
      # literal receiver by Nim's own routine; a symbolic one is the facet.
      if not lit.ok:
        return boundedSplitWs(recv.str, maxsplit)
      let wparts = lit.s.splitWhitespace(maxsplit)
      let wcap = currentMaxSplitParts
      if wcap > 0 and wparts.len > wcap:
        raise (ref SymexZ3StringIncompleteError)(  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36)]
          msg: "concrete splitWhitespace produces " & $wparts.len &
               " parts (cap=" & $wcap & " maxSplitParts); classify sxUnknown")
      return mkConcreteStrSeq(wparts)
    if lit.ok and sepKnown:
      let parts =
        case mode
        of "c": lit.s.split(sepText[0], maxsplit)
        of "s":
          var cs: set[char]
          for c in sepText: cs.incl c
          lit.s.split(cs, maxsplit)
        else: lit.s.split(sepVar, maxsplit)
      # CR-11/CR-18: a separator that appears rarely in a large literal can
      # still produce O(literal_len) parts, the same DoS risk as a huge store
      # chain.
      let splitCap = currentMaxSplitParts
      if splitCap > 0 and parts.len > splitCap:
        raise (ref SymexZ3StringIncompleteError)(  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36)]
          msg: "concrete split produces " & $parts.len & " parts (cap=" &
               $splitCap & " maxSplitParts); classify sxUnknown to prevent " &
               "compile-time DoS from huge-literal Z3 store chain")
      return mkConcreteStrSeq(parts)
    # RFC-0016 PRC-STRLIB-c (W-41c): a symbolic receiver by a literal
    # separator, unrolled to `splitUnrollParts` parts, the paths past them
    # tainted (`boundedSplit`).
    if sepKnown and (mode != "t" or sepText.len > 0):
      case mode
      of "c": return boundedSplit(recv.str, sepText.substr(0, 0), maxsplit)
      of "s":
        # RFC-0016 PRC-STRLIB-e (W-41e): a set, by the class decomposition
        # (`boundedSplitSet`; a min over `indexof` hung Z3)
        var cs: set[char]
        for c in sepText: cs.incl c
        if cs.card > 0: return boundedSplitSet(recv.str, cs, maxsplit)
      else:
        if sepVar.len > 0:
          return boundedSplit(recv.str, sepVar, maxsplit)
    raise (ref SymexZ3StringIncompleteError)(  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36)]
      msg: "string.split of a symbolic receiver by a set, or by a separator " &
           "that is not a literal, is not bounded-encodable -- " &
           facetNote("strutils.split/symbolicReceiver"))
  of iekStrMatch, iekStrFindRe, iekStrCaptureRe:
    # Phase 15 S6b; RFC-0005 S8ay. Every `std/re` entry point but replace
    # (see `lowerRegexCall`); RFC-0005 S8bb: and a captures overload's
    # groups.
    lowerRegexCall(env, e)
  of iekStrReplaceRe:
    # Phase 15 S6b; RFC-0005 S8aw, S8ay. `s.replace(re"…", repl)`: every
    # leftmost non-overlapping PCRE match replaced, lowered by the walker
    # for the shapes `regexReplaceShape` accepts (see the S8aw block above
    # `lowerStrArm`), and RFC-0005 S8bb for every other pattern PCRE's
    # priority run reads (`regex_parser.replaceRunZ3`).
    #
    # RFC-0005 S5: operands lowered and the pattern parsed BEFORE any
    # decline -- `seZ3StringIncomplete` is `dcFreshSymbol`, so the decline
    # must drop no operand raise fork. RFC-0005 S8ay: a pattern PCRE
    # rejects is a `RegexError` raise (`regexRejected`), and the parser
    # lowers no `by` for it (`re` raises before `by` is evaluated).
    let sp = decodeRegexSpec(e.strOp)
    let recv = lowerStrOperand(env, e.strArgs[0])
    requireStr(recv, "iekStrReplaceRe")
    let pr = walkerSpec(sp)
    if pr.status == psRejected:
      return regexRejected(pr.errMsg, svString)
    let repl = lowerStrOperand(env, e.strArgs[1])
    requireStr(repl, "iekStrReplaceRe")
    regexOutcomeGate(sp, pr)
    # RFC-0005 S8bb (item 6): every pattern the priority run reads. The
    # S8aw / S8ay shapes keep their lowering; any other (an alternation, an
    # anchor, a pattern that matches empty, a newline convention's dot) is
    # the run's (`regex_parser.replaceRunZ3`). RFC-0005 S8bj: a verb, a
    # `(?m)` anchor, UTF mode or an observable CRLF start skip is the
    # agenda's (`regex_parser.replaceStepZ3`); a `(*LIMIT_..=0)` makes every
    # call an error or a miss (`replace` returns the receiver); a limit
    # between is declined. RFC-0005 S8bt: the automaton is the engine
    # std/re's library runs `replace`'s unanchored calls on
    # (`pcre_engine.pcreSearchEngine`): under 8.37's JIT, its prefix scan,
    # SKIP landing and SKIP:NAME (a legacy-run pattern -- no verb, no
    # observable CRLF start skip, no UTF -- reads the same on both).
    # RFC-0005 S8bt: a limit between 0 and the default is read off the
    # automaton's `match()` calls (`limitNfa`; the calls' ovector has no
    # room for a group); an error ends `replace` as a miss does.
    let n = limitNfa(pr, pcreSearchEngine())
    if not n.ok:
      # RFC-0005 S8cf (item 4): the concrete automaton may still read the call.
      if concreteEntry(sp, pr, "", 0).ok:
        let litPast = literalCall(sp, pr, recv.str, repl.str, mkInt(0))
        if litPast.ok:
          return SymVal(kind: svString, str: mkString(litPast.s))
        return replaceAtPointsPlain(sp, pr, recv.str, repl.str)
      regexDecline(sp, n.why)
    case limitEffect(n)[0]
    of leUnknown: regexDecline(sp, limitDecline)
    of leZero: return recv
    of leNone, leCounted: discard
    # RFC-0005 S8cf (item 10): literal operands, at walk time.
    let litCall = literalCall(sp, pr, recv.str, repl.str, mkInt(0))
    if litCall.ok: return SymVal(kind: svString, str: mkString(litCall.s))
    let (isShape, sh) = regexReplaceShape(pr)
    let lenS = simplifyBounded(len(recv.str))
    let known = isNumeralAst(lenS.ctx, lenS.raw)
    var term: Z3String
    var viaStep = false   # RFC-0005 S8cf (item 8): read at points first
    if not isShape or pr.utf or crlfSkipObservable(n) or n.costs:
      if legacyRun(n):
        let t = runTable(n)
        if not t.ok:
          if concreteEntry(sp, pr, "", 0).ok:
            return replaceAtPoints(sp, pr, recv.str, repl.str, n)
          regexDecline(sp, t.why)
        term = replaceRunZ3(recv.str, repl.str, t, pr.nl, regexFreshName)
      else:
        let t = stepTable(n)
        if not t.ok:
          if concreteEntry(sp, pr, "", 0).ok:
            return replaceAtPoints(sp, pr, recv.str, repl.str, n)
          regexDecline(sp, t.why)
        term = replaceStepZ3(recv.str, repl.str, n, t, regexFreshName)
        viaStep = true
      # A receiver of known length: the term alone (Z3 unfolds it to the
      # end; RFC-0005 S8bt keeps these as S8bb / S8bj lowered them).
      if known:
        if viaStep:
          regexPointSite(sp, pr, recv.str, repl.str, mkInt(0), term, @[])
        regexLimitSite(sp, pr, recv.str, term,
                       mkStringVar(regexFreshName("__regexLimitValue")))
        return SymVal(kind: svString, str: term)
    else:
      if known:
        let ln = parseInt(getNumeralString(lenS))
        if ln <= regexReplaceMaxKnown:
          let unrolled = regexReplaceUnrolled(recv.str, repl.str, sh, ln)
          regexLimitSite(sp, pr, recv.str, unrolled,
                         mkStringVar(regexFreshName("__regexLimitValue")))
          return SymVal(kind: svString, str: unrolled)
      # RFC-0005 S8ay (item 5): length not a known numeral -- the exact
      # value by structural recursion over the receiver's suffixes
      # (`regexReplaceRec`), untainted. S8aw unrolled 16 positions and gave
      # a receiver longer than that a fresh string (`seZ3StringIncomplete`),
      # so every claim past 16 bytes was a replay-gated candidate and no
      # UNSAT there was possible. Measured on both pinned Z3 builds (the
      # S8ay "As landed" table); a query Z3 leaves undecided is
      # `beSolverUndef`, never a wrong verdict.
      term = regexReplaceRec(recv.str, repl.str, sh)
    # RFC-0005 S8bj (item 5): the value's length relation and image
    # (`regex_parser.replaceLemmas`), facts Z3's unfolding of the exact
    # term does not reach (S8bb's Q2, Q7, Q8 stayed `unknown`). RFC-0005
    # S8bt (item 7): for every pattern and `by` (`pcre_select.replaceFacts`),
    # the run table's and the step table's values included (S8bj stated
    # them for S8aw's shapes only).
    # The value is a fresh `r` whose definition sits in its own sink, so a
    # query can be tried without it (`regexRecDefConds`), with its facts
    # (`regexRecFactConds`, RFC-0005 S8bt: S8bj's were in
    # `stripDecompConds`).
    let r = mkStringVar(regexFreshName("__regexReplaceValue"))
    let rDef = r == term
    regexRecDefConds.add rDef
    var guarded = @[astId(rDef.ctx, rDef.raw)]
    for d in replaceLemmas(recv.str, repl.str, r, replaceFacts(n, pr.root),
                           regexFreshName):
      regexRecFactConds.add d
      guarded.add astId(d.ctx, d.raw)
    # RFC-0005 S8cf: a call that stops at a limit ends `replace` as a miss:
    # some prefix replaced, the rest kept.
    regexLimitSite(sp, pr, recv.str, r,
                   mkStringVar(regexFreshName("__regexLimitValue")),
                   guarded = guarded)
    if viaStep:
      regexPointSite(sp, pr, recv.str, repl.str, mkInt(0), r,
                     @[astId(rDef.ctx, rDef.raw)])
    SymVal(kind: svString, str: r)
  of iekStrConcat:
    # Phase 15 S8. `a & b` → Z3 `(seq.++ a b)` (`Z3_mk_seq_concat`), exposed by
    # nim-z3 as `concat` on `Z3String`. Both operands lower to svString (a string
    # literal operand lowers via the iekStrLit → mkString path). Byte-faithful
    # (ADR-0006): concat is byte-wise, so the result length is additive.
    # strArgs = [lhs, rhs].
    # RFC-0016 PRC-CTR (W-38): the left operand may be a char too
    # (`'c' & s`), the 1-byte string, as on the right.
    let l = lowerStrOperand(env, e.strArgs[0])
    let lStr = needleAsStr(l, "iekStrConcat")
    # RFC-0005 S8p: the right operand may be a char (`s.add('z')`), the
    # 1-byte string with that byte (`needleAsStr`, exact under ADR-0006).
    let r = lowerStrOperand(env, e.strArgs[1])
    # RFC-0005 S8ca: the result owns its memory (`strBuf`): `&` allocates,
    # and `add` (`s.add y`, `s &= y`) copies a literal's memory first, even
    # to append nothing (probed: `"ab".add ""` then a write through a
    # pointer is not seen by a copy taken before).
    # RFC-0016 INT-129. Two literals concatenate to one literal: `"a" & x`
    # over a `let x = "b"` was the term `(str.++ "a" "b")`, which every later
    # byte read, store and `setLen` of the result carried into the query for
    # Z3's sequence search to unfold (the K8c `orConcat` string shapes).
    let rStr = needleAsStr(r, "iekStrConcat")
    var cat = concat(lStr, rStr)
    if literalLen(lStr) >= 0 and literalLen(rStr) >= 0:
      let f = simplifyBounded(cat)
      if literalLen(f) >= 0: cat = f
    SymVal(kind: svString, str: cat, strBuf: sbOwned)
  of iekIntToStr:
    # RFC-0016 W-36n: a second operand is `$fgen`'s variable `decimalSep`
    # (its one-byte string, `$fsepc`)
    let point =
      if e.strArgs.len == 2:
        some(needleAsStr(lowerStrOperand(env, e.strArgs[1]), "$fgen point"))
      else: none(Z3String)
    lowerIntToStr(lowerStrOperand(env, e.strArgs[0]), e.strOp, point)
  of iekStrToInt:
    # Phase 15 S10a + S10b. `parseInt(s)` — both the DIGITS-PATH (S10a) and the
    # RAISES-PATH (S10b, now that E1–E6 shipped the exception walker).
    #
    # nim-z3 `toInt` (Z3 `Z3_mk_str_to_int`) returns the NON-NEGATIVE integer the
    # digits of `s` represent, or **−1** for a non-digit string (VERIFIED against
    # `_deps/z3/src/z3/strings.nim:126-128` — this CORRECTS the RFC/recon premise
    # that `str.to_int` is "unconstrained for non-digit"; it is the fixed value
    # −1). A Nim sign (`-` or, since RFC-0005 S8b, `+`) is non-digit, so the
    # sign is stripped first (`startsWith`, nim-z3's `Z3_mk_seq_prefix`):
    #   digitsVal = toInt(substr(s, signLen, len(s)-signLen))
    #   result    = ite(startsWith(s,"-"), -digitsVal, digitsVal)
    #
    # RAISES-PATH (S10b; RFC-0005 S7 completed it). `parseInt(s)` is an
    # EXPRESSION (→ int), but Nim's runtime RAISES `ValueError` when `s` is not
    # a valid integer. `lower` cannot itself route a raise (it has no
    # WalkCtx/Path), so the predicate is surfaced to the enclosing statement
    # walk via the `parseIntRaiseConds` sink; the statement arm drains it and
    # forks a RAISES sub-path (routed via E3's `routeRaise`) and a DIGITS
    # sub-path (constrained by the negation, continuing with this int value).
    # Before RFC-0005 S7 part of the predicate was a "digits gate" pushed into
    # a pool asserted into EVERY solver check (both false `sxUnsat`s). strArgs
    # = [s].
    #
    # RFC-0005 S8b: the model is now `parseutils.rawParseInt` + strutils'
    # `L == s.len` check, verbatim, for every string with no `_`:
    #   * ONE optional sign, `+` or `-` (a `+` was treated as a non-digit,
    #     so the digits continuation dropped every `"+5"` -- a false
    #     `sxUnsat` for a target reachable only through the sign);
    #   * then one or more digits and nothing else (no whitespace, no second
    #     sign: `str.to_int` of the unsigned remainder is -1 otherwise, and
    #     of "" too, so a lone sign raises);
    #   * the value must fit `int` (= `BiggestInt`, 64-bit) with Nim's
    #     asymmetric bound -- `-9223372036854775808` parses,
    #     `9223372036854775808` raises ("Parsed integer outside of valid
    #     range"; it was an unbounded Int that never raised).
    # A `_` is a digit separator after the first digit. Its VALUE needs
    # `str.replace_all`, which not every supported Z3 has (`replaceAll`'s
    # version gate), so a `_`-string is the `lax` half: it both raises and
    # continues, each on a `seParseIntLaxSyntax`-tainted path, and the
    # continuation's value is a FRESH Int (`dcFreshSymbol`: every value Nim
    # can produce is a model of it) -- a replay-gated candidate, never a
    # dropped input.
    let s = lowerStrOperand(env, e.strArgs[0])
    requireStr(s, "iekStrToInt")
    let sLen = len(s.str)
    let isNeg = startsWith(s.str, mkString("-"))
    let isPlus = startsWith(s.str, mkString("+"))
    let signLen = ite(isNeg or isPlus, mkInt(1), mkInt(0))
    let digitsVal = toInt(substr(s.str, signLen, sLen - signLen))
    # `mkInt` is `cint`-ranged; the 64-bit bounds need `mkBigInt`.
    let outOfRange = ite(isNeg, digitsVal > mkBigInt("9223372036854775808"),
                         digitsVal > mkBigInt($high(int64)))
    let parseIntRaiseCond = (digitsVal < mkInt(0)) or outOfRange
    let laxSyntax = contains(s.str, mkString("_"))
    let laxValue = mkIntVar(freshDegradeName("__parseIntLaxValue"))
    let resultInt = ite(laxSyntax, laxValue,
                        ite(isNeg, -digitsVal, digitsVal))
    # RFC-0005 S10 / S8b: split by where the model is Nim's (`ParseIntRaise`).
    let parseIntRaise = ParseIntRaise(exact: parseIntRaiseCond and not laxSyntax,
                                      lax: laxSyntax)
    syncParseIntRaiseCond(parseIntRaise)              # CR-9 Stage 6 Group-2
    SymVal(kind: svInt, zi: resultInt)
  of iekRadixFmt:
    # Phase 16 A8 / RFC-0016 HRV-73b. `toHex`/`toBin`/`toOct`. The strOp is
    # "<name>:<base>:<numDigits|*>:<s|u><width>" (`*`: the digit count is
    # `strArgs[1]`, a symbolic `len`). MS digit first.
    #
    # NATIVE (strutils, probed on c and cpp): the digit loop reads a 64-bit
    # `u`, the operand sign extended when it is signed and zero extended when
    # not. Digit k (0 the least significant) is `(u shr (bits*k)) and mask`
    # for `bits*k < 64` (`toOct`'s 22nd digit is bit 63 alone: its mask has
    # shifted out the rest). Past the 64 bits a `toBin`/`toOct` digit is '0'
    # (the mask is 0) and a `toHex` digit is '0', or 'F' for a negative
    # signed operand (`toHexImpl` refills `n` with ones once it reaches 0).
    #
    # ENCODING: per digit, the slice `lshr(u, bits*k) and mask` widened to
    # BV18 (Z3's char width), its codepoint `nibble + 48` (one `ite` for hex
    # letters), a unit string; the `full` (16/22/64) digits of `u` concat.
    # A literal `len` past `full` prefixes a constant pad (an `ite` on the
    # sign for a signed `toHex`). A symbolic `len` L is
    #   ite(L <= full, substr(digits, full - L, L), pad ++ digits)
    # with `pad = substr(run, 0, max(L - full, 0))`, `run` a constant string
    # of the pad byte (HRV-73c: a pure term, not a fresh string tied by path
    # facts, INT-144). L < 1 raised before this (the parser's `Positive`
    # check) and L above `maxRadixSymLen` declined there; a literal len
    # above `maxRadixLen` declined by name.
    if e.strOp == toHexBytesOp:
      # RFC-0016 HRV-73d. `toHex(s: string)`: byte `c` of `s` becomes
      # `HexChars[c shr 4] & HexChars[c and 15]` (strutils). The term is the
      # exact fold `seq.foldl(λ acc c. acc ++ hex(c shr 4) ++ hex(c and 15),
      # "", s)` over the 18-bit char code (ADR-0006: at most 0xFF, so the
      # high nibble is `c shr 4`); it is registered as `s`'s hex rendering
      # (`registerHexRender`), whose length, bytes and literal equality are
      # restated without the fold; its length `2 * len(s)` is asserted in a
      # query that reaches the fold (`hexLenRoots`).
      let recv = lowerStrOperand(env, e.strArgs[0])
      requireStr(recv, "toHex")
      let ctx = requireCurrentContext()
      inc strCharsCounter
      let accV = mkStringVar(ctx, "__tohex_acc" & $strCharsCounter)
      let cV = mkCharVar("__tohex_c" & $strCharsCounter)
      let code = cV.toBitVec
      proc digit(n: Z3BitVec[UnicodeCharWidth]): Z3String =
        mkSeqUnit(mkChar(ite(bvult(n, mkBitVec[UnicodeCharWidth](10)),
                             n + 48, n + 55)))
      let hiD = digit(lshr(code, mkBitVec[UnicodeCharWidth](4)))
      let loD = digit(code and mkBitVec[UnicodeCharWidth](15))
      let body = concat(concat(accV, hiD), loD)
      let lam = lambdaOver2(ctx, accV, cV, body)
      let empty = mkString(ctx, "")
      let hexed = wrap[Z3String](ctx, ctx.checkErr Z3_mk_seq_foldl(ctx.raw,
        lam.raw, empty.raw, recv.str.raw))
      registerHexRender(hexed, recv.str)
      return SymVal(kind: svString, str: hexed)
    let f = e.strOp.split(':')
    let base         = parseInt(f[1])
    let signed       = f.len > 3 and f[3][0] == 's'
    let width        = if f.len > 3: parseInt(f[3][1 .. ^1]) else: 0
    let bitsPerDigit = case base
                       of 16: 4
                       of 8: 3
                       else: 1
    let maskVal = (1 shl bitsPerDigit) - 1
    let full = (64 + bitsPerDigit - 1) div bitsPerDigit
    let operand = lowerStrOperand(env, e.strArgs[0])
    let lowWidth = case operand.kind
                   of svBV8: 8
                   of svBV16: 16
                   of svBV32: 32
                   of svBV64: 64
                   else: 0
    if lowWidth == 0 or lowWidth != width:
      raise (ref SymexUnsupportedStringOpError)(op: e.strOp,  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36)]
        msg: "iekRadixFmt: operand must lower to a BV of its own " & $width &
             "-bit width; got kind=" & plainEnglishSymValKind(operand.kind) &
             " (→ sxUnknown, Invariant 3)")
    let u: Z3BitVec[64] = case operand.kind
      of svBV8:
        if signed: signExtend(operand.bv8, 56) else: zeroExtend(operand.bv8, 56)
      of svBV16:
        if signed: signExtend(operand.bv16, 48) else: zeroExtend(operand.bv16, 48)
      of svBV32:
        if signed: signExtend(operand.bv32, 32) else: zeroExtend(operand.bv32, 32)
      else: operand.bv64
    let negHex = base == 16 and signed
    let neg = extract(u, 63, 63) == mkBitVec[1](1)
    proc digitsOf(nd: int): Z3String =
      ## the low `nd` (1 .. full) digits of `u`, most significant first
      var acc: Z3String
      for i in 0 ..< nd:
        let shift = (nd - 1 - i) * bitsPerDigit
        let n = lshr(u, mkBitVec[64](shift)) and mkBitVec[64](maskVal)
        let nibble18 = extract(n, 17, 0)
        let ascii18 =
          if base in [2, 8]: nibble18 + 48
          else:
            ite(bvult(nibble18, mkBitVec[18](10)), nibble18 + 48, nibble18 + 55)
        let charStr = mkSeqUnit(mkChar(ascii18))
        acc = if i == 0: charStr else: concat(acc, charStr)
      acc
    proc padOf(k: int): Z3String =
      if negHex: ite(neg, mkString(repeat('F', k)), mkString(repeat('0', k)))
      else: mkString(repeat('0', k))
    const padRun = int(maxRadixLen) - 16
    let numDigits = if f[2] == "*": -1 else: parseInt(f[2])
    if numDigits >= 1 and numDigits <= full:
      SymVal(kind: svString, str: digitsOf(numDigits))
    elif numDigits > full and numDigits - full <= padRun:
      SymVal(kind: svString, str: concat(padOf(numDigits - full), digitsOf(full)))
    elif numDigits >= 1:
      raise (ref SymexUnsupportedStringOpError)(op: e.strOp,  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36)]
        msg: "iekRadixFmt: a len above " & $maxRadixLen &
             " is not modelled (→ sxUnknown, Invariant 3)")
    else:
      # The pad is a pure term: `substr` of a constant run of the pad byte,
      # `max(L - full, 0)` long.
      let lenL = toZ3Int(lowerStrOperand(env, e.strArgs[1]))
      let core = digitsOf(full)
      let padLen = ite(lenL > mkInt(full), lenL - mkInt(full), mkInt(0))
      # The run is `maxRadixSymLen - 16` bytes (the parser declined L above
      # `maxRadixSymLen`): measured, a 4096-byte run made a refuting twin run
      # past 900 s and a fresh pad tied by facts was no faster (HRV-73c).
      const symRun = int(maxRadixSymLen) - 16
      let zeroPad = substr(mkString(repeat('0', symRun)), mkInt(0), padLen)
      let pad =
        if negHex:
          ite(neg, substr(mkString(repeat('F', symRun)), mkInt(0), padLen),
              zeroPad)
        else: zeroPad
      SymVal(kind: svString,
             str: ite(lenL <= mkInt(full),
                      substr(core, mkInt(full) - lenL, lenL),
                      concat(pad, core)))
  of iekStrToLower, iekStrToUpper:
    # Phase 16 A9. `toLowerAscii(s)` / `toUpperAscii(s)` via a direct-body
    # seqMap over the Z3Seq[Z3Char] (ADR-0015). Each char element x is bridged
    # to a BV18, transformed by a 2-way ITE (the exact ASCII fold rule), then
    # wrapped back as a Z3Char. The lambda body is quantifier-free: no ∀, no
    # uninterpreted function, no hang (proven by the A9 feasibility probe).
    #
    # toLower: ite( 65 ≤ x ≤ 90,  x+32, x )  ('A'..'Z' → 'a'..'z')
    # toUpper: ite( 97 ≤ x ≤ 122, x-32, x )  ('a'..'z' → 'A'..'Z')
    #
    # Bytes ≥ 0x80 and non-letter bytes pass through unchanged (ITE else branch).
    # Non-svString operand → classified seUnsupportedStringOp (Invariant 3).
    let recv = lowerStrOperand(env, e.strArgs[0])
    if recv.kind != svString:
      raise (ref SymexUnsupportedStringOpError)(op: e.strOp,  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36)]
        msg: e.strOp & ": operand must lower to svString; " &
             "got kind=" & plainEnglishSymValKind(recv.kind) & " (→ sxUnknown, Invariant 3)")
    # Build bound variable x: Z3Char (fresh zero-arity constant for seqMapBody).
    let x = mkCharVar("casefold_x")
    let xBv = x.toBitVec          # Z3BitVec[18] (UnicodeCharWidth = 18)
    let body =
      if e.kind == iekStrToLower:
        # ASCII 65..90 → 'A'..'Z'; add 32 to fold to lowercase 'a'..'z'.
        let inRange = bvuge(xBv, 65) and bvule(xBv, 90)
        mkChar(ite(inRange, xBv + 32, xBv))
      else:
        # ASCII 97..122 → 'a'..'z'; subtract 32 to fold to uppercase 'A'..'Z'.
        let inRange = bvuge(xBv, 97) and bvule(xBv, 122)
        mkChar(ite(inRange, xBv - 32, xBv))
    SymVal(kind: svString, str: seqMapBody(x, body, recv.str))
  of iekRuneToStr:
    # Phase 16 A7-S2. `$r` where r: Rune → UTF-8 byte string via runeToUtf8Sym.
    # The operand is normally svInt (Z3Int, an int32 value: INT-72).
    # However, when `r` appears in an expression containing a `bAnd`/`bOr` node
    # (e.g. `$r == "A" and r.ord > 0x42`), the abstraction layer's
    # collectBanFromExpr fires on the boolean `and` (bAnd ∈ BitTwiddlingOps) and
    # marks `r` as BV-only. In that case the operand lowers to svBV32/svBV64.
    # toZ3Int handles both svInt (identity) and svBV (bv2int by its sign).
    # runeToUtf8Sym only uses Z3Int arithmetic (div/mod), so the conversion is
    # semantics-preserving: the Rune's `signed` flag makes `bv2int` signed,
    # so a negative Rune stays negative (and encodes as "").
    let operand = lowerStrOperand(env, e.strArgs[0])
    SymVal(kind: svString, str: runeToUtf8Sym(toZ3Int(operand)))
  of iekStrStrip:
    # Round-4 Slice B (ADR-0026): `strip(s, leading, trailing, chars)` as
    # quantifier-free DECOMPOSITION constraints over fresh strings — see
    # `stripDecompConds`' doc (runtime.nim) for the full soundness/
    # completeness/uniqueness argument. `e.strOp` = "<flags>:<chars>" with
    # flags ⊆ {L, T} ("-" when both false) and `chars` the literal
    # stripped-char set, both extracted at parse time.
    let recv = lowerStrOperand(env, e.strArgs[0])
    requireStr(recv, "iekStrStrip")
    let colonIx = e.strOp.find(':')
    doAssert colonIx >= 0, "iekStrStrip: malformed spec (parser bug)"
    let flags = e.strOp[0 ..< colonIx]
    let chars = e.strOp[colonIx + 1 .. ^1]
    let leading = 'L' in flags
    let trailing = 'T' in flags
    if (not leading and not trailing) or chars.len == 0:
      recv                       # strip(false, false, …) / empty set = identity
    else:
      inc stripSynthCounter
      let tag = "__strip" & $stripSynthCounter
      # Fresh byte-faithful strings (allocateSym's itString arm adds the
      # ADR-0006 ≤0xFF char-range membership into `alloc`).
      var alloc: seq[Z3Bool]
      let coreSV = allocateSym(tString(), tag & "_core", alloc, false, @[])
      let preSV  = allocateSym(tString(), tag & "_pre",  alloc, false, @[])
      let sufSV  = allocateSym(tString(), tag & "_suf",  alloc, false, @[])
      let (core, pre, suf) = (coreSV.str, preSV.str, sufSV.str)
      # (union chars)* — a finite union of single-char literal regexes.
      var charRes: seq[Z3Regex[Z3String]]
      for c in chars:
        charRes.add mkRegex(mkString($c))
      let charsStar = star(if charRes.len == 1: charRes[0]
                           else: union(charRes))
      var conds = alloc
      conds.add recv.str == concat(pre, concat(core, suf))
      if leading: conds.add matches(pre, charsStar)
      else:       conds.add pre == mkString("")
      if trailing: conds.add matches(suf, charsStar)
      else:        conds.add suf == mkString("")
      # Maximality: core is empty, or its stripped-side boundary chars are
      # NOT in the stripped set (finite conjunction over the literal set).
      var boundaryOk = mkBool(true)
      for c in chars:
        if leading:
          boundaryOk = boundaryOk and (not startsWith(core, mkString($c)))
        if trailing:
          boundaryOk = boundaryOk and (not endsWith(core, mkString($c)))
      conds.add (core == mkString("")) or boundaryOk
      for c in conds:
        stripDecompConds.add c
      coreSV
  of iekStrOwned:
    # RFC-0016 INT-112. Whether the string owns its memory, as the walk holds
    # it (`ownBit`): a literal's bytes are shared and read-only, and a write
    # through a `var char` into them (`inc(s[i])`) makes no copy first.
    let recv = lowerStrOperand(env, e.strArgs[0])
    requireStr(recv, "iekStrOwned")
    if e.strOp == "literal":
      # RFC-0016 INT-116. Known to be on a literal's read-only bytes (a
      # string of unknown provenance is not; one with an ownership term is a
      # literal's where that term is false).
      SymVal(kind: svBool, bo:
        (if recv.strBuf == sbLiteral: mkBool(true)
         elif recv.strBuf == sbUnknown and recv.strOwnT.isSome:
           not recv.strOwnT.get
         else: mkBool(false)))
    else:
      SymVal(kind: svBool, bo: ownBit(recv))
  of iekStrInOptionRegion:
    # Round-6 N21 fix (walker v95 — CRITICAL soundness correction of the B6
    # region grammar). Boolean predicate `s[start .. bound-1] ∈ REGION`
    # where REGION is the pair-loop's ACTUAL clean-termination language, not
    # bare segment-star membership:
    #   PAIR   = (nonzero)+ "\0" (nonzero)* "\0"
    #   REGION = PAIR* ( "\0" anybyte* )?
    # i.e. zero or more complete (non-empty-key, possibly-empty-value) pairs,
    # OPTIONALLY followed by a lone empty-key terminator NUL with everything
    # after it unconstrained (the loop never reads past a `break`). The OLD
    # grammar here (pre-v95) was `((nonzero)* "\0")*` — plain NUL-delimited
    # segment-star with NO parity tie to how the real loop consumes the
    # region two segments (key, value) at a time. That let an ODD number of
    # segments with a non-empty final segment (e.g. `"aa\x00bb\x00cc\x00"`)
    # wrongly certify as a member: the real SUT reads key "cc" at the top of
    # an incomplete third pair, landing the offset exactly at `bound`, and
    # the VALUE read that follows immediately raises `ScanError`
    # ("unterminated") — a real, container-confirmed defect the old grammar
    # asserted was impossible (N21, `tests/tsymex_r6_n21_pairloop_member.nim`).
    #
    # Both of the real loop's clean-exit shapes are represented, neither
    # privileged: (a) the counter lands EXACTLY on `bound` after a whole
    # number of complete pairs — the `while i < bound` guard itself goes
    # false, no `break`/terminator needed (`PAIR*` alone, the OPTIONAL
    # suffix matching zero-width); (b) an empty-key segment triggers `break`
    # before `bound` is necessarily reached — `PAIR*` followed by the
    # optional lone terminator NUL, with the unconsumed remainder (never
    # read by the real loop) matched by an unconstrained `anybyte*` tail.
    # STAR (not PLUS) for a PAIR's own inner value segment, same round-2
    # depth reasoning the old grammar already established: `readCString`
    # returns "" freely, so a pair's VALUE may be empty — only the KEY half
    # of a pair must be non-empty (an empty key is precisely what routes to
    # the terminator alternative instead of forming another pair).
    #
    # Built from the SAME nim-z3 regex primitives the old grammar used
    # (`range`/`star`/`concat`/`matches`, `z3/regex` — the machinery
    # `iekStrStrip` already uses for `(union chars)*`), plus `plus` (the
    # key's non-emptiness) and `option` (the trailing terminator+tail is
    # OPTIONAL). `strArgs = [recv, start, bound]`; `strOp` unused. Only
    # emitted by `tryRecognizePairLoopIdiom`'s closed-form replacement —
    # never from ordinary Nim source — so `start`/`bound` are always the
    # SAME `boundIsScannedLen`-checked pair B0/B3/B4 already require (a
    # syntactic `<s>`'s own `.len` and the loop's own index symbol),
    # reusing `iekStrSubstr`'s CR-17 Int-sortedness discipline: a
    # BV-represented operand declines classified rather than bv2int-
    # bridging into a Sequence-theory query (the CR-17 hang class).
    let recv = lowerStrOperand(env, e.strArgs[0])
    requireStr(recv, "iekStrInOptionRegion")
    let intProto = some(SymVal(kind: svInt, zi: mkInt(0)))
    let startSV = lowerStrOperand(env, e.strArgs[1], intProto)
    let boundSV = lowerStrOperand(env, e.strArgs[2], intProto)
    if startSV.kind != svInt or boundSV.kind != svInt:
      raise (ref SymexUnsupportedStringOpError)(op: "iekStrInOptionRegion",  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36)]
        msg: "iekStrInOptionRegion: start/bound lowered as " &
             plainEnglishSymValKind(startSV.kind) & "/" & plainEnglishSymValKind(boundSV.kind) & " — a bitvector-" &
             "represented operand would bv2int-bridge into Sequence " &
             "theory, a Z3 non-termination shape (CR-17 class) " &
             "(→ sxUnknown, Invariant 3)")
    let tail = substr(recv.str, startSV.zi, boundSV.zi - startSV.zi)
    let nonzero = range(mkString("\x01"), mkString("\xff"))
    let anybyte = range(mkString("\x00"), mkString("\xff"))
    let terminator = mkRegex(mkString("\x00"))
    let pair = concat(plus(nonzero), terminator, star(nonzero), terminator)
    let region = concat(star(pair), option(concat(terminator, star(anybyte))))
    # RFC-0005 S8aa: membership needs `start >= 0`. Z3's `str.substr` at a
    # negative offset is "", which `region` accepts (zero pairs), so a
    # negative start certified the loop defect-free -- while the real first
    # iteration reads `s[start]` and raises `IndexDefect` whenever
    # `start < s.len`. The member branch swallowed that raise, and the
    # fallback k-unroll never saw a negative start: `tIndexError` was
    # `sxUnknown` when the unroll budget ran out on the other fallback
    # paths, and a false `sxUnsat` when it did not (a bounded `s.len`). A
    # negative start now takes the fallback, whose first scan raises.
    SymVal(kind: svBool,
           bo: (startSV.zi >= mkInt(0)) and matches(tail, region))
  of iekStrSetAt:
    # RFC-0005 S8ca. `s[i] = c`: `s[0, i) & c & s[i + 1, len)`. The parser
    # reads `s[i]` first where it can (its IndexDefect fork, before the value
    # is evaluated, as Nim checks), and the write forks it too. Nim makes
    # the write in the string's own memory (a literal's is copied first,
    # `prepareMutation`): the result owns it.
    let recv = lowerStrOperand(env, e.strArgs[0])
    requireStr(recv, "iekStrSetAt")
    let i = toZ3Int(lowerStrOperand(env, e.strArgs[1]))
    let cv = lowerStrOperand(env, e.strArgs[2])
    let s = recv.str
    # The write's own IndexDefect (`iekStrAt`'s sink): a field's `o.s[i] = c`
    # has no read before it (`dottedFieldMutate`); after one, it is false.
    let oob = not (i >= mkInt(0) and i < len(s))
    lowerHooks.depositStrIndexOob(oob)
    return strSetAtValue(s, i, cv)
  of iekStrChars:
    # RFC-0005 S8ca. The `openArray[char]` view of a string: `s.len` chars,
    # element `i` the byte `s[i]` (as `iekStrAt` reads it), a lambda over
    # the string's term (`iekSeqSlice`'s shape).
    let recv = lowerStrOperand(env, e.strArgs[0])
    requireStr(recv, "iekStrChars")
    let ctx = requireCurrentContext()
    inc strCharsCounter
    let iVar = mkIntVar("__strchars_i" & $strCharsCounter)
    let b8 = intToBv[8](toCode(at(recv.str, iVar)), Z3BitVec[8])
    mkSeqSV(len(recv.str), @[lambdaOver(ctx, iVar,
                                        wrap[Z3AnyAst](ctx, b8.raw))],
            tInt(8, signed = false))
  of iekStrFromChars:
    # RFC-0005 S8ca. The string `s` after its `var openArray[char]` view `a`
    # (of the same length: a view is never resized) was written: byte `i`
    # is `a[i]`, `seq.mapi` over `s` (quantifier-free, as `iekStrToLower`'s
    # `seq.map`). Nim made the string's memory its own before the view
    # was taken (`prepareMutation`).
    let recv = lowerStrOperand(env, e.strArgs[0])
    requireStr(recv, "iekStrFromChars")
    let a = lowerStrOperand(env, e.strArgs[1])
    if a.kind != svSeq or a.isUnsupportedFieldPlaceholder: # [placeholder-audited]
      raise (ref SymexUnsupportedStringOpError)(op: "iekStrFromChars",  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36)]
        msg: "iekStrFromChars: the view lowered to " &
             plainEnglishSymValKind(a.kind) &
             " -- expected a backed seq of chars (-> sxUnknown, Invariant 3)")
    let ctx = requireCurrentContext()
    inc strCharsCounter
    let iVar = mkIntVar("__strchars_i" & $strCharsCounter)
    let xVar = mkCharVar("__strchars_x" & $strCharsCounter)
    let el = seqElemAt(a, iVar)
    if el.kind != svBV8:
      raise (ref SymexUnsupportedStringOpError)(op: "iekStrFromChars",  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36)]
        msg: "iekStrFromChars: an element lowered to " &
             plainEnglishSymValKind(el.kind) & " -- expected a char " &
             "(-> sxUnknown, Invariant 3)")
    # Every intermediate is wrapped (inc_ref'd) as it is made: an rc-0 node
    # may be freed by the next API call (`iekSeqSlice`'s ownership note).
    let wide = wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_zero_ext(ctx.raw,
      uint32(UnicodeCharWidth - 8), el.bv8.raw))
    let ch = wrap[Z3AnyAst](ctx,
      ctx.checkErr Z3_mk_char_from_bv(ctx.raw, wide.raw))
    let lam = lambdaOver2(ctx, iVar, xVar, ch)
    let zero = mkInt(0)
    SymVal(kind: svString, strBuf: sbOwned,
           str: wrap[Z3String](ctx, ctx.checkErr Z3_mk_seq_mapi(ctx.raw,
                                       lam.raw, zero.raw, recv.str.raw)))
  of StrOpKinds - {iekStrLen, iekStrAt, iekStrSubstr,
                   iekStrContains, iekStrStartsWith, iekStrEndsWith,
                   iekStrFind, iekStrRfind, iekStrCount, iekStrReplaceAll,
                   iekStrSplit, iekStrJoin,
                   iekStrMatch, iekStrFindRe, iekStrReplaceRe, iekStrCaptureRe,
                   iekStrConcat,
                   iekIntToStr, iekStrToInt, iekRadixFmt,
                   iekStrToLower, iekStrToUpper, iekRuneToStr, iekStrStrip,
                   iekStrInOptionRegion,
                   iekStrSetAt, iekStrChars, iekStrFromChars, iekStrOwned}:
    # Phase 15: string ops not modeled in this cycle. Raise a classified
    # SymexUnsupportedStringOpError; the runSymex boundary maps it to sxUnknown +
    # seUnsupportedStringOp (ADR-0006, Invariant 3 — never a crash/silent UNSAT).
    # S6–S11 replace these with the real Z3 String/Seq/Regex lowering.
    if e.kind == iekStrUnsupported and e.strOp.startsWith("regex:"):
      return lowerRegexDecline(env, e)   # RFC-0005 S8ay
    let opName = if e.strOp.len > 0: e.strOp else: $e.kind
    raise (ref SymexUnsupportedStringOpError)(op: opName,  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36)]
      msg: "string op `" & opName & "` is not modeled until its Cluster-S cycle" &
           # RFC-0016 K4c (STY-06): `unicode.toLower` is a `never` facet.
           (if opName == "toLower": " -- " & facetNote("unicode.toLower/fullCaseFold")
            elif opName == "parseFloat":
              " -- " & facetNote("strutils.parseFloat/decimalConversion")
            else: ""))
  else:
    # N46 (round-6 re-review, ADR-0023/SND-3 class widening): was a bare
    # `raise newException(ValueError, ...)` -- category (c) TODAY (`lower`'s
    # own dispatch only calls `lowerStrArm` for `e.kind` values already
    # inside `{iekStrLit} + StrOpKinds`, a caller-contract invariant this
    # arm cannot violate given that contract), but fragile: unlike its two
    # siblings in this same proc (immediately above), a bare `ValueError`
    # is NOT one of the six carrier types `degradeStrArm`'s catch chain
    # (runtime.nim) actually catches -- if `StrOpKinds`/`lower()`'s
    # dispatch set ever drift out of sync, this site would silently regain
    # live-hazard status with no test signal from the chokepoint mechanism.
    # Hardened for defense-in-depth: route through the SAME classified
    # carrier + chokepoint its siblings use, rather than a bare exception
    # type the chokepoint does not recognize.
    raise (ref SymexUnsupportedStringOpError)(op: $e.kind,  # [raise-audited: converted-at-chokepoint -- caught by degradeStrArm at lower()'s lowerStrArm(env, e) call site (runtime.nim, N36); hardened N46 from a bare ValueError the chokepoint's catch list did not cover]
      msg: "lowerStrArm: unexpected e.kind=" & $e.kind &
           " (not iekStrLit or StrOpKinds)")

proc resetStringLowering*() =
  ## The per-run reset of this module's threadvars. `regexReachCache` is a
  ## pure function of the pattern text (a `LimitReach` holds no Z3 term), so
  ## it is process-stable and stays.
  strCharsCounter = 0                    ## RFC-0005 S8ca: bound-var names

# RFC-0016 S8ck-r (INF-04): this module's per-thread state goes back to
# default on `releaseSymexThreadState` (src/nelli/thread_state.nim), so
# a thread that exits leaks none of it. A threadvar added to this module
# is named here, or tsymex_0016_s8ckr_threadstate_audit fails.
import ../thread_state

proc releaseThreadState() {.nimcall, gcsafe, raises: [].} =
  releaseToDefault(strCharsCounter, regexReachCache)

registerThreadStateRelease(releaseThreadState)
