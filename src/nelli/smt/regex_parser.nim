## Phase 15 S6a; RFC-0005 S8ay. Nim `std/re` patterns as Z3 regexes, and the
## Z3 meaning of each `std/re` entry point.
##
## RFC-0005 S8ay replaced S6a's own reader (which read `.` as any byte,
## `\D \W \S \n \t` as literal letters, `^ $` as literal bytes, accepted
## `a**`, and had no `rex`) with `pcre_syntax.nim`, a byte-level reader of
## PCRE 8.45 as Nim compiles it, and gave every entry point its own formula
## (`lowerRegexEntry`). Before S8ay every entry point was the full-string
## membership `s in R` with `start` dropped: `contains` (an occurrence
## anywhere) and `match` (a match of a PREFIX of `s[start..]`) were both
## wrong.
##
## ## Byte-faithful model (ADR-0006)
##
## Strings are byte strings (every char <= 0xFF); a byte set is a union of
## `re.range` over single-byte literals, never `re.allchar` (which would
## admit codepoints > 0xFF). The only exceptions are `findMarker` (code 256)
## and `findMarker2` (code 257, RFC-0005 S8bb), which never occur in a
## subject: they mark positions inside a derived term (the leftmost-match
## and selection encodings, a capture's span).
##
## ## The entry points (Nim 2.2 `std/re`, all probed concretely)
##
## `bad` is `start < 0 or start > s.len` (PCRE_ERROR_BADOFFSET, -24); `U`
## is `s[start..]`; a `^`/`\A` alternative matches only at subject
## position 0.
##   * `match(s, R, start)`    -- `matchLen(...) != -1`: `bad`, or a prefix
##                                of `U` is in R (Tail included).
##   * `contains(s, R, start)` -- `find(...) >= 0`: not `bad`, and R occurs
##                                in `U`.
##   * `startsWith(s, R)`      -- `matchLen(s, R) >= 0`: `match` at 0.
##   * `find(s, R, start)`     -- -24 if `bad`, -1 if no occurrence, else
##                                the LEFTMOST occurrence start (a fresh Int
##                                fixed by definitional constraints).
##   * `matchLen(s, R, start)` -- -24 / -1 / the length of PCRE's chosen
##                                match at `start`;
##   * `endsWith(s, R)`        -- some `i < s.len` has
##                                `matchLen(s, R, i) == s.len - i`;
##   * `findBounds(s, R, start)` -- (`find`, its match's last index), or
##                                (-1, 0) / (-24, 0).
## `matchLen`, `endsWith` and `findBounds`'s `last` depend on WHICH match
## PCRE picks. A "longest-selection" pattern fixes it by its shape
## (`selectionForm`): a fixed-length body, or a fixed-length prefix then one
## greedy run of a single byte set (PCRE's backtracking then returns the
## longest match whose Tail holds). RFC-0005 S8bb: every other pattern
## (`a|ab`, `a*b`, `(ab)+`, an anchor anywhere) goes through PCRE's
## priority order itself, as the regular languages of `pcre_select.nim`;
## S8ay declined them (a fresh value). `match` and `startsWith` with an
## anchor away from a top-level edge use the same automaton.

import ./z3check   # RFC-0016 WIN-F1b: simplifyBounded
import std/[strutils, tables]
import z3
import ./pcre_syntax
import ./pcre_select
import ./pcre_engine
export pcre_syntax

type
  RegexParseResult* = object
    isOk*: bool
    regex*: Z3Regex[Z3String]
    error*: string

proc ok(r: Z3Regex[Z3String]): RegexParseResult =
  RegexParseResult(isOk: true, regex: r)

proc err(msg: string): RegexParseResult =
  RegexParseResult(isOk: false, error: msg)

# ---- byte sets and trees -----------------------------------------------------

proc epsRe(): Z3Regex[Z3String] = mkRegex(mkString(""))

proc findMarker*(): Z3String =
  ## RFC-0005 S8ay. The one-character string of code 256: outside every
  ## subject's byte alphabet, so it marks a position unambiguously.
  simplifyBounded(fromCode(mkInt(256)))

proc findMarker2*(): Z3String =
  ## RFC-0005 S8bb. The one-character string of code 257: a second marker
  ## (a capture's end, `pcre_select.captureLang`).
  simplifyBounded(fromCode(mkInt(257)))

proc byteSetRe*(cs: set[char]): Z3Regex[Z3String] =
  ## `cs` as a union of byte ranges; the empty set is the empty language.
  var parts: seq[Z3Regex[Z3String]]
  var b = 0
  while b <= 255:
    if char(b) notin cs:
      inc b
      continue
    var e = b
    while e + 1 <= 255 and char(e + 1) in cs: inc e
    parts.add(if b == e: mkRegex(mkString($char(b)))
              else: range(mkString($char(b)), mkString($char(e))))
    b = e + 1
  if parts.len == 0: mkRegexEmpty[Z3String]()
  elif parts.len == 1: parts[0]
  else: union(parts)

proc atomRe(cs: set[char]; marked: bool): Z3Regex[Z3String] =
  ## A byte of `cs`; under `marked`, followed by any number of markers (the
  ## "insert one marker after a non-empty prefix" closure of `reFind`).
  if marked: concat(byteSetRe(cs), star(mkRegex(findMarker())))
  else: byteSetRe(cs)

proc cpsRe(cps: CpSet; marked: bool): Z3Regex[Z3String] =
  ## RFC-0005 S8bt. One character of `cps` as UTF-8 bytes (`utf8Leads`'
  ## trie with shared tails), each byte an `atomRe`.
  var memo = initTable[(int, Utf8Tail), Z3Regex[Z3String]]()
  proc alts(xs: seq[Z3Regex[Z3String]]): Z3Regex[Z3String] =
    if xs.len == 0: mkRegexEmpty[Z3String]()
    elif xs.len == 1: xs[0]
    else: union(xs)
  proc node(rem: int; rs: Utf8Tail): Z3Regex[Z3String] =
    let key = (rem, rs)
    if key in memo: return memo[key]
    var xs: seq[Z3Regex[Z3String]]
    for (bs, sub) in utf8Conts(rem, rs):
      xs.add(if rem == 1: atomRe(bs, marked)
             else: concat(atomRe(bs, marked), node(rem - 1, sub)))
    result = alts(xs)
    memo[key] = result
  let (single, leads) = utf8Leads(cps)
  var xs: seq[Z3Regex[Z3String]]
  if single.card > 0: xs.add atomRe(single, marked)
  for (ls, rem, rs) in leads:
    xs.add concat(atomRe(ls, marked), node(rem, rs))
  alts(xs)

proc rxToZ3*(x: Rx; marked = false): Z3Regex[Z3String] =
  ## The language of an anchor-free tree. RFC-0005 S8bt: a UTF character
  ## (`rxChars`) is its UTF-8 encodings.
  case x.kind
  of rxSet: atomRe(x.bytes, marked)
  of rxChars: cpsRe(x.cps, marked)
  of rxCat:
    if x.kids.len == 0: return epsRe()
    var parts: seq[Z3Regex[Z3String]]
    for k in x.kids: parts.add rxToZ3(k, marked)
    if parts.len == 1: parts[0] else: concat(parts)
  of rxAlt:
    var parts: seq[Z3Regex[Z3String]]
    for k in x.kids: parts.add rxToZ3(k, marked)
    if parts.len == 1: parts[0] else: union(parts)
  of rxRep:
    let sub = rxToZ3(x.sub, marked)
    if x.hi == 0: epsRe()
    elif x.hi < 0:
      if x.lo == 0: star(sub)
      elif x.lo == 1: plus(sub)
      else: concat(power(sub, x.lo), star(sub))
    elif x.lo == x.hi: power(sub, x.lo)
    else: loop(sub, x.lo, x.hi)
  of rxBol, rxEol, rxEolAbs, rxAccept, rxVerb:
    # RFC-0005 S8bj: a verb routes the pattern to the priority automaton
    # (`splitEdges`' `hasAnchor`).
    raiseAssert "rxToZ3: anchors, (*ACCEPT) and verbs are split off first"

proc tailRe(eol: RxKind; marked = false): Z3Regex[Z3String] =
  ## What may follow the match up to the subject's end: anything (no
  ## anchor), nothing or a final `\n` (`$`, `\Z`), nothing (`\z`).
  case eol
  of rxEol: union(epsRe(), atomRe({'\n'}, marked))
  of rxEolAbs: epsRe()
  else: star(atomRe(pcreAnyByte, marked))

proc parseNimRegexToZ3Regex*(pattern: string;
                             extended = false): RegexParseResult =
  ## The full-string language of `re(pattern)` (`rex` when `extended`):
  ## S6a's API, kept for its unit tests. A pattern with an anchor, an
  ## unmodelled construct, a PCRE rejection or an undecided construct is
  ## `isOk == false`, its `error` naming why.
  let pr = parsePcre(pattern, extended)
  case pr.status
  of psOk:
    if pr.utf:
      # RFC-0005 S8bt: an invalid UTF-8 subject is an error, not a miss.
      return err("UTF mode (seUnsupportedRegex: no full-string language)")
    if hasCrlfDot(pr.root):
      return err("a `(*CRLF)` dot, which depends on the byte after it " &
                 "(seUnsupportedRegex: no full-string language)")
    let (fine, edges, why) = splitEdges(pr.root)
    # A top-level alternation splits into several edges; the full-string
    # language is still the plain union when no edge carries an anchor.
    if not fine:
      return err(why & " (seUnsupportedRegex: no full-string language)")
    for e in edges:
      if e.bol or e.eol != rxCat:
        return err("an anchor (seUnsupportedRegex: no full-string language)")
    ok(rxToZ3(pr.root))
  of psUnmodelled, psUnknown:
    err(pr.reason & " (seUnsupportedRegex)")
  of psRejected:
    err("PCRE rejects the pattern, `re` raises RegexError: " &
        pr.errMsg.splitLines()[0] & " (seUnsupportedRegex)")

# ---- selection forms ---------------------------------------------------------

type
  SelKind* = enum skNone, skFixed, skRun
  SelForm* = object
    ## RFC-0005 S8ay. A pattern whose PCRE-chosen match at a position is
    ## the LONGEST one whose Tail holds.
    kind*: SelKind
    bol*: bool
    eol*: RxKind
    m*: int                  ## fixed prefix length (skFixed: the length)
    prefix*: Rx              ## fixed-length part
    runSet*: set[char]       ## skRun: the repeated byte set
    runLo*, runHi*: int      ## skRun: its bounds (-1: unbounded)
    body*: Rx                ## the whole body, for language checks
    why*: string             ## skNone: the reason

proc selectionForm*(edges: seq[Edge]): SelForm =
  ## RFC-0005 S8ay. See `SelForm`.
  if edges.len > 1:
    # Several top-level alternatives: only all fixed-length, of one length
    # and anchor-free, fixes the chosen length.
    var kids: seq[Rx]
    var m = -1
    for e in edges:
      let (lo, hi) = lenRange(e.body)
      if e.bol or e.eol != rxCat or lo != hi or (m >= 0 and lo != m):
        return SelForm(kind: skNone, why: "top-level alternatives of " &
          "different lengths or with anchors (PCRE takes the first " &
          "alternative that matches, not the longest)")
      m = lo
      kids.add e.body
    let body = Rx(kind: rxAlt, kids: kids)
    return SelForm(kind: skFixed, eol: rxCat, m: m, prefix: body, body: body)
  let e = edges[0]
  let (lo, hi) = lenRange(e.body)
  if lo == hi:
    return SelForm(kind: skFixed, bol: e.bol, eol: e.eol, m: lo,
                   prefix: e.body, body: e.body)
  let items = flattenCat(e.body)
  let last = items[^1]
  let pre = Rx(kind: rxCat, kids: items[0 .. ^2])
  let (plo, phi) = lenRange(pre)
  let (isSet, cs) = (if last.kind == rxRep: asSet(last.sub)
                     else: (false, {}))
  if plo != phi or not isSet:
    return SelForm(kind: skNone, why: "a variable-length part other than " &
      "one byte-set repetition at the end (PCRE's match choice follows " &
      "its backtracking order, not the longest match)")
  if last.lazy:
    if e.eol != rxCat:
      return SelForm(kind: skNone, why: "a lazy repetition before an " &
                                        "end anchor")
    # A lazy run at the end stops at its minimum.
    let fixedBody = Rx(kind: rxCat, kids: items[0 .. ^2] & @[Rx(kind: rxRep,
      sub: Rx(kind: rxSet, bytes: cs), lo: last.lo, hi: last.lo)])
    return SelForm(kind: skFixed, bol: e.bol, eol: e.eol, m: plo + last.lo,
                   prefix: fixedBody, body: fixedBody)
  SelForm(kind: skRun, bol: e.bol, eol: e.eol, m: plo, prefix: pre,
          runSet: cs, runLo: last.lo, runHi: last.hi, body: e.body)

# ---- entry-point lowering ----------------------------------------------------

type
  RxOutcome* = enum
    roValue       ## `b` / `i` / `s` hold the result; `defs` must be asserted
    roRejected    ## PCRE rejects the pattern: `msg` is the RegexError msg
    roUnmodelled  ## accepted, not modelled for this entry: `msg` says why
    roUnknown     ## validity undecided: `msg` says why

  RxResult* = object
    outcome*: RxOutcome
    b*: Z3Bool
    i*: Z3Int
    s*: Z3String
    defs*: seq[Z3Bool]  ## definitional constraints on fresh constants
    msg*: string
    heavy*: bool
      ## RFC-0005 S8cf: the value is the priority automaton's, which Z3 takes
      ## seconds over even at a concrete subject (`regexPointSites`)


proc inSet(code: Z3Int; cs: set[char]): Z3Bool =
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

proc orAll(xs: seq[Z3Bool]): Z3Bool =
  if xs.len == 0: return mkBool(false)
  result = xs[0]
  for j in 1 ..< xs.len: result = result or xs[j]

proc andAll(xs: seq[Z3Bool]): Z3Bool =
  if xs.len == 0: return mkBool(true)
  result = xs[0]
  for j in 1 ..< xs.len: result = result and xs[j]

proc tailOk(s: Z3String; pos: Z3Int; eol: RxKind): Z3Bool =
  ## The Tail at absolute position `pos` of `s`.
  case eol
  of rxEol: (pos == len(s)) or
            ((pos + mkInt(1) == len(s)) and (at(s, pos) == mkString("\n")))
  of rxEolAbs: pos == len(s)
  else: mkBool(true)

proc unmodelled(why: string): RxResult =
  RxResult(outcome: roUnmodelled, msg: why)

type FreshName* = proc (tag: string): string
  ## A per-run-unique Z3 constant name for `tag`.

proc chosenLen(s: Z3String; p: Z3Int; f: SelForm; fresh: FreshName;
               defs: var seq[Z3Bool]): Z3Int =
  ## PCRE's chosen match length at absolute position `p` (0 <= p <=
  ## s.len), or -1: the longest match whose Tail holds (see `SelForm`).
  let lenS = len(s)
  let bolOk = (if f.bol: p == mkInt(0) else: mkBool(true))
  let fits = (p + mkInt(f.m) <= lenS) and
             matches(substr(s, p, mkInt(f.m)), rxToZ3(f.prefix))
  case f.kind
  of skFixed:
    ite(bolOk and fits and tailOk(s, p + mkInt(f.m), f.eol),
        mkInt(f.m), mkInt(-1))
  of skRun:
    # `r`: the maximal run of `runSet` from `q0`, fixed definitionally.
    let q0 = p + mkInt(f.m)
    let r = mkIntVar(fresh("__regexRun"))
    defs.add ite(q0 <= lenS,
      (r >= mkInt(0)) and (q0 + r <= lenS) and
        matches(substr(s, q0, r), star(byteSetRe(f.runSet))) and
        ((q0 + r == lenS) or not inSet(toCode(at(s, q0 + r)), f.runSet)),
      r == mkInt(0))
    let c = (if f.runHi < 0: r else: ite(r > mkInt(f.runHi), mkInt(f.runHi), r))
    ite(bolOk and fits and (c >= mkInt(f.runLo)) and
        tailOk(s, q0 + c, f.eol), mkInt(f.m) + c, mkInt(-1))
  of skNone:
    raiseAssert "chosenLen: no selection form"

proc selToZ3Memo(r: RNode; memo: var Table[pointer, Z3Regex[Z3String]]):
                 Z3Regex[Z3String] =
  let key = cast[pointer](r)
  if key in memo: return memo[key]
  result =
    case r.kind
    of rkEmpty: mkRegexEmpty[Z3String]()
    of rkEps: epsRe()
    of rkSet: byteSetRe(r.bytes)
    of rkMark: mkRegex(findMarker())
    of rkMark2: mkRegex(findMarker2())
    of rkStar: star(selToZ3Memo(r.kids[0], memo))
    of rkCat, rkAlt:
      var parts: seq[Z3Regex[Z3String]]
      for k in r.kids: parts.add selToZ3Memo(k, memo)
      if parts.len == 1: parts[0]
      elif r.kind == rkCat: concat(parts)
      else: union(parts)
  memo[key] = result

proc selToZ3*(r: RNode): Z3Regex[Z3String] =
  ## RFC-0005 S8bb. A `pcre_select` regex as Z3's. RFC-0005 S8bj: once per
  ## shared subterm (state elimination shares them).
  var memo = initTable[pointer, Z3Regex[Z3String]]()
  selToZ3Memo(r, memo)

const limitDecline* = "a (*LIMIT_MATCH=) / (*LIMIT_RECURSION=) start " &
  "option between 0 and PCRE's default, whose effect (a count of " &
  "pcre_exec.c's match() calls) is not computed"

proc utfPlain(x: Rx): bool =
  ## RFC-0005 S8bt. Every atom of `x` is whole UTF-8 characters: no byte
  ## set past ASCII (`\C`), no `(*CRLF)` dot.
  case x.kind
  of rxSet: not x.crlfDot and x.bytes <= {'\x00'..'\x7F'}
  of rxChars: not x.crlfDot
  of rxCat, rxAlt:
    for k in x.kids:
      if not utfPlain(k): return false
    true
  of rxRep: utfPlain(x.sub)
  else: true

proc lazyUtf(pr: PcreParse; entry: string; edges: seq[Edge]): bool =
  ## RFC-0005 S8bt (item 6). A UTF-mode call S8ay's edge-split reading
  ## lowers (no limit option, LF newlines, anchors at the edges only --
  ## checked by the caller): a plain pattern's languages as Z3 regexes over
  ## the UTF-8 bytes, which Z3 explores lazily, in place of the priority
  ## automaton's determinized regex (`tests/s8bt_harness/caps_probe`:
  ## past the walker's budget at 50 states). Sound on a valid subject from a character
  ## boundary (the call's errors are added after): every atom reads whole
  ## characters, so no match starts inside one and the leftmost byte
  ## offset is the leftmost character; PCRE's choice where it matters
  ## (`selectionForm` `skNone`) stays the automaton's.
  if not pr.utf or not utfPlain(pr.root): return false
  if (pr.limitMatch >= 0 and pr.limitMatch < pcreDefaultLimit) or
     (pr.limitRecursion >= 0 and pr.limitRecursion < pcreDefaultLimit):
    return false
  if entry in ["matchLen", "endsWith", "findBoundsLast"] and
     selectionForm(edges).kind == skNone:
    return false
  if entry notin ["match", "matchLen", "startsWith", "endsWith"] and
     pcreSearchEngine() == peJit837 and not buildNfa(pr, peJit837).ok:
    # Under 8.37's JIT a search whose prefix scan can stop inside a
    # character reads a continuation byte as a code point
    # (`pcre_select.buildNfa`'s decline): not plain there.
    return false
  true

proc s8bjRoute(pr: PcreParse): bool =
  ## RFC-0005 S8bj. A pattern whose every entry is the priority automaton's
  ## (with `pcre_exec`'s errors): UTF mode or a limit start option.
  pr.utf or (pr.limitMatch >= 0 and pr.limitMatch < pcreDefaultLimit) or
    (pr.limitRecursion >= 0 and pr.limitRecursion < pcreDefaultLimit)

# ---- RFC-0005 S8bb, S8bj: the priority automaton's languages ------------------

proc rawClassIs(s: Z3String; p: Z3Int; c: PrevClass; u = false): Z3Bool =
  ## RFC-0005 S8bj. What precedes position `p` of `s` is of class `c`.
  ## RFC-0005 S8bt: `u`, `(*ANY)` in UTF mode (`nextClass`).
  let b1 = toCode(at(s, p - mkInt(1)))
  let b2 = toCode(at(s, p - mkInt(2)))
  let b3 = toCode(at(s, p - mkInt(3)))
  let nel = (b1 == mkInt(0x85)) and (b2 == mkInt(0xC2))
  let lsps = inSet(b1, {'\xA8', '\xA9'}) and (b2 == mkInt(0x80)) and
             (b3 == mkInt(0xE2))
  let u3 = (b1 == mkInt(0x80)) and (b2 == mkInt(0xE2))
  case c
  of pcStart: p == mkInt(0)
  of pcOther:
    if u:
      (p > mkInt(0)) and not inSet(b1, {'\n', '\r', '\v', '\f', '\xC2', '\xE2'}) and
        not nel and not lsps and not u3
    else:
      (p > mkInt(0)) and not inSet(b1, {'\n', '\r', '\v', '\f', '\x85'})
  of pcLF: (p > mkInt(0)) and (b1 == mkInt(10)) and
           ((p == mkInt(1)) or (b2 != mkInt(13)))
  of pcCRLF: (p >= mkInt(2)) and (b1 == mkInt(10)) and (b2 == mkInt(13))
  of pcCR: (p > mkInt(0)) and (b1 == mkInt(13))
  of pcNl:
    if u: (p > mkInt(0)) and (inSet(b1, {'\v', '\f'}) or nel or lsps)
    else: (p > mkInt(0)) and inSet(b1, {'\v', '\f', '\x85'})
  of pcU1: mkBool(u) and (p > mkInt(0)) and (b1 == mkInt(0xC2))
  of pcU2: mkBool(u) and (p > mkInt(0)) and (b1 == mkInt(0xE2))
  of pcU3: mkBool(u) and (p > mkInt(1)) and u3

proc rawClassRe(c: PrevClass; u = false): Z3Regex[Z3String] =
  ## RFC-0005 S8bj. The words after which a position is of class `c`.
  ## RFC-0005 S8bt: `u` as in `rawClassIs`.
  let anyB = star(byteSetRe(pcreAnyByte))
  proc after(prefix: Z3Regex[Z3String]; bs: set[char]): Z3Regex[Z3String] =
    concat(prefix, byteSetRe(bs))
  # Words not ending in `x` (the empty one too).
  proc notEnding(x: char): Z3Regex[Z3String] =
    union(epsRe(), after(anyB, pcreAnyByte - {x}))
  case c
  of pcStart: epsRe()
  of pcOther:
    if u:
      let plain = after(anyB, pcreAnyByte -
                        {'\n', '\r', '\v', '\f', '\xC2', '\xE2', '\x80',
                         '\x85', '\xA8', '\xA9'})
      # 0x85 not after C2; 0x80 not after E2; A8 / A9 not after E2 80.
      let notE280 = union(notEnding('\x80'), after(notEnding('\xE2'), {'\x80'}))
      union(@[plain, after(notEnding('\xC2'), {'\x85'}),
              after(notEnding('\xE2'), {'\x80'}),
              after(notE280, {'\xA8', '\xA9'})])
    else:
      concat(anyB, byteSetRe(pcreAnyByte - {'\n', '\r', '\v', '\f', '\x85'}))
  of pcLF: concat(union(epsRe(), concat(anyB, byteSetRe(pcreAnyByte - {'\r'}))),
                  byteSetRe({'\n'}))
  of pcCRLF: concat(anyB, mkRegex(mkString("\r\n")))
  of pcCR: concat(anyB, byteSetRe({'\r'}))
  of pcNl:
    if u:
      union(@[after(anyB, {'\v', '\f'}), concat(anyB, mkRegex(mkString("\xC2\x85"))),
              concat(anyB, concat(mkRegex(mkString("\xE2\x80")),
                                  byteSetRe({'\xA8', '\xA9'})))])
    else: concat(anyB, byteSetRe({'\v', '\f', '\x85'}))
  of pcU1: (if u: after(anyB, {'\xC2'}) else: mkRegexEmpty[Z3String]())
  of pcU2: (if u: after(anyB, {'\xE2'}) else: mkRegexEmpty[Z3String]())
  of pcU3: (if u: concat(anyB, mkRegex(mkString("\xE2\x80"))) else: mkRegexEmpty[Z3String]())

type PrioLangs = object
  ## RFC-0005 S8bb, S8bj. A pattern's selection languages, per variant: the
  ## canonical class of what precedes the start (`pcre_select.canonPc0`;
  ## one variant when the pattern cannot tell them apart).
  ok: bool
  why: string
  n: Nfa
  vars: seq[PrevClass]
  mark, none, ends, noOcc, first, span: seq[Z3Regex[Z3String]]
  errM, errR, errMAt, errRAt: seq[Z3Regex[Z3String]]
    ## RFC-0005 S8bt: the call ends in a limit error (`leCounted`), were
    ## its attempts made: the anchored attempt's (`lkErrM`, `lkErrR`) or
    ## the search's (`skErrM`, `skErrR`; `skErrMAt`, `skErrRAt`: marked at
    ## the attempt)

proc limitNfa*(pr: PcreParse; engine: PcreEngine; room = 0): Nfa =
  ## RFC-0005 S8bt. The automaton of a call, counting `match()`'s calls
  ## when the pattern sets a limit between 0 and the default (`room`: the
  ## groups the call's ovector has room for).
  result = buildNfa(pr, engine)
  if result.ok and limitEffect(result)[0] == leUnknown:
    result = buildNfa(pr, engine, limitRoom = room)

proc prioLangs(sp: RegexSpec; pr: PcreParse; wantAnch, wantEnds: bool;
               wantSearch = false; wantSpan = false;
               engine = peInterp; room = 0): PrioLangs =
  ## RFC-0005 S8bt: `engine` is the one the call runs on -- an unanchored
  ## call's is std/re's library's (`pcre_engine.pcreSearchEngine`), an
  ## anchored call's the interpreter. Every language of an unanchored call
  ## (its search, and the attempt the search finds) is that engine's.
  ## `room`: the groups the call's ovector has room for (`limitNfa`).
  let n = limitNfa(pr, engine, room)
  let key = sp.flag & ":" & sp.pattern & "|room" & $room
  result.n = n
  if not n.ok: return PrioLangs(ok: false, why: n.why)
  result.ok = true
  result.vars = startClasses(n)
  for pc in result.vars:
    template take(l: SelLang; dst: untyped) =
      if not l.ok: return PrioLangs(ok: false, why: l.why)
      result.dst.add selToZ3(l.re)
    if wantAnch:
      take(selectionLangV(n, key, lkMark, pc), mark)
      take(selectionLangV(n, key, lkNone, pc), none)
    if wantEnds:
      take(selectionLangV(n, key, lkEnds, pc, nonEmpty = true), ends)
    if wantSearch:
      take(searchLangV(n, key, skNoOcc, pc), noOcc)
      take(searchLangV(n, key, skFirst, pc), first)
    if wantSpan:
      take(searchLangV(n, key, skSpan, pc), span)
    if limitEffect(n)[0] == leCounted:
      if wantSearch:
        take(searchLangV(n, key, skErrM, pc), errM)
        take(searchLangV(n, key, skErrR, pc), errR)
        take(searchLangV(n, key, skErrMAt, pc), errMAt)
        take(searchLangV(n, key, skErrRAt, pc), errRAt)
      else:
        take(selectionLangV(n, key, lkErrM, pc), errM)
        take(selectionLangV(n, key, lkErrR, pc), errR)

proc classIs(n: Nfa; s: Z3String; p: Z3Int; rep: PrevClass): Z3Bool =
  var parts: seq[Z3Bool]
  for c in PrevClass:
    if canonPc0(n, c) == rep: parts.add rawClassIs(s, p, c, uAny(n))
  orAll(parts)

proc variant(pl: PrioLangs; s: Z3String; p: Z3Int;
             f: proc (v: int): Z3Bool): Z3Bool =
  ## `f` of the variant of position `p` of `s`.
  result = f(pl.vars.high)
  for v in countdown(pl.vars.high - 1, 0):
    result = ite(classIs(pl.n, s, p, pl.vars[v]), f(v), result)

proc splitAt(u: Z3String; k: Z3Int; fresh: FreshName; tag: string;
             defs: var seq[Z3Bool]): (Z3String, Z3String) =
  ## RFC-0005 S8bb. `u[0 ..< k]` and `u[k ..]` as fresh strings whose
  ## concatenation is `u` (`0 <= k <= len(u)` holds wherever `k` is
  ## defined). Z3 decides a marked word built from these concatenation
  ## equations far more reliably than one built from nested `substr`s of a
  ## symbolic offset (measured: the captures differential timed out on 6 of
  ## 3150 ground queries with `substr`).
  let x = mkStringVar(fresh(tag & "Pre"))
  let y = mkStringVar(fresh(tag & "Post"))
  defs.add (u == concat(x, y)) and (len(x) == k)
  (x, y)

proc utf8ValidRe*(): Z3Regex[Z3String] =
  ## RFC-0005 S8bj. The valid UTF-8 strings (RFC 3629, PCRE's `valid_utf`).
  let t = byteSetRe({'\x80'..'\xBF'})
  proc b(lo, hi: char): Z3Regex[Z3String] = byteSetRe({lo..hi})
  star(union(@[
    b('\x00', '\x7F'),
    concat(b('\xC2', '\xDF'), t),
    concat(@[b('\xE0', '\xE0'), b('\xA0', '\xBF'), t]),
    concat(@[byteSetRe({'\xE1'..'\xEC', '\xEE', '\xEF'}), t, t]),
    concat(@[b('\xED', '\xED'), b('\x80', '\x9F'), t]),
    concat(@[b('\xF0', '\xF0'), b('\x90', '\xBF'), t, t]),
    concat(@[b('\xF1', '\xF3'), t, t, t]),
    concat(@[b('\xF4', '\xF4'), b('\x80', '\x8F'), t, t])]))

proc madeAtZ3(n: Nfa; v: Z3String; filt: FilterKind): Z3Bool =
  ## RFC-0005 S8bj, S8bt. `pcre_select.attemptMade` at the start of `v` (a
  ## start the scan `filt` stopped at): pcre_exec.c's minimum-length and
  ## required-character checks.
  if n.noStartOpt: return mkBool(true)
  let so = n.so
  var conds: seq[Z3Bool]
  if so.minLength > 0: conds.add len(v) >= mkInt(so.minLength)
  if so.reqChar >= 0:
    let r1 = char(so.reqChar)
    var rs = {r1}
    if so.reqCaseless: rs.incl otherCaseOf(r1)
    let skip = (if filt == fkFirst: 1 else: 0)
    let tl = substr(v, mkInt(skip), len(v) - mkInt(skip))
    conds.add (len(v) >= mkInt(reqByteMax)) or
              matches(tl, concat(@[star(byteSetRe(pcreAnyByte)), byteSetRe(rs),
                                   star(byteSetRe(pcreAnyByte))]))
  andAll(conds)

proc attemptMadeZ3(n: Nfa; u: Z3String; anchored: bool; fresh: FreshName;
                   defs: var seq[Z3Bool]): Z3Bool =
  ## RFC-0005 S8bj. A search on `u` (the subject from the start offset)
  ## calls `match()` at least once (`pcre_select.attemptMade` after the
  ## start-of-match scan): what a `(*LIMIT_..=0)` turns into an error.
  let so = n.so
  let filt = (if anchored or n.noStartOpt: fkNone else: n.filter)
  var v = u
  if filt in {fkFirst, fkBits}:
    let stop = (if filt == fkFirst:
                  {char(so.firstChar)} + (if so.firstCaseless:
                    {otherCaseOf(char(so.firstChar))} else: {})
                else: so.bits)
    let q = mkIntVar(fresh("__regexScan"))
    let (pre, rest) = splitAt(u, q, fresh, "__regexScan", defs)
    defs.add matches(pre, star(byteSetRe(pcreAnyByte - stop))) and
             ((len(rest) == mkInt(0)) or inSet(toCode(at(rest, mkInt(0))), stop))
    v = rest
  madeAtZ3(n, v, filt)

proc callError(pl: PrioLangs; s: Z3String; start: Z3Int; anchored: bool;
               fresh: FreshName; defs: var seq[Z3Bool]): (Z3Bool, Z3Int) =
  ## RFC-0005 S8bj. Whether `pcre_exec` runs the call without an error, and
  ## the error code otherwise: a bad offset, an invalid UTF-8 subject, a
  ## start inside a character, a `(*LIMIT_..=0)` reached.
  let n = pl.n
  let lenS = len(s)
  let bad = (start < mkInt(0)) or (start > lenS)
  var okParts = @[not bad]
  var code = mkInt(0)
  let (le, lcode) = limitEffect(n)
  if le == leZero:
    let u = substr(s, start, lenS - start)
    let hit = attemptMadeZ3(n, u, anchored, fresh, defs)
    okParts.add not hit
    code = mkInt(lcode)
  elif le == leCounted:
    # RFC-0005 S8bt: the attempt that passes a limit (the anchored one, or
    # the search's at a fresh `q`), if pcre_exec.c makes it.
    let u = substr(s, start, lenS - start)
    let filt = (if anchored or n.noStartOpt: fkNone else: n.filter)
    var hits: array[2, Z3Bool]
    for i in 0 .. 1:
      let l = (if i == 0: pl.errM else: pl.errR)
      let lAt = (if i == 0: pl.errMAt else: pl.errRAt)
      let tag = (if i == 0: "__regexLimitM" else: "__regexLimitR")
      let has = variant(pl, s, start, proc (v: int): Z3Bool =
        matches(u, l[v]))
      if anchored:
        hits[i] = has and madeAtZ3(n, u, filt)
        continue
      let q = mkIntVar(fresh(tag))
      let (pre, rest) = splitAt(u, q, fresh, tag, defs)
      let marked = concat(pre, findMarker(), rest)
      defs.add ite(has,
        (q >= mkInt(0)) and (q <= len(u)) and
          variant(pl, s, start, proc (v: int): Z3Bool =
            matches(marked, lAt[v])),
        q == mkInt(0))
      hits[i] = has and madeAtZ3(n, rest, filt)
    let hitM = hits[0]
    let hitR = hits[1]
    okParts.add not (hitM or hitR)
    code = ite(hitM, mkInt(pcreErrMatchLimit),
               ite(hitR, mkInt(pcreErrRecursionLimit), code))
  if n.utf:
    let invalid = not matches(s, utf8ValidRe())
    let inside = (start > mkInt(0)) and (start < lenS) and
                 inSet(toCode(at(s, start)), {'\x80'..'\xBF'})
    okParts.add (not invalid) and not inside
    code = ite(invalid, mkInt(pcreErrBadUtf8),
               ite(inside, mkInt(pcreErrBadUtf8Offset), code))
  (andAll(okParts), ite(bad, mkInt(pcreErrBadOffset), code))

proc prioChosenLen(s: Z3String; p: Z3Int; pl: PrioLangs; fresh: FreshName;
                   defs: var seq[Z3Bool]; valid: Z3Bool): Z3Int =
  ## RFC-0005 S8bb. PCRE's (anchored) match length at absolute position `p`
  ## of `s` (`0 <= p <= s.len` where `valid`), or -1: a fresh Int fixed by
  ## a definitional constraint over the marked suffix (`lkMark`) and the
  ## no-match language (`lkNone`). Where not `valid` it is -1.
  let u = substr(s, p, len(s) - p)
  let k = mkIntVar(fresh("__regexLen"))
  let marked = concat(substr(u, mkInt(0), k), findMarker(),
                      substr(u, k, len(u) - k))
  let def = variant(pl, s, p, proc (v: int): Z3Bool =
    ((k == mkInt(-1)) and matches(u, pl.none[v])) or
    ((k >= mkInt(0)) and (k <= len(u)) and matches(marked, pl.mark[v])))
  defs.add ite(valid, def, k == mkInt(-1))
  k

proc prioEndsWith(s: Z3String; pl: PrioLangs): Z3Bool =
  ## RFC-0005 S8bb, S8bj. `endsWith(s, R)`: some `i < s.len` whose
  ## (anchored) match ends at the end -- `s[i..]` (non-empty) in `lkEnds`
  ## of the variant of `i`. Under UTF the subject must be valid (`matchLen`
  ## is an error code otherwise, and inside a character).
  var parts: seq[Z3Regex[Z3String]]
  for v, rep in pl.vars:
    var pre: seq[Z3Regex[Z3String]]
    for c in PrevClass:
      if canonPc0(pl.n, c) == rep: pre.add rawClassRe(c, uAny(pl.n))
    parts.add concat((if pre.len == 1: pre[0] else: union(pre)), pl.ends[v])
  result = matches(s, (if parts.len == 1: parts[0] else: union(parts)))
  if pl.n.utf: result = result and matches(s, utf8ValidRe())
  if limitEffect(pl.n)[0] == leZero: result = mkBool(false)

proc prioLeftmost(pl: PrioLangs; s, u: Z3String; start: Z3Int;
                  fresh: FreshName; defs: var seq[Z3Bool];
                  callOk = mkBool(true)): (Z3Bool, Z3Int) =
  ## RFC-0005 S8bb. The match the search from `start` finds in `u` (the
  ## subject from `start`), from the search languages: whether there is
  ## one, and its offset `q` in `u` (0 when none) -- a fresh Int fixed by a
  ## definitional constraint over the marked `u` (`skFirst`).
  let occurs = not variant(pl, s, start, proc (v: int): Z3Bool =
    matches(u, pl.noOcc[v]))
  let q = mkIntVar(fresh("__regexFind"))
  let (pre, rest) = splitAt(u, q, fresh, "__regexFind", defs)
  let marked = concat(pre, findMarker(), rest)
  # RFC-0005 S8bj: only where the call runs without an error (in UTF mode
  # the languages say nothing of an invalid subject).
  defs.add ite((if pl.n.utf: callOk and occurs else: occurs),
    (q >= mkInt(0)) and (q <= len(u)) and
      variant(pl, s, start, proc (v: int): Z3Bool =
        matches(marked, pl.first[v])),
    q == mkInt(0))
  (occurs, q)

proc prioSpan(pl: PrioLangs; s, u: Z3String; start: Z3Int;
              fresh: FreshName; defs: var seq[Z3Bool];
              callOk = mkBool(true)): (Z3Bool, Z3Int) =
  ## RFC-0005 S8bj. The end `e` in `u` of the match the search finds (0
  ## when none), from `u` marked at its start and end (`skSpan`): for a
  ## pattern whose found attempt is not the anchored one (a SKIP:NAME
  ## without its MARK reads differently there).
  let occurs = not variant(pl, s, start, proc (v: int): Z3Bool =
    matches(u, pl.noOcc[v]))
  let q = mkIntVar(fresh("__regexFind"))
  let e = mkIntVar(fresh("__regexFindEnd"))
  let (pre, rest) = splitAt(u, q, fresh, "__regexFind", defs)
  let (mid, post) = splitAt(rest, e - q, fresh, "__regexFindEnd", defs)
  let marked = concat(@[pre, findMarker(), mid, findMarker2(), post])
  defs.add ite((if pl.n.utf: callOk and occurs else: occurs),
    (q >= mkInt(0)) and (q <= e) and (e <= len(u)) and
      variant(pl, s, start, proc (v: int): Z3Bool =
        matches(marked, pl.span[v])),
    (q == mkInt(0)) and (e == mkInt(0)))
  (occurs, e)

proc lowerCapture(sp: RegexSpec; pr: PcreParse; s: Z3String; start: Z3Int;
                  fresh: FreshName; arrLen: Z3Int; old: Z3String;
                  oldI: Z3Int): RxResult =
  ## RFC-0005 S8bb. One group of a captures overload, `sp.entry` being
  ## `capture|<call>|<g>`: the value of `matches[g - 1]` after the call
  ## (svString), `old` before it, `arrLen` the length of `matches`. For
  ## `findBounds`' bounds overload (`matches: var openArray[tuple[first,
  ## last: int]]`) `captureFirst` / `captureLast` are the element's fields
  ## (svInt; `oldI` the field before the call): the group's `(first, last)`
  ## in the subject, `(-1, 0)` when unset.
  ## `std/re` (Nim 2.2.10, probed): the call runs PCRE with an ovector of
  ## `arrLen + 1` pairs; on a match PCRE returns 1 + the highest SET group,
  ## or 0 when that group is past the ovector, and Nim writes `matches[i -
  ## 1]` for `i` in `1 ..< result` -- the group's span, or `""` when it is
  ## unset. So `matches[g - 1]` is written iff the call matched, no group
  ## past `arrLen` is set, and some group `>= g` is (and `g <= arrLen`).
  ## Nothing is written on a miss or an error. The match is PCRE's chosen
  ## one: the anchored attempt at `start` (`match`, `matchLen`) or the
  ## attempt the search finds (`find`, `contains`, `findBounds`; RFC-0005
  ## S8bj: an unanchored attempt, whose verbs read differently); its groups
  ## come from `pcre_select.captureLangV`.
  let parts = sp.entry.split('|')
  let what = parts[1]
  let g = parseInt(parts[2])
  let search = what in ["find", "contains", "findBounds"]
  let pl = prioLangs(sp, pr, not search, false, search,
                     engine = (if search: pcreSearchEngine() else: peInterp))
  if not pl.ok: return unmodelled(sp.entry & ": " & pl.why)
  let n = pl.n
  if limitEffect(n)[0] == leUnknown:
    return unmodelled(sp.entry & ": " & limitDecline)
  let key = sp.flag & ":" & sp.pattern
  # RFC-0005 S8bj: an unanchored attempt also reads whether it starts at a
  # CRLF's LF past the start offset (a SKIP:NAME without its MARK).
  let eligs = (if search and n.hasNeverSkip: @[false, true] else: @[false])
  # RFC-0005 S8bt: the found attempt's `ignore_skip_arg` (a mixed
  # SKIP:NAME's count kept from the attempt before), read off the search
  # (`foundIgn`).
  let igs = (if search: attemptIgns(n) else: @[0'i8])
  var firstIg: seq[seq[Z3Regex[Z3String]]]       # [ign][variant]
  if igs.len > 1:
    for ig in igs:
      var f: seq[Z3Regex[Z3String]]
      for pc in pl.vars:
        let l = searchLangV(n, key, skFirst, pc, foundIgn = ig)
        if not l.ok: return unmodelled(sp.entry & ": " & l.why)
        f.add selToZ3(l.re)
      firstIg.add f
  # [group][(ign * variants + variant) * 2 + elig]
  var setRe, capRe: seq[seq[Z3Regex[Z3String]]]
  for h in 1 .. pr.groups:
    var a, c: seq[Z3Regex[Z3String]]
    for ig in igs:
      for pc in pl.vars:
        for el in [false, true]:
          if el and el notin eligs:
            a.add a[^1]
            if h == g: c.add c[^1]
            continue
          let ls = captureLangV(n, key, h, pc, false, not search, el, ig)
          if not ls.ok: return unmodelled(sp.entry & ": " & ls.why)
          a.add selToZ3(ls.re)
          if h == g:
            let lc = captureLangV(n, key, h, pc, true, not search, el, ig)
            if not lc.ok: return unmodelled(sp.entry & ": " & lc.why)
            c.add selToZ3(lc.re)
    setRe.add a
    capRe.add c
  let lenS = len(s)
  let u = substr(s, start, lenS - start)
  var res = RxResult(outcome: roValue)
  let (callOk, _) = callError(pl, s, start, not search, fresh, res.defs)
  var found: Z3Bool
  var p = start
  if search:
    let (occurs, q) = prioLeftmost(pl, s, u, start, fresh, res.defs, callOk)
    found = callOk and occurs
    p = start + q
  else:
    found = callOk and not variant(pl, s, start,
      proc (v: int): Z3Bool = matches(u, pl.none[v]))
  let w = substr(s, p, lenS - p)
  let elig = (if eligs.len == 2:
                (p > start) and rawClassIs(s, p, pcCR, uAny(pl.n)) and
                (toCode(at(s, p)) == mkInt(10))
              else: mkBool(false))
  let nv = pl.vars.len
  proc atVariant(f: proc (i: int): Z3Bool): Z3Bool =
    proc atIgn(gi: int): Z3Bool =
      variant(pl, s, p, proc (v: int): Z3Bool =
        ite(elig, f(2 * (gi * nv + v) + 1), f(2 * (gi * nv + v))))
    result = atIgn(igs.high)
    if igs.len > 1:
      # The found attempt's count: the `skFirst` language of that count
      # holds of `u` marked at `q`.
      let lenU = len(u)
      let markedQ = concat(substr(u, mkInt(0), p - start), findMarker(),
                           substr(u, p - start, lenU - (p - start)))
      for gi in countdown(igs.high - 1, 0):
        let isIg = variant(pl, s, start, proc (v: int): Z3Bool =
          matches(markedQ, firstIg[gi][v]))
        result = ite(isIg, atIgn(gi), result)
  proc isSet(h: int): Z3Bool =
    atVariant(proc (i: int): Z3Bool = matches(w, setRe[h - 1][i]))
  var fits, higher: seq[Z3Bool]
  for h in 1 .. pr.groups:
    fits.add (mkInt(h) <= arrLen) or not isSet(h)
    if h >= g: higher.add isSet(h)
  let written = found and (mkInt(g) <= arrLen) and andAll(fits) and
                orAll(higher)
  let a = mkIntVar(fresh("__regexCapStart"))
  let b = mkIntVar(fresh("__regexCapEnd"))
  let (wa, wRest) = splitAt(w, a, fresh, "__regexCapStart", res.defs)
  let (span, wb) = splitAt(wRest, b - a, fresh, "__regexCapEnd", res.defs)
  let marked = concat(@[wa, findMarker(), span, findMarker2(), wb])
  let on = found and isSet(g)
  res.defs.add ite(on,
    (a >= mkInt(0)) and (a <= b) and (b <= len(w)) and
      atVariant(proc (i: int): Z3Bool = matches(marked, capRe[g - 1][i])),
    (a == mkInt(0)) and (b == mkInt(0)))
  case parts[0]
  of "captureFirst":
    res.i = ite(written, ite(on, p + a, mkInt(-1)), oldI)
  of "captureLast":
    res.i = ite(written, ite(on, p + b - mkInt(1), mkInt(0)), oldI)
  else:
    res.s = ite(written, ite(on, span, mkString("")), old)
  res

proc lowerPrio(sp: RegexSpec; pr: PcreParse; s: Z3String; start: Z3Int;
               fresh: FreshName; why: string): RxResult =
  ## RFC-0005 S8bb, S8bj. Every entry from the priority automaton: the
  ## anchored attempt (`match`, `matchLen`, `startsWith`, `endsWith`) or
  ## the search (`find`, `contains`, `findBounds`), with `pcre_exec`'s
  ## errors (`callError`).
  let search = sp.entry in ["contains", "find", "findBoundsFirst",
                            "findBoundsFirstCap", "findBoundsLast"]
  let last = sp.entry == "findBoundsLast"
  let eng = (if search: pcreSearchEngine() else: peInterp)
  var pl = prioLangs(sp, pr, last or not search and sp.entry != "endsWith",
                     sp.entry == "endsWith", search, engine = eng)
  if pl.ok and last and pl.n.hasNeverSkip:
    pl = prioLangs(sp, pr, false, false, true, true, engine = eng)
  if not pl.ok: return unmodelled(sp.entry & ": " & why & pl.why)
  let n = pl.n
  if limitEffect(n)[0] == leUnknown:
    return unmodelled(sp.entry & ": " & limitDecline)
  let lenS = len(s)
  let u = substr(s, start, lenS - start)
  var res = RxResult(outcome: roValue)
  if sp.entry == "endsWith":
    res.b = prioEndsWith(s, pl)
    return res
  if sp.entry == "startsWith":
    # `matchLen(s, R, 0) >= 0`.
    let (ok0, _) = callError(pl, s, mkInt(0), true, fresh, res.defs)
    res.b = ok0 and not matches(s, pl.none[pl.vars.find(canonPc0(n, pcStart))])
    return res
  let (ok, err) = callError(pl, s, start, not search, fresh, res.defs)
  if search:
    let (occurs, q) = prioLeftmost(pl, s, u, start, fresh, res.defs, ok)
    case sp.entry
    of "contains":
      res.b = ok and occurs
    of "find", "findBoundsFirst":
      res.i = ite(ok, ite(occurs, start + q, mkInt(-1)), err)
    of "findBoundsFirstCap":
      res.i = ite(ok and occurs, start + q, mkInt(-1))
    else:
      # The found match's end: the anchored attempt's at `q` (the same
      # match), or the span language's.
      var e: Z3Int
      if pl.span.len > 0:
        e = start + prioSpan(pl, s, u, start, fresh, res.defs, ok)[1]
      else:
        let first = start + q
        e = first + prioChosenLen(s, first, pl, fresh, res.defs, ok and occurs)
      res.i = ite(ok and occurs, e - mkInt(1), mkInt(0))
    return res
  case sp.entry
  of "match":
    # `matchLen != -1`: an error code reads as a match.
    res.b = (not ok) or not variant(pl, s, start, proc (v: int): Z3Bool =
      matches(u, pl.none[v]))
  of "matchLen":
    res.i = ite(ok, prioChosenLen(s, start, pl, fresh, res.defs, ok), err)
  else:
    raiseAssert "lowerPrio: entry `" & sp.entry & "`"
  res

type RegexPoint* = object
  ## RFC-0005 S8cf. A call's value at one concrete subject (`concreteEntry`).
  ok*: bool      ## false: the automaton does not read this call
  b*: bool
  i*: int
  s*: string

var pointNfas {.threadvar.}: Table[string, Nfa]

proc pointNfa(sp: RegexSpec; pr: PcreParse; engine: PcreEngine): Nfa =
  let key = $engine & ":" & sp.flag & ":" & sp.pattern
  if key in pointNfas: return pointNfas[key]
  result = limitNfa(pr, engine)
  if not result.ok:
    # RFC-0005 S8cf (item 4): what no language holds, a concrete call reads.
    let c = buildNfa(pr, engine, limitRoom = 0, concrete = true)
    if c.ok: result = c
  pointNfas[key] = result

proc concreteEntry*(sp: RegexSpec; pr: PcreParse; s: string; start: int;
                    by = ""): RegexPoint =
  ## RFC-0005 S8cf. `sp.entry` on `s` from `start` by the automaton the Z3
  ## formulas are verified against, with std/re's reading of the result
  ## (lib/impure/re.nim, Nim 2.2.10). `replace` is the same loop
  ## (`pcre_select.pcreReplace`, `by` literal). A captures overload, a start
  ## option's limit that makes every call an error, or a call the automaton
  ## stops at is not `ok`. The caller keeps `s` within `limitReach`'s safe
  ## length: past it the real call can stop at one of PCRE's limits.
  if pr.status != psOk or sp.entry.startsWith("capture"): return
  let anch = sp.entry in ["match", "matchLen", "startsWith", "endsWith"]
  let n = pointNfa(sp, pr, (if anch: peInterp else: pcreSearchEngine()))
  if not n.ok: return
  case limitEffect(n)[0]
  of leUnknown, leZero: return
  of leNone, leCounted: discard
  if sp.entry == "replace":
    var stopped = false
    let v = pcreReplace(n, s, by, stopped)
    return RegexPoint(ok: not stopped, s: v)
  proc exec(st: int): tuple[rc, a, b: int] =
    if st < 0 or st > s.len: return (pcreErrBadOffset, 0, 0)
    let r = pcreExec(n, s, st, anch)
    (r[0], r[1], r[2])
  if sp.entry == "endsWith":
    for i in 0 ..< s.len:
      let r = exec(i)
      if r.rc == pcreUnmodelled: return
      if r.rc >= 0 and r.b - r.a == s.len - i:
        return RegexPoint(ok: true, b: true)
    return RegexPoint(ok: true)
  let r = exec(start)
  if r.rc == pcreUnmodelled: return
  let hit = r.rc >= 0
  case sp.entry
  of "match": RegexPoint(ok: true, b: (if hit: true else: r.rc != -1))
  of "startsWith": RegexPoint(ok: true, b: hit)
  of "contains": RegexPoint(ok: true, b: hit)
  of "matchLen": RegexPoint(ok: true, i: (if hit: r.b - r.a else: r.rc))
  of "find", "findBoundsFirst":
    RegexPoint(ok: true, i: (if hit: r.a else: r.rc))
  of "findBoundsFirstCap": RegexPoint(ok: true, i: (if hit: r.a else: -1))
  of "findBoundsLast": RegexPoint(ok: true, i: (if hit: r.b - 1 else: 0))
  else: RegexPoint()

proc concreteAttempts*(sp: RegexSpec; pr: PcreParse; s: string;
                       start: int): int =
  ## RFC-0016 WIN-F1b. How many `match()` attempts `concreteEntry` makes at
  ## most for this call on `s`: one for an anchored call or pattern, else
  ## one per start position the search's first-byte filter admits
  ## (`created`), the end included. An attempt costs up to the subject's
  ## length, and a search that fails every attempt over a long subject
  ## (`find` of `(a|b)*c` over 3000 bytes: 141 s on Z3 5.1's host, the
  ## attempts' deep frames) is quadratic work no caller can wait for;
  ## `high(int)` where the automaton is not read.
  if pr.status != psOk or sp.entry.startsWith("capture"): return high(int)
  let anch = sp.entry in ["match", "matchLen", "startsWith", "endsWith"]
  let n = pointNfa(sp, pr, (if anch: peInterp else: pcreSearchEngine()))
  if not n.ok: return high(int)
  if sp.entry == "endsWith": return s.len + 1
  if anch or n.anchoredPat: return 1
  if n.noStartOpt: return max(0, s.len - start) + 1
  for x in max(start, 0) .. s.len:
    if created(n, s, x, start):
      inc result
  max(result, 1)

proc linearEntry*(sp: RegexSpec; pr: PcreParse; s: string;
                  start: int): RegexPoint =
  ## RFC-0016 WIN-F1d. `concreteEntry` for an unanchored search call
  ## (`contains`, `find`, `findBoundsFirst`, `findBoundsFirstCap`,
  ## `findBoundsLast`) in one pass over `s`: the search language the Z3
  ## encoding reads (`searchLangV`, `skFirst` / `skSpan`, the automaton the
  ## engine verifies it against) run with its marks placed at every offset
  ## (`searchRun`), O(|s| * states). `concreteEntry` re-runs the attempt at
  ## every start position, which is quadratic in `s` where every attempt
  ## fails (`find` of `(a|b)*c` over 3000 bytes: 141 s). `ok` is false, and
  ## the caller reads the call another way, where the language is not built
  ## (a size cap, a pattern that declines), where a limit is counted
  ## (`leCounted`: the value can be an error code), where the found
  ## attempt's `ignore_skip_arg` is not unique, and for a subject or start
  ## that UTF-8 mode answers by error code.
  if pr.status != psOk: return
  if sp.entry notin ["contains", "find", "findBoundsFirst",
                     "findBoundsFirstCap", "findBoundsLast"]: return
  if start < 0 or start > s.len: return
  let n = limitNfa(pr, pcreSearchEngine())
  if not n.ok or limitEffect(n)[0] != leNone: return
  if n.countArgs and attemptIgns(n).len > 1: return
  if n.utf and (utf8Error(s) >= 0 or
      (start > 0 and start < s.len and (ord(s[start]) and 0xC0) == 0x80)):
    return
  let span = sp.entry == "findBoundsLast"
  let pc = classAt(s, start, uAny(n))
  let key = sp.flag & ":" & sp.pattern & "|room0"
  let lang = searchLangV(n, key, (if span: skSpan else: skFirst), pc)
  if not lang.ok: return
  let r = searchRun(lang, s, start, span)
  case sp.entry
  of "contains": RegexPoint(ok: true, b: r.found)
  of "find", "findBoundsFirst":
    RegexPoint(ok: true, i: (if r.found: start + r.q else: -1))
  of "findBoundsFirstCap":
    RegexPoint(ok: true, i: (if r.found: start + r.q else: -1))
  else:
    RegexPoint(ok: true, i: (if r.found: start + r.e - 1 else: 0))

proc lowerRegexEntry*(sp: RegexSpec; pr: PcreParse; s: Z3String;
                      start: Z3Int; fresh: FreshName;
                      arrLen = mkInt(0); old = mkString("");
                      oldI = mkInt(0)): RxResult =
  ## RFC-0005 S8ay. The value of `sp.entry` on subject `s` from `start` (0
  ## for `startsWith` / `endsWith`). `replace` is lowered by the walker
  ## (`runtime_strings.nim`), not here. RFC-0005 S8bb: a captures
  ## overload's group (`lowerCapture`; `arrLen` the `matches` length, `old`
  ## the element before the call, `oldI` a bounds element's field).
  case pr.status
  of psRejected: return RxResult(outcome: roRejected, msg: pr.errMsg)
  of psUnknown: return RxResult(outcome: roUnknown, msg: pr.reason)
  of psUnmodelled:
    return unmodelled(pr.reason)
  of psOk: discard
  if sp.entry.startsWith("capture"):
    return lowerCapture(sp, pr, s, start, fresh, arrLen, old, oldI)
  let (fine, edges, why) = splitEdges(pr.root)
  let lenS = len(s)
  # RFC-0005 S8bp: from a literal 0 (`contains(s, re)` and `match(s, re)`
  # without a start), the subject is `s` itself and the start is in range,
  # so neither the `str.substr` nor the range test is built. The query
  # then reads `s`'s own membership, which `checkCapped` merges with the
  # others on `s` (`mergeMemberships`).
  let from0 = isNumeralAst(start.ctx, start.raw) and
              getNumeralString(start) == "0"
  let bad = (start < mkInt(0)) or (start > lenS)
  let u = if from0: s else: substr(s, start, lenS - start)
  let st0 = start == mkInt(0)
  let lazyU = fine and pr.nl == nlLF and lazyUtf(pr, sp.entry, edges)
  if not fine or pr.nl != nlLF or (s8bjRoute(pr) and not lazyU):
    # RFC-0005 S8bb: an anchor away from a top-level edge, `(*ACCEPT)`, a
    # verb, or a newline convention other than LF (whose `$` and bumpalong
    # the edge-split reading does not know); RFC-0005 S8bj: UTF mode or a
    # limit start option: every entry is the priority automaton's.
    result = lowerPrio(sp, pr, s, start, fresh,
                       (if fine: "" else: why & "; "))
    result.heavy = true
    return
  let anyByte = byteSetRe(pcreAnyByte)
  var nb, bl: seq[Z3Regex[Z3String]]
  var nbM: seq[Z3Regex[Z3String]]
  for e in edges:
    let r = concat(rxToZ3(e.body), tailRe(e.eol))
    if e.bol: bl.add r
    else:
      nb.add r
      nbM.add concat(rxToZ3(e.body, marked = true), tailRe(e.eol, true))
  let nbRe = (if nb.len == 0: mkRegexEmpty[Z3String]()
              elif nb.len == 1: nb[0] else: union(nb))
  let blRe = (if bl.len == 0: mkRegexEmpty[Z3String]()
              elif bl.len == 1: bl[0] else: union(bl))
  proc inNb(x: Z3String): Z3Bool =
    (if nb.len > 0: matches(x, nbRe) else: mkBool(false))
  proc inBl(x: Z3String): Z3Bool =
    (if bl.len > 0: matches(x, blRe) else: mkBool(false))
  var occ: seq[Z3Bool]
  if nb.len > 0: occ.add matches(u, concat(star(anyByte), nbRe))
  if bl.len > 0: occ.add (if from0: inBl(u) else: st0 and inBl(u))
  let occurs = orAll(occ)
  var res = RxResult(outcome: roValue)
  proc leftmost(res: var RxResult): Z3Int =
    # The leftmost occurrence offset `q` in `u` (when `occurs`): a match
    # starts at `q`, and none starts earlier -- for an anchor-free
    # alternative, the marked subject `u[0..<q] & '#' & u[q..]` is not in
    # `B* . X`, X the words of the language with one marker inserted after
    # a non-empty prefix (`rxToZ3(marked = true)` intersected with "exactly
    # one marker").
    let q = mkIntVar(fresh("__regexFind"))
    let rest = substr(u, q, len(u) - q)
    var atQ = @[inNb(rest)]
    if bl.len > 0: atQ.add((q == mkInt(0)) and st0 and inBl(u))
    var earlier: seq[Z3Bool]
    if bl.len > 0: earlier.add(st0 and (q > mkInt(0)) and inBl(u))
    if nb.len > 0:
      let marked = concat(substr(u, mkInt(0), q), findMarker(), rest)
      let one = concat(star(anyByte), mkRegex(findMarker()), star(anyByte))
      let x = intersect(one, (if nbM.len == 1: nbM[0] else: union(nbM)))
      earlier.add matches(marked, concat(star(anyByte), x))
    res.defs.add ite(occurs,
      (q >= mkInt(0)) and (q <= len(u)) and orAll(atQ) and not orAll(earlier),
      q == mkInt(0))
    q
  case sp.entry
  of "match":
    res.b = if from0: orAll((if nb.len > 0: @[inNb(u)] else: @[]) &
                            (if bl.len > 0: @[inBl(u)] else: @[]))
            else: bad or inNb(u) or (st0 and inBl(u))
  of "startsWith":
    res.b = inNb(s) or inBl(s)
  of "contains":
    res.b = if from0: occurs else: (not bad) and occurs
  of "find", "findBoundsFirst":
    let q = leftmost(res)
    res.i = ite(bad, mkInt(-24), ite(occurs, start + q, mkInt(-1)))
  of "findBoundsFirstCap":
    # RFC-0005 S8bb: the captures overload of `findBounds` returns
    # `(-1, 0)` on every PCRE error, a bad offset included (probed); the
    # plain one returns the error code first.
    let q = leftmost(res)
    res.i = ite((not bad) and occurs, start + q, mkInt(-1))
  of "matchLen", "endsWith", "findBoundsLast":
    let f = selectionForm(edges)
    if f.kind == skNone:
      # RFC-0005 S8bb: PCRE's priority order (`pcre_select`).
      let pl = prioLangs(sp, pr, sp.entry != "endsWith",
                         sp.entry == "endsWith")
      if not pl.ok:
        return unmodelled(sp.entry & " depends on which match PCRE picks: " &
                          f.why & "; " & pl.why)
      res.heavy = true
      case sp.entry
      of "matchLen":
        res.i = ite(bad, mkInt(-24),
                    prioChosenLen(s, start, pl, fresh, res.defs, not bad))
      of "endsWith":
        res.b = prioEndsWith(s, pl)
      else:
        let q = leftmost(res)
        let first = start + q
        let ml = prioChosenLen(s, first, pl, fresh, res.defs,
                               (not bad) and occurs)
        res.i = ite(bad or not occurs, mkInt(0), first + ml - mkInt(1))
      return res
    case sp.entry
    of "matchLen":
      res.i = ite(bad, mkInt(-24), chosenLen(s, start, f, fresh, res.defs))
    of "endsWith":
      # The chosen match at `i` is the longest, so it reaches the end iff
      # `s[i..]` is in the body's language (`i < s.len`: non-empty).
      let bodyRe = rxToZ3(f.body)
      res.b =
        if f.bol: (lenS >= mkInt(1)) and matches(s, bodyRe)
        else: matches(s, concat(star(anyByte),
                                intersect(bodyRe, plus(anyByte))))
    else:
      let q = leftmost(res)
      let first = start + q
      let ml = chosenLen(s, first, f, fresh, res.defs)
      res.i = ite(bad or not occurs, mkInt(0), first + ml - mkInt(1))
  else:
    raiseAssert "lowerRegexEntry: entry `" & sp.entry & "`"
  if lazyU:
    # RFC-0005 S8bt: `pcre_exec`'s UTF errors, as `callError` reads them
    # (a bad offset first: its code is already in place).
    let invalid = (not bad) and not matches(s, utf8ValidRe())
    let inside = (not bad) and (start > mkInt(0)) and (start < lenS) and
                 inSet(toCode(at(s, start)), {'\x80'..'\xBF'})
    let err = invalid or inside
    case sp.entry
    of "find", "findBoundsFirst", "matchLen":
      res.i = ite(invalid, mkInt(pcreErrBadUtf8),
                  ite(inside, mkInt(pcreErrBadUtf8Offset), res.i))
    of "findBoundsFirstCap": res.i = ite(err, mkInt(-1), res.i)
    of "findBoundsLast": res.i = ite(err, mkInt(0), res.i)
    of "match": res.b = res.b or err
    else: res.b = res.b and not err
  res

# ---- RFC-0005 S8bb (item 6): `replace` by the priority run ----------------------

proc replaceRunZ3*(s, by: Z3String; t: RunTable; nl: NlConv;
                   fresh: FreshName): Z3String =
  ## RFC-0005 S8bb (item 6). Nim's `replace(s, re, by)` for any pattern the
  ## priority run reads (an alternation, an anchor, a pattern that matches
  ## empty), as two recursive functions over the subject's suffixes:
  ##   * `run(u, st)`: the rest of `u` after PCRE's chosen match for the
  ##     Pike run in state `st` at `u`'s start, or the marker (code 256,
  ##     outside every byte) when there is none -- the match ends at the
  ##     last position where a thread reached `Match`
  ##     (`pcre_select.chosenEnd`), stepped by the table `t`
  ##     (`pcre_select.runTable`);
  ##   * `rep(u, flags, fuel)`: the output from search position `u`
  ##     (flags: NOTEMPTY_ATSTART there, and whether it is subject position
  ##     0). A match at `u`'s start emits `by`; an empty one (the rest is
  ##     `u`) retries at the same position under NOTEMPTY_ATSTART, a
  ##     non-empty one resumes at the rest, and Nim's loop stops once a
  ##     match reaches the end (the rest is empty). No match keeps `u[0]`
  ##     and searches on from the next byte (PCRE's bumpalong,
  ##     NOTEMPTY_ATSTART at the start offset only). An empty receiver is
  ##     returned as is (Nim's loop never runs).
  ## Every recursive call names its state by a numeral, so Z3 instantiates
  ## the body at that state alone, and every argument is a suffix of `s`
  ## (never a value), which keeps the rewriter from unfolding a call
  ## eagerly. Measured on Z3 5.1 against the alternatives
  ## (`tests/tprobe_s8bb_rep.nim`, scratch): a state chosen by an `ite`
  ## term ran out of the resource limit on "ab" / `x*`; an integer
  ## position argument made the rewriter unfold without end; a match end
  ## returned as an offset (the rest a `substr` at it, or dropped one byte
  ## per call) left `len(s) == 2 and replace(s, re"a|ab", "x") == "x"`
  ## undecided under the byte-range constraint of a free string (ADR-0006),
  ## which the rest-as-suffix form refutes in 2.5 s.
  ## The `fuel` argument is load-bearing, not a cut: `rep`'s argument is
  ## `run`'s result, which Z3 cannot see is shorter than `u`, so without a
  ## decreasing bound it unfolded `rep(run(run(...)))` without end and
  ## without spending its resource limit (`len(s) == 1 and
  ## s.replace(re"$", "-") == "q-"` ran past 1000 s under a 20M `rlimit`,
  ## on Z3 5.1 and 4.13.4: 96k steps counted in 15 s). With it the same
  ## query is SAT in 0.3 s and every unfolding is bounded by `len(s)`.
  ## Pinned against `std/re` (`tests/tsymex_rfc0005_s8bb_replace.nim`).
  let ctx = s.ctx
  let empty = mkString("")
  let mark = findMarker()
  let nlSet = nlBytes(nl)
  let pair = nlPair(nl)
  # RFC-0005 S8bi: `run` carries fuel too (`len(u) + 1` at each call from
  # `rep`, one less per unfolding; each unfolding drops a byte, so a real
  # run never exhausts it), so no unfolding of it is unbounded whatever Z3
  # makes of `tl`.
  let run = defineRecFun[Z3String, Z3Int, Z3Int, Z3String](ctx,
    fresh("__regexRun"),
    proc (self: Z3FuncDecl[(Z3String, Z3Int, Z3Int), Z3String]; u: Z3String;
          st, fuel: Z3Int): Z3String =
      let f1 = fuel - mkInt(1)
      let lenU = len(u)
      let atEnd = lenU == mkInt(0)
      let b = toCode(at(u, mkInt(0)))
      let lf = b == mkInt(10)
      var nll = (lenU == mkInt(1)) and inSet(b, nlSet)
      if pair:
        nll = nll or ((lenU == mkInt(2)) and (b == mkInt(13)) and
                      (toCode(at(u, mkInt(1))) == mkInt(10)))
      let tl = substr(u, mkInt(1), lenU - mkInt(1))
      proc call(tgt: int32): Z3String =
        (if tgt < 0: mark else: self(tl, mkInt(int(tgt)), f1))
      proc row(r: array[256, int32]): Z3String =
        # The byte partition by target, the largest part the default.
        var parts = initTable[int32, set[char]]()
        for x in 0 .. 255:
          parts.mgetOrPut(r[x], {}).incl char(x)
        var dflt = r[0]
        var best = -1
        for tgt, cs in parts:
          if card(cs) > best:
            best = card(cs)
            dflt = tgt
        result = call(dflt)
        for tgt, cs in parts:
          if tgt != dflt:
            result = ite(inSet(b, cs), call(tgt), result)
      proc byLf(a: array[2, bool]): Z3Bool =
        if a[0] == a[1]: mkBool(a[0])
        else: ite(lf, mkBool(a[1]), mkBool(a[0]))
      result = mark
      for k in countdown(t.matched.high, 0):
        let m = t.matched[k]
        let mk = ite(atEnd, mkBool(m[rcEnd][0]),
                     (if m[rcNll] == m[rcOther]: byLf(m[rcOther])
                      else: ite(nll, byLf(m[rcNll]), byLf(m[rcOther]))))
        let nx = t.next[k]
        let later =
          if nx[rcNll] == nx[rcOther]: row(nx[rcOther])
          else: ite(nll, row(nx[rcNll]), row(nx[rcOther]))
        let here = ite(mk, u, mark)
        let rk = ite(atEnd, here, ite(later != mark, later, here))
        result = ite(st == mkInt(k), rk, result)
      result = ite(fuel <= mkInt(0), mark, result))
  # `rep(u, flags, fuel)`: flags 1 = NOTEMPTY_ATSTART, 2 = subject
  # position 0 (numerals at every call). `fuel` counts the calls left: each
  # call drops at least one byte or is the one NOTEMPTY_ATSTART retry at
  # its position, so `2 * len(s) + 2` never runs out on a real run.
  let rep = defineRecFun[Z3String, Z3Int, Z3Int, Z3String](ctx,
    fresh("__regexReplaceRun"),
    proc (self: Z3FuncDecl[(Z3String, Z3Int, Z3Int), Z3String];
          u: Z3String; flags, fuel: Z3Int): Z3String =
      let lenU = len(u)
      let ne = (flags == mkInt(1)) or (flags == mkInt(3))
      let st0 = flags >= mkInt(2)
      proc start(bol: int): Z3String =
        ite(ne, run(u, mkInt(t.start[bol][1]), lenU + mkInt(1)),
            run(u, mkInt(t.start[bol][0]), lenU + mkInt(1)))
      let r = (if t.start[1] == t.start[0]: start(0)
               else: ite(st0, start(1), start(0)))
      let f1 = fuel - mkInt(1)
      ite(fuel <= mkInt(0), empty,
          ite(r != mark,
              concat(by, ite(len(r) == mkInt(0), empty,
                             ite(len(r) == lenU,
                                 self(u, flags + mkInt(1), f1),
                                 self(r, mkInt(0), f1)))),
              ite(lenU == mkInt(0), empty,
                  concat(at(u, mkInt(0)),
                         self(substr(u, mkInt(1), lenU - mkInt(1)),
                              mkInt(0), f1))))))
  ite(len(s) == mkInt(0), empty,
      rep(s, mkInt(2), mkInt(2) * len(s) + mkInt(2)))

# ---- RFC-0005 S8bj: `replace` by the agenda's step table ---------------------

proc codeStr(c: int): Z3String = simplifyBounded(fromCode(mkInt(c)))

proc replaceStepZ3*(s, by: Z3String; n: Nfa; t: StepTable;
                    fresh: FreshName): Z3String =
  ## RFC-0005 S8bj. Nim's `replace(s, re, by)` for every pattern the S8bb
  ## run does not read (a verb, a `(?m)` anchor, UTF mode, an observable
  ## CRLF start skip): `replaceRunZ3`'s two recursive functions over the
  ## subject's suffixes, generalized.
  ##   * `run(u, st)`: the outcome of the attempt (`pcre_select.stepTable`)
  ##     in state `st` at `u`'s start: the rest after its match; code 256
  ##     (no match: bump along); code 257 (`(*COMMIT)`); code 258 then the
  ##     rest at a `(*SKIP)` landing. A match or landing recorded at an
  ##     earlier position (a register of `st`) is returned as the one
  ##     character `300 + 2 * register + skip` and resolved by the call
  ##     that recorded it (where the position is its own `u`): the
  ##     registers never become arguments.
  ##   * `rep(u, mode, fuel)`: the output from `u`, `mode` the numeral of
  ##     the search cursor (at the call's start offset, with or without
  ##     NOTEMPTY_ATSTART; scanning; just bumped or landed, where the CRLF
  ##     skip applies; inside a UTF-8 character) and the class of the byte
  ##     before `u` (`pcre_select.PrevClass`). It follows pcre_exec.c's
  ##     loop: the start-of-match scan, the attempt, the bump by one
  ##     character, the SKIP's jump, the COMMIT's end; on a miss the rest
  ##     is kept (std/re's loop ends), after a match it emits `by` and calls
  ##     PCRE again from the match's end.
  ## An invalid UTF-8 subject is returned as is (every call is an error).
  ## Pinned against `std/re` (`tests/tsymex_rfc0005_s8bj_replace.nim`).
  ## RFC-0005 S8bt: an attempt that leaves pcre_exec.c's `ignore_skip_arg`
  ## set for the next one (`Leaf.ign`, `ig > 0`) returns code `260 + ig`
  ## for a bump, `270 + ig` for the SKIP mark, `320 + 8 * register + ig`
  ## for a SKIP landing at a register; the next attempt starts in that
  ## value's start state (`mode` carries it).
  let ctx = s.ctx
  let empty = mkString("")
  let commit = codeStr(257)
  let nlSet = nlBytesOf(n)
  let pair = nlPair(n.nl)
  let ua = uAny(n)
  let igns = t.igns
  proc bumpOf(ig: int8): Z3String =
    codeStr(if ig == 0: 256 else: 260 + int(ig))
  proc skipMarkOf(ig: int8): Z3String =
    codeStr(if ig == 0: 258 else: 270 + int(ig))
  let bump = bumpOf(0)
  proc refStr(reg: int; skip: bool; ig = 0'i8): Z3String =
    if skip and ig != 0: codeStr(320 + 8 * reg + int(ig))
    else: codeStr(300 + 2 * reg + ord(skip))
  # RFC-0005 batch 5 (S8bi's fuel on S8bj's `run`): `fuel` is `len(u) + 1`
  # at each call from `rep`, one less per unfolding; each unfolding drops a
  # byte, so a real run never exhausts it, and no unfolding is unbounded
  # whatever Z3 makes of `tl`.
  let run = defineRecFun[Z3String, Z3Int, Z3Int, Z3String](ctx,
    fresh("__regexStep"),
    proc (self: Z3FuncDecl[(Z3String, Z3Int, Z3Int), Z3String]; u: Z3String;
          st, fuel: Z3Int): Z3String =
      let f1 = fuel - mkInt(1)
      let lenU = len(u)
      let atEnd = lenU == mkInt(0)
      let b = toCode(at(u, mkInt(0)))
      var nll = (lenU == mkInt(1)) and inSet(b, nlSet)
      if pair:
        nll = nll or ((lenU == mkInt(2)) and (b == mkInt(13)) and
                      (toCode(at(u, mkInt(1))) == mkInt(10)))
      # RFC-0005 S8bt: under `uAny`, a multi-byte newline starts here:
      # final (`nll`), or with more after it (`nlsU`).
      var nlsU = mkBool(false)
      if ua:
        let b1 = toCode(at(u, mkInt(1)))
        let b2 = toCode(at(u, mkInt(2)))
        let nel = (b == mkInt(0xC2)) and (b1 == mkInt(0x85))
        let lsps = (b == mkInt(0xE2)) and (b1 == mkInt(0x80)) and
                   inSet(b2, {'\xA8', '\xA9'})
        nll = nll or (nel and (lenU == mkInt(2))) or (lsps and (lenU == mkInt(3)))
        nlsU = (nel and (lenU > mkInt(2))) or (lsps and (lenU > mkInt(3)))
      let tl = substr(u, mkInt(1), lenU - mkInt(1))
      proc leafVal(lf: Leaf): Z3String =
        case lf.kind
        of lfBump: result = bumpOf(lf.ign)
        of lfCommit: result = commit
        of lfMatch: result = (if lf.reg < 0: u else: refStr(lf.reg, false))
        of lfSkip:
          result = (if lf.reg < 0: concat(skipMarkOf(lf.ign), u)
                    else: refStr(lf.reg, true, lf.ign))
        of lfNext:
          let later = self(tl, mkInt(int(lf.next)), f1)
          result = later
          for i in countdown(lf.regMap.high, 0):
            let m = lf.regMap[i]
            var vs = @[(false, 0'i8)]
            for ig in igns: vs.add (true, ig)
            for (skip, ig) in vs:
              let here =
                if m >= 0: refStr(m, skip, ig)
                elif skip: concat(skipMarkOf(ig), u)
                else: u
              result = ite(later == refStr(i, skip, ig), here, result)
      proc row(leaves: seq[Leaf]): Z3String =
        # The bytes grouped by leaf, the largest group the default.
        var groups: seq[(Leaf, set[char])]
        for x in 0 .. 255:
          var found = false
          for g in groups.mitems:
            if g[0] == leaves[x]:
              g[1].incl char(x)
              found = true
              break
          if not found: groups.add (leaves[x], {char(x)})
        var dflt = 0
        for gi, g in groups:
          if card(g[1]) > card(groups[dflt][1]): dflt = gi
        result = leafVal(groups[dflt][0])
        for gi, g in groups:
          if gi != dflt:
            result = ite(inSet(b, g[1]), leafVal(g[0]), result)
      result = bump
      for k in countdown(t.rows.high, 0):
        let r = t.rows[k]
        var nllLeaves = r.nll
        for x in 0 .. 255:
          if char(x) notin nlSet and not (pair and x == 13) and
             not (ua and x in [0xC2, 0xE2]):
            nllLeaves[x] = r.other[x]
        var rest = row(r.other)
        if ua and r.nlsU != r.other: rest = ite(nlsU, row(r.nlsU), rest)
        let body = ite(atEnd, leafVal(r.atEnd),
                       (if nllLeaves == r.other: rest
                        else: ite(nll, row(nllLeaves), rest)))
        result = ite(st == mkInt(k), body, result)
      result = ite(fuel <= mkInt(0), bump, result))
  # The modes: cursor * 16 + the class before `u`. RFC-0005 S8bt: under the
  # JIT's prefix scan, `cuScan + 2 + p` (p >= 1) passes `p` more positions
  # before the scan visits one (a skip-table jump).
  const cuS0 = 0
  const cuS0ne = 1
  const cuScan = 2
  const cuLanded = 3
  const cuMid = 4
  proc cuPass(p: int): int = (if p == 0: cuScan else: 4 + p)
  let anchored = n.anchoredPat
  let jitOn = jitScanObservable(n) and not anchored
  let j = n.jit
  var pcs = (if n.needPc: @[pcStart, pcOther, pcLF, pcCRLF, pcCR, pcNl]
             else: @[pcStart, pcOther])
  if n.needPc and ua: pcs.add [pcU1, pcU2, pcU3]
  proc modeNum(cur: int; pc: PrevClass; ig = 0'i8): Z3Int =
    # RFC-0005 S8bt: plus 1000 * the next attempt's `ignore_skip_arg`.
    mkInt(1000 * int(ig) + cur * 16 + ord(pc))
  let rep = defineRecFun[Z3String, Z3Int, Z3Int, Z3String](ctx,
    fresh("__regexStepReplace"),
    proc (self: Z3FuncDecl[(Z3String, Z3Int, Z3Int), Z3String];
          u: Z3String; mode, fuel: Z3Int): Z3String =
      let lenU = len(u)
      let b = toCode(at(u, mkInt(0)))
      let tl = substr(u, mkInt(1), lenU - mkInt(1))
      let f1 = fuel - mkInt(1)
      proc next(c: char; pc: PrevClass): PrevClass =
        (if n.needPc: nextClass(c, pc, ua) else: pcOther)
      proc callAfter(v: Z3String; cur: int; pcOf: proc (c: char): PrevClass;
                     lastByte: Z3Int; ig = 0'i8): Z3String =
        # `self(v, cur, class)`, the class read off the byte before `v`
        # (`lastByte`) as numerals.
        var byClass: seq[(PrevClass, set[char])]
        for x in 0 .. 255:
          let c = pcOf(char(x))
          var found = false
          for g in byClass.mitems:
            if g[0] == c:
              g[1].incl char(x)
              found = true
          if not found: byClass.add (c, {char(x)})
        result = self(v, modeNum(cur, byClass[0][0], ig), f1)
        for gi in 1 ..< byClass.len:
          result = ite(inSet(lastByte, byClass[gi][1]),
                       self(v, modeNum(cur, byClass[gi][0], ig), f1), result)
      proc step(cur: int; pc: PrevClass; ig = 0'i8): Z3String =
        # Keep `u[0]`, go on from the next byte.
        concat(at(u, mkInt(0)),
               callAfter(tl, cur, proc (c: char): PrevClass = next(c, pc), b,
                         ig))
      proc restAt(v: Z3String; cur: int; pc: PrevClass;
                  ig = 0'i8): Z3String =
        # Go on from the suffix `v` of `u` (shorter than `u`).
        let d = lenU - len(v)
        let b1 = toCode(at(u, d - mkInt(1)))
        if not n.needPc:
          return self(v, modeNum(cur, pcOther, ig), f1)
        # The class before `v`: its last byte, and a CR before an LF.
        let prevCR = ite(d >= mkInt(2), toCode(at(u, d - mkInt(2))) == mkInt(13),
                         mkBool(pc == pcCR))
        var res = ite(b1 == mkInt(10),
            ite(prevCR, self(v, modeNum(cur, pcCRLF, ig), f1),
                self(v, modeNum(cur, pcLF, ig), f1)),
            callAfter(v, cur, proc (c: char): PrevClass = next(c, pcOther), b1,
                      ig))
        if ua:
          # RFC-0005 S8bt: the multi-byte newlines' bytes read the one or
          # two before (from `pc` where they precede `u`).
          let b2 = toCode(at(u, d - mkInt(2)))
          let b3 = toCode(at(u, d - mkInt(3)))
          let afterC2 = ite(d >= mkInt(2), b2 == mkInt(0xC2), mkBool(pc == pcU1))
          let afterE2 = ite(d >= mkInt(2), b2 == mkInt(0xE2), mkBool(pc == pcU2))
          let afterE280 = ite(d >= mkInt(3),
                              (b2 == mkInt(0x80)) and (b3 == mkInt(0xE2)),
                              ite(d == mkInt(2),
                                  (b2 == mkInt(0x80)) and mkBool(pc == pcU2),
                                  mkBool(pc == pcU3)))
          let nlHere = self(v, modeNum(cur, pcNl, ig), f1)
          res = ite((b1 == mkInt(0x85)) and afterC2, nlHere,
                ite(inSet(b1, {'\xA8', '\xA9'}) and afterE280, nlHere,
                ite((b1 == mkInt(0x80)) and afterE2,
                    self(v, modeNum(cur, pcU3, ig), f1), res)))
        res
      proc attempt(pc: PrevClass; ne, elig: bool; ig = 0'i8): Z3String =
        let st = t.start[(canonPc0(n, pc), ne, elig, ig)]
        let r = run(u, mkInt(st), lenU + mkInt(1))
        let lenR = len(r)
        let head = substr(r, mkInt(0), mkInt(1))
        let landing = substr(r, mkInt(1), lenR - mkInt(1))
        proc bumped(ig1: int8): Z3String =
          if anchored: u
          elif n.utf and n.engine == peJit837:
            # RFC-0005 S8bt: the JIT bumps one byte from a continuation
            # byte (its scan can stop there).
            ite(lenU == mkInt(0), empty,
                ite(b >= mkInt(0xC0), step(cuMid, pc), step(cuLanded, pc)))
          else: ite(lenU == mkInt(0), empty,
                    step((if n.utf: cuMid else: cuLanded), pc, ig1))
        # RFC-0005 S8bt: the JIT resumes at a landing with its scan (no
        # CRLF start skip).
        let landCur = (if n.engine == peJit837: cuScan else: cuLanded)
        proc skipped(ig1: int8): Z3String =
          # A jump past the start keeps `ignore_skip_arg`; one that does
          # not is a bump, which resets it.
          if anchored: u
          else: ite(len(landing) < lenU,
                    concat(substr(u, mkInt(0), lenU - len(landing)),
                           restAt(landing, landCur, pc, ig1)),
                    bumped(0))
        let matched = concat(by, ite(lenR == mkInt(0), empty,
          ite(lenR == lenU, self(u, modeNum(cuS0ne, pc), f1),
              restAt(r, cuS0, pc))))
        result = matched
        for ig1 in igns:
          result = ite((lenR >= mkInt(1)) and (head == skipMarkOf(ig1)),
                       skipped(ig1), result)
        result = ite(r == commit, u, result)
        for ig1 in igns:
          result = ite(r == bumpOf(ig1), bumped(ig1), result)
      proc created(pc: PrevClass; atS0: bool): Z3Bool =
        # The start-of-match scan stops here.
        if anchored: return mkBool(true)
        case n.filter
        of fkNone: mkBool(true)
        of fkFirst, fkBits:
          (lenU == mkInt(0)) or inSet(b, n.filterBytes)
        of fkStartline:
          if atS0: mkBool(true)
          elif not wasNl(n.nl, pc): lenU == mkInt(0)
          elif pc == pcCR and n.nl in {nlANY, nlANYCRLF}:
            (lenU == mkInt(0)) or (b != mkInt(10))
          else: mkBool(true)
      proc jitScanHere(go: Z3String; pc: PrevClass): Z3String =
        # RFC-0005 S8bt: the JIT's prefix scan visits this position: it
        # gives up (an attempt here) when at most `max - 1` bytes remain;
        # else the range byte's skip moves on, then the offsets decide.
        proc byteAt(k: int): Z3Int = toCode(at(u, mkInt(k)))
        var miss = step(cuScan, pc)
        var hit = go
        for k in countdown(j.offs.high, 0):
          var cs: set[char]
          for x in 0 .. 255:
            if (uint32(x) or j.cmp[k][1]) == j.cmp[k][0]: cs.incl char(x)
          hit = ite(inSet(byteAt(j.offs[k]), cs), hit, miss)
        var visit = hit
        if j.rangeRight >= 0:
          for t in 1 .. j.rangeLen:
            var cs: set[char]
            for x in 0 .. 255:
              if j.table[x] == t: cs.incl char(x)
            if cs.card == 0: continue
            visit = ite(inSet(byteAt(j.rangeRight), cs),
                        step(cuPass(t - 1), pc), visit)
        ite(lenU <= mkInt(j.max - 1), go, visit)
      proc body(cur: int; pc: PrevClass; ig = 0'i8): Z3String =
        # RFC-0005 S8bt: `ig` the next attempt's `ignore_skip_arg`; the
        # start-of-match scan and the CRLF start skip keep it.
        if cur > cuMid:
          # Passing a position the JIT's scan jumped over.
          return ite(lenU == mkInt(0), empty, step(cuPass(cur - 5), pc))
        case cur
        of cuMid:
          ite((lenU > mkInt(0)) and inSet(b, {'\x80'..'\xBF'}),
              step(cuMid, pc, ig), body(cuLanded, pc, ig))
        of cuLanded:
          if n.skipActive and pc == pcCR:
            ite((lenU > mkInt(0)) and (b == mkInt(10)), step(cuScan, pc, ig),
                body(cuScan, pc, ig))
          else: body(cuScan, pc, ig)
        of cuScan:
          let elig = n.hasNeverSkip and n.skipActive and pc == pcCR
          let go =
            if elig:
              ite((lenU > mkInt(0)) and (b == mkInt(10)),
                  attempt(pc, false, true, ig), attempt(pc, false, false, ig))
            else: attempt(pc, false, false, ig)
          if jitOn: jitScanHere(go, pc)
          else:
            ite(created(pc, false), go,
                ite(lenU == mkInt(0), empty, step(cuScan, pc, ig)))
        else:
          let go = attempt(pc, cur == cuS0ne, false)
          if jitOn: jitScanHere(go, pc)
          else:
            ite(created(pc, true), go,
                ite(lenU == mkInt(0), empty, step(cuScan, pc)))
      result = empty
      var curs = @[cuS0, cuS0ne, cuScan, cuLanded, cuMid]
      if jitOn:
        for p in 1 ..< j.rangeLen: curs.add cuPass(p)
      for ig in igns:
        for cur in curs:
          if anchored and cur >= cuScan: continue
          if cur == cuMid and not n.utf: continue
          if ig != 0 and cur in {cuS0, cuS0ne}: continue
          for pc in pcs:
            if pc == pcStart and cur >= cuScan: continue
            result = ite(mode == modeNum(cur, pc, ig), body(cur, pc, ig),
                         result)
      result = ite(fuel <= mkInt(0), empty, result))
  result = ite(len(s) == mkInt(0), empty,
               rep(s, modeNum(cuS0, pcStart), mkInt(2) * len(s) + mkInt(2)))
  if n.utf: result = ite(matches(s, utf8ValidRe()), result, s)

# ---- RFC-0005 S8bj (item 5), S8bt (item 7): facts of a `replace` value -------

proc replaceLemmas*(s, by, r: Z3String; f: ReplaceFacts;
                    fresh: FreshName): seq[Z3Bool] =
  ## RFC-0005 S8bj, S8bt. Facts of `r = replace(s, re, by)`, true of every
  ## receiver; Z3's unfolding of the exact recursive term does not reach
  ## them (S8bb's Q2, Q7, Q8 stayed `unknown`). Nim's loop writes `s` as
  ## `g0 m1 g1 .. mk gk` (the matches `mi`, left to right and disjoint) and
  ## `r` as `g0 by g1 .. by gk`; `f` bounds the matches
  ## (`pcre_select.replaceFacts`):
  ##   * the lengths: `k` matches removing `c` bytes, `len(r) = len(s) - c
  ##     + kb` with `kb = k * len(by)`, `k * mn <= c <= k * mx`, `c <=
  ##     len(s)`, and at most `2 * len(s) + 1` matches when one can be
  ##     empty (at most one empty match per position, `len(s) + 1` of them,
  ##     and a non-empty one per byte). RFC-0005 S8bt: for a `by` of
  ##     unknown length `kb` is a fresh Int with the product's linear
  ##     consequences (S8bj stated the relation for a numeral only);
  ##   * RFC-0005 S8bt: no match (`k == 0`) leaves `r == s`, and when no
  ##     match is empty one starts at a byte of `first`, so `k >= 1` needs
  ##     such a byte in `s`;
  ##   * the image: every `sure` byte of `s` is inside a match, so a byte of
  ##     `r` outside `by` is not sure: `r in ([^sure] | by)*` for a literal
  ##     `by`; and per sure byte `b`, `contains(r, b)` only when
  ##     `contains(by, b)` -- for any `by` (RFC-0005 S8bt; S8bj: a one-set
  ##     pattern, a literal `by` and at most 16 plain ASCII bytes). The
  ##     byte is a one-character term (`fromCode`), so any byte is stated.
  ##     Z3 4.13.4 does not derive `not contains(r, "ff")` from the
  ##     membership alone (S8bj's first Windows run), hence both forms.
  let k = mkIntVar(fresh("__regexReplaceK"))
  let c = mkIntVar(fresh("__regexReplaceC"))
  let kb = mkIntVar(fresh("__regexReplaceKB"))
  result.add (k >= mkInt(0)) and (c >= mkInt(0)) and (c <= len(s)) and
             (len(r) == len(s) - c + kb)
  result.add c >= k * mkInt(f.mn)
  if f.mx >= 0: result.add c <= k * mkInt(f.mx)
  if f.mn == 0: result.add k <= mkInt(2) * len(s) + mkInt(1)
  let lenBy = simplifyBounded(len(by))
  if isNumeralAst(lenBy.ctx, lenBy.raw):
    result.add kb == k * mkInt(parseInt(getNumeralString(lenBy)))
  else:
    result.add (kb >= mkInt(0)) and
               implies(len(by) == mkInt(0), kb == mkInt(0)) and
               implies(k == mkInt(0), kb == mkInt(0)) and
               implies(len(by) >= mkInt(1), kb >= k) and
               implies(k >= mkInt(1), kb >= len(by))
  # No match leaves the receiver as it is; a match (never empty when
  # `mn >= 1`) starts at a byte of `first`.
  result.add implies(k == mkInt(0), r == s)
  if f.mn >= 1 and f.first.card < 256:
    # As `contains` facts for a small set (Z3 relates them to the query's
    # own `contains` at once; it did not reach the membership's conflict
    # under `recFactsRLimit`), else as a membership.
    if f.first.card <= 32:
      var some: seq[Z3Bool]
      for b in f.first: some.add contains(s, codeStr(ord(b)))
      result.add implies(k >= mkInt(1), orAll(some))
    else:
      let anyB = star(byteSetRe(pcreAnyByte))
      result.add implies(k >= mkInt(1),
                         matches(s, concat(@[anyB, byteSetRe(f.first), anyB])))
  ##   * RFC-0005 S8cf (item 11): the two-byte form (`pairs`) for a literal,
  ##     non-empty `by`: its bytes cannot put the two next to each other. In
  ##     UTF mode both forms hold of a valid `s`.
  if f.sure.card == 0 and f.pairs.len == 0: return
  template holds(b: Z3Bool): Z3Bool =
    (if f.utf: implies(matches(s, utf8ValidRe()), b) else: b)
  let byS = simplifyBounded(by)
  let literal = Z3_is_string(byS.ctx.raw, byS.raw)
  if literal:
    if f.sure.card > 0:
      result.add holds(matches(r, star(union(byteSetRe(pcreAnyByte - f.sure),
                                             mkRegex(byS)))))
    let byCodes = getStringContents(byS)
    for b in f.sure:
      if ord(b) notin byCodes:
        result.add holds(not contains(r, codeStr(ord(b))))
    if byCodes.len > 0:
      for (x, y) in f.pairs:
        if byCodes[^1] == ord(x) or byCodes[0] == ord(y): continue
        var inBy = false
        for i in 0 ..< byCodes.high:
          if byCodes[i] == ord(x) and byCodes[i + 1] == ord(y): inBy = true
        if not inBy:
          result.add holds(not contains(r, concat(@[codeStr(ord(x)),
                                                    codeStr(ord(y))])))
  else:
    for b in f.sure:
      let u = codeStr(ord(b))
      result.add holds(implies(contains(r, u), contains(by, u)))

# RFC-0016 S8ck-r (INF-04): this module's per-thread state goes back to
# default on `releaseSymexThreadState` (src/nelli/thread_state.nim), so
# a thread that exits leaks none of it. A threadvar added to this module
# is named here, or tsymex_0016_s8ckr_threadstate_audit fails.
import ../thread_state

proc releaseThreadState() {.nimcall, gcsafe, raises: [].} =
  releaseToDefault(pointNfas)

registerThreadStateRelease(releaseThreadState)
