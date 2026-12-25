## RFC-0016 0.10.0 review D3c-7: the string-lowering support leaf.
##
## The Z3 string machinery `runtime_strings.nim` (the Cluster S arm) and
## `runtime.nim` both read: `literalStringBytes`, `splitNeedle`, the
## `NotIn` forms and the index-split subsystem (`IndexSplit`, `lowerIndexSplit`,
## `indexSplitRoots` and the axioms they build). It is pure Z3 term building
## over strings and ints: it imports only `z3`, `./types` and `./z3check`
## (the sort-checked `ite` / `=` builders every raw site must use, RFC-0005
## S8m) and names no `runtime.nim` symbol.
##
## A threadvar added here that holds a Z3 term of the run's context MUST be
## reset in `resetStringSupport`, which `resetSymexRunState` calls: a value
## left over from the previous run holds a freed context.
import std/tables
import std/options
import std/sets
import std/algorithm
import std/strutils
import z3
import ./types
import ./z3check   ## RFC-0005 S8m: `checkedIte` / `checkedEq`

proc literalStringBytes*(z: Z3String): tuple[ok: bool, s: string] =
  ## RFC-0005 S8cf. `z`'s bytes when it folds to a literal.
  let v = simplify(z)
  if not Z3_is_string(v.ctx.raw, v.raw): return
  for cp in getStringContents(v):
    if cp notin 0 .. 255: return
    result.s.add char(cp)
  result.ok = true

type IndexSplit* = object
  ## RFC-0005 S8ag. One `str.indexof(s, c, start)`, lowered (`iekStrFind`)
  ## to the fresh Int `ix` and the split `s = pre ++ x ++ c ++ post`
  ## (`indexSplitAxioms`). S8ag split a one-character literal needle only;
  ## RFC-0005 S8au splits every needle: a literal of any length, a
  ## computed (symbolic) one, and `seq.last_indexof(s, c)` (`rfind`,
  ## `last`: the split `s = pre ++ c ++ post`, `x` and `start` unused).
  ix*: Z3Int
  s*, c*: Z3String
  start*: Z3Int
  pre*, x*, post*: Z3String
  last*: bool
    ## RFC-0005 S8au: `ix` stands for `seq.last_indexof(s, c)` (`rfind`),
    ## not `str.indexof(s, c, start)`.
  found*, notFound*: Z3Bool
  built*: bool
    ## RFC-0005 S8ba: the split's axioms (`indexSplitAxioms`), built once,
    ## by the first query that reaches the split (`indexSplitRoots`).

var indexSplits* {.threadvar.}: seq[IndexSplit]
  ## RFC-0005 S8ag. Every split lowered in the running walk, in lowering
  ## order. Its axioms are not a pool asserted everywhere (as
  ## `stripDecompConds` is): `indexSplitRoots` adds the ones a query
  ## reaches, with the chain facts between them. Reset at `runSymexImpl`
  ## entry.

var indexSplitOf {.threadvar.}: tuple[ctx: Z3Context, ids: Table[int, int]]
  ## RFC-0005 S8ag. `ix`'s AST id -> its index in `indexSplits`, valid only
  ## in `ctx` (an AST id means nothing in another context).

var indexSplitCounter* {.threadvar.}: int
  ## RFC-0005 S8ag. Per-run unique-name counter for the splits' fresh
  ## constants (the `stripSynthCounter` precedent: two occurrences must not
  ## share a constant). Reset at `runSymexImpl` entry.

proc splitNeedle*(needle: Z3String): Z3String =
  ## RFC-0005 S8au. The needle a split is built over: the literal `needle`
  ## folds to (a char needle's `str.from_code(bv2nat(#x3a))` is ":"), or
  ## `needle` itself when it is computed. Folding keeps a literal's
  ## axioms in the literal forms (`NotIn`) Z3 decides fastest.
  let ctx = needle.ctx
  let f = ctx.checkErr Z3_simplify(ctx.raw, needle.raw)
  if Z3_is_string(ctx.raw, f): wrap[Z3String](ctx, f) else: needle

proc literalLen*(c: Z3String): int =
  ## RFC-0005 S8au. The length of `c` when it is a string literal, else -1.
  if Z3_is_string(c.ctx.raw, c.raw): int(Z3_get_string_length(c.ctx.raw, c.raw))
  else: -1

type NotInForm* = enum
  ## RFC-0005 S8au. How a split states "`c` occurs nowhere in `t`" for a
  ## literal needle `c`. The two are the same predicate; Z3 costs them
  ## differently, and the two Z3 versions nelli runs on disagree on which
  ## is cheaper (`notInFormFor`).
  nfRegex        ## `t in (allchar & ~c)*` (one character), else
                 ## `t in ~(all* ++ c ++ all*)`
  nfNotContains  ## `not str.contains(t, c)`

var notInFormOverride* {.threadvar.}: Option[NotInForm]
  ## RFC-0005 S8au. Test hook: when set, every literal split takes this
  ## form instead of `notInFormFor`'s per-version choice, so a suite can
  ## measure or differential-check either form on either Z3.

proc notInFormFor*(major, minor: int): NotInForm =
  ## RFC-0005 S8au. The form of "`c` notin `t`" for a literal needle, per
  ## the linked Z3 (S8ag's finding: the regex is far cheaper on 5.1, and
  ## required for round-6 B1-3 there; 4.13.4, the symex-mingw leg's Z3,
  ## pays more for it on the deepest pair-loop hits). Measured in-process
  ## on N36 and s1c, both Z3 versions (the RFC's S8au note): 5.x keeps the
  ## regex; 4.x takes `not contains`.
  if major >= 5: nfRegex else: nfNotContains

var linkedNotInForm {.threadvar.}: Option[NotInForm]
  ## RFC-0005 S8au: `notInFormFor` of the linked Z3, read once per thread.

proc notInForm*(): NotInForm =
  ## RFC-0005 S8au. The form a literal split takes in this process.
  if notInFormOverride.isSome: return notInFormOverride.get
  if linkedNotInForm.isNone:
    let v = z3Version()
    linkedNotInForm = some(notInFormFor(int(v.major), int(v.minor)))
  linkedNotInForm.get

type NotIn* = object
  ## RFC-0005 S8au. "`c` occurs nowhere in `t`" for one needle `c`, with
  ## its regex (a literal `c` under `nfRegex`) built once, up front: the
  ## order a query's terms are created in moves Z3's cost (`checkCapped`),
  ## and S8ag's one-character split built its regex before the split's
  ## other terms. Keeping that order keeps S8ag's measured costs.
  c: Z3String
  re: Option[Z3Regex[Z3String]]

proc notInOf*(c: Z3String): NotIn =
  ## RFC-0005 S8au. `NotIn` for the needle `c`. A literal `c` takes
  ## `notInForm`'s form: under `nfRegex` a one-character `c` is `t in
  ## (allchar & ~c)*` (S8ag's form, unchanged) and a longer one `t in
  ## ~(all* ++ c ++ all*)`, each exactly the strings without `c` as a
  ## substring; under `nfNotContains`, and for a computed `c` (a regex
  ## needs a literal), `not str.contains(t, c)`.
  let ctx = c.ctx
  let n = literalLen(c)
  result.c = c
  if n >= 1 and notInForm() == nfRegex:
    if n == 1:
      result.re = some(star(intersect(mkRegexAllChar[Z3String](ctx),
                                      complement(mkRegex(ctx, c)))))
    else:
      let anyS = star(mkRegexAllChar[Z3String](ctx))
      result.re = some(complement(concat(anyS, mkRegex(ctx, c), anyS)))

proc holds*(ni: NotIn; t: Z3String): Z3Bool =
  ## RFC-0005 S8au. `ni.c` occurs nowhere in `t` (for a non-empty `ni.c`).
  if ni.re.isSome: matches(t, ni.re.get) else: not contains(t, ni.c)

proc foldLit(ctx: Z3Context; t: Z3String): Z3String =
  ## RFC-0005 S8au. `t` simplified when it folds to a literal (a slice of
  ## a literal needle), else `t`.
  let f = ctx.checkErr Z3_simplify(ctx.raw, t.raw)
  if Z3_is_string(ctx.raw, f): wrap[Z3String](ctx, f) else: t

proc matchChars(ctx: Z3Context; s: Z3String; ix: Z3Int; c: Z3String;
                n: int): Z3Bool =
  ## RFC-0005 S8au. `s[ix + k] == c[k]` for each `k < n`, as `str.at`
  ## terms (the form a byte read `s[i + 1]` lowers to), for a literal
  ## needle of `2 <= n <= maxMatchChars` characters, else `true`. Implied
  ## by the found arm's `s = pre ++ x ++ c ++ post` (or `pre ++ c ++ post`)
  ## with `ix = len(pre ++ x)`: a restatement, so exact. Z3 4.13.4 does not
  ## relate a read past the match's first character to that word equation
  ## (`s.find("\r\n") = i, i >= 0, s[i + 1] != '\n'` ran out at 20M units
  ## on it, either `c notin t` form), and decides it with these. A
  ## one-character needle takes none: S8ag's split is kept term for term.
  const maxMatchChars = 16
  if n < 2 or n > maxMatchChars: return mkBool(ctx, true)
  # Each `c[k]` is read by folding `str.at` of the literal (not
  # `Z3_get_string`, which spells an escaped byte as its escape text; see
  # `evalStrBytes`).
  result = mkBool(ctx, true)
  for k in 0 ..< n:
    let at = wrap[Z3String](ctx, ctx.checkErr Z3_mk_seq_at(ctx.raw, s.raw,
                                                (ix + mkInt(ctx, k)).raw))
    let ck = foldLit(ctx, wrap[Z3String](ctx, ctx.checkErr Z3_mk_seq_at(
                                ctx.raw, c.raw, mkInt(ctx, k).raw)))
    result = result and (at == ck)

proc indexSplitAxioms*(sp: IndexSplit):
    tuple[found, notFound: Z3Bool] =
  ## RFC-0005 S8ag. The two axioms that make `sp.ix` equal to Z3's
  ## `str.indexof(sp.s, sp.c, sp.start)`. For a one-character `sp.c`:
  ##   found:    ix = -1, or ix >= 0 and s = pre ++ x ++ c ++ post and
  ##             len(pre) = start and ix = start + len(x) and c notin x
  ##   notFound: ix = -1 implies start < 0, or start > len(s), or c notin
  ##             s[start ..]
  ## Equivalence (the RFC's S8ag note has it in full): when `c` occurs in
  ## `s` at or after a `start` in `0 .. len(s)`, its first such position
  ## `r` gives the unique `ix = r` (pre = s[0 ..< start], x = s[start ..<
  ## r], post = s[r + 1 ..]), and `notFound` rules out `ix = -1`; when it
  ## does not, the found arm needs a `c` at or after `start` and is
  ## impossible, so `ix = -1`, which `notFound` allows. So every `(s,
  ## start)` has a model, and in every model `ix` is `str.indexof`'s value
  ## (including `start = len(s)`: `s[start ..]` is "", so -1).
  ##
  ## RFC-0005 S8au: any needle. For `n = len(c) >= 1` the gap condition
  ## is `c notin x ++ c[0 ..< n - 1]`: an earlier occurrence starting in
  ## `x` ends at most `n - 2` past it, inside `x` and the match's first
  ## `n - 1` characters (for `n = 1`, S8ag's `c notin x`). Conversely the
  ## first occurrence `r` gives `x = s[start ..< r]`, and `x ++ c[0 ..< n
  ## - 1] = s[start ..< r + n - 1]` holds no occurrence, since one would
  ## start before `r`. An empty `c` is found at `start` exactly when `0
  ## <= start <= len(s)` (SMT-LIB, and Nim's `find`); a computed needle
  ## takes that arm when its length is 0 and the split otherwise.
  ##
  ## `last` (`seq.last_indexof(s, c)`, Nim's `rfind`, which agree, empty
  ## needle included: `len(s)`):
  ##   found:    ix = -1, or ix >= 0 and s = pre ++ c ++ post and
  ##             len(pre) = ix and c notin c[1 ..] ++ post
  ##   notFound: ix = -1 implies c notin s
  ## A later occurrence starts past `ix`, inside `s[ix + 1 ..] = c[1 ..]
  ## ++ post`; the last one `r` gives `pre = s[0 ..< r]`, `post = s[r + n
  ## ..]`, and `s[r + 1 ..]` holds none.
  # The terms are created in S8ag's order for its one-character needle
  # (`NotIn`), and the empty-needle ones only for a needle that may be
  # empty: Z3's cost follows what the context holds and in what order
  # (`checkCapped`). Unused or reordered terms moved round-6 B1-1's SAT
  # hit, an S8ag split query unchanged in text, from 0.37M units to 7.7M
  # (Z3 5.1).
  let ctx = sp.s.ctx
  let zero = mkInt(ctx, 0)
  let minusOne = mkInt(ctx, -1)
  let lenS = len(sp.s)
  let n = literalLen(sp.c)
  let absent = notInOf(sp.c)
  proc lenC(): Z3Int =
    if n >= 0: mkInt(ctx, n) else: len(sp.c)
  var found, notFound: Z3Bool
  if sp.last:
    let rest = if n == 1: sp.post
               else: concat(foldLit(ctx, substr(sp.c, mkInt(ctx, 1),
                                               lenC() - mkInt(ctx, 1))),
                            sp.post)
    found = (sp.ix >= zero) and
      (sp.s == concat(sp.pre, concat(sp.c, sp.post))) and
      (len(sp.pre) == sp.ix) and absent.holds(rest) and
      matchChars(ctx, sp.s, sp.ix, sp.c, n)
    found = (sp.ix == minusOne) or found
    notFound = implies(sp.ix == minusOne, absent.holds(sp.s))
    if n >= 1: return (found: found, notFound: notFound)
    let emptyIx = sp.ix == lenS
    if n == 0: return (found: emptyIx, notFound: mkBool(ctx, true))
    let isEmpty = lenC() == zero
    return (found: (isEmpty and emptyIx) or ((not isEmpty) and found),
            notFound: isEmpty or notFound)
  let gap = if n == 1: sp.x
            else: concat(sp.x, foldLit(ctx, substr(sp.c, zero,
                                                   lenC() - mkInt(ctx, 1))))
  found = (sp.ix >= zero) and
    (sp.s == concat(sp.pre, concat(sp.x, concat(sp.c, sp.post)))) and
    (len(sp.pre) == sp.start) and (sp.ix == sp.start + len(sp.x)) and
    absent.holds(gap)
  if n >= 2: found = found and matchChars(ctx, sp.s, sp.ix, sp.c, n)
  found = (sp.ix == minusOne) or found
  notFound = implies(sp.ix == minusOne,
    (sp.start < zero) or (sp.start > lenS) or
    absent.holds(substr(sp.s, sp.start, lenS - sp.start)))
  if n >= 1: return (found: found, notFound: notFound)
  let emptyIx = sp.ix == ite((zero <= sp.start) and (sp.start <= lenS),
                             sp.start, minusOne)
  if n == 0: return (found: emptyIx, notFound: mkBool(ctx, true))
  let isEmpty = lenC() == zero
  (found: (isEmpty and emptyIx) or ((not isEmpty) and found),
   notFound: isEmpty or notFound)

proc indexSplitChain*(a, b: IndexSplit): Z3Bool =
  ## RFC-0005 S8ag. The chain fact between two splits of one haystack: when
  ## both find their needle and `b` starts just past `a`'s match, `b`'s
  ## prefix is `a`'s prefix through the match, and `a`'s suffix is `b`'s
  ## gap, needle and suffix. Valid: both sides are the prefix (suffix) of
  ## `s` of the same length. A scan chain (`readCString`'s next key starts
  ## at `p + 1`) needs it to be found quickly: without it Z3 relates the
  ## two decompositions of `s` only through a word equation.
  ## RFC-0005 S8au: "just past the match" is `a.ix + len(a.c)` (1 for
  ## S8ag's one-character needle). A computed needle may be empty, whose
  ## found arm does not decompose `s`; the fact is then guarded by both
  ## needles being non-empty, where (F) gives each decomposition.
  let ctx = a.s.ctx
  let zero = mkInt(ctx, 0)
  let na = literalLen(a.c)
  let lenA = if na >= 0: mkInt(ctx, na) else: len(a.c)
  var premise = (a.ix >= zero) and (b.ix >= zero) and
                (b.start == a.ix + lenA)
  if na < 0: premise = premise and (lenA > zero)
  if literalLen(b.c) < 0: premise = premise and (len(b.c) > zero)
  implies(premise,
          (b.pre == concat(a.pre, concat(a.x, a.c))) and
          (a.post == concat(b.x, concat(b.c, b.post))))

proc indexSplitLastLink*(a, b: IndexSplit): Z3Bool =
  ## RFC-0005 S8au. The link between an `rfind` split `a` (`a.last`) and a
  ## `find` split `b` of the same haystack and needle: a found `b` is an
  ## occurrence, so the last one is at or after it (`b.ix >= 0` implies
  ## `a.ix >= b.ix`; with an empty needle `b.ix` is `b.start <= len(s) =
  ## a.ix`). Valid, by the two splits' axioms (pinned on random instances
  ## in `tsymex_rfc0005_s8au_remainder` (4)). Without it Z3 relates the
  ## two decompositions of `s` only through a word equation: `i =
  ## s.rfind("ab"); i >= 0 and s.find("ab", i + 1) >= 0` took 10M units
  ## (485 s wall under load) to refute, and is linear with it.
  implies(b.ix >= mkInt(a.s.ctx, 0), a.ix >= b.ix)

proc lowerIndexSplit*(s, c: Z3String; start: Z3Int; last = false): Z3Int =
  ## RFC-0005 S8ag. A fresh Int standing for `str.indexof(s, c, start)`
  ## (RFC-0005 S8au: or, `last`, for `seq.last_indexof(s, c)`; any needle,
  ## `splitNeedle`'d by the caller), registered for `indexSplitRoots`.
  let ctx = s.ctx
  # RFC-0005 S8bl (item 2): a ground haystack and start (a string pinned
  # by `symexAssume(s == "lit")`, scanned from a ground offset) fold to
  # their numeral -- Z3's rewriter evaluates `str.indexof` of literals. The
  # split's word equations over a literal took Z3 up to the whole
  # `seqQueryRLimit` to refute an infeasible loop exit (B6-1-red, B6-6).
  # The folded term is the one the split stands for: `seq.last_indexof`
  # for `last` (`rfind`, which takes no start). Folding `str.indexof` there
  # turned `s.rfind("")` into `0` for ANY `s` (Z3 rewrites an empty needle
  # from offset 0 to 0): a false `sxUnsat` on `s.rfind("") == 2` and a
  # false hit on `s.rfind("") != s.len` (batch 6).
  let term = if last: lastIndexOf(s, c) else: indexOf(s, c, start)
  let folded = ctx.checkErr Z3_simplify(ctx.raw, term.raw)
  if Z3_is_numeral_ast(ctx.raw, folded):
    return wrap[Z3Int](ctx, folded)
  inc indexSplitCounter
  let tag = "__s8ag_ix" & $indexSplitCounter
  let sp = IndexSplit(ix: mkIntVar(ctx, tag), s: s, c: c, start: start,
                      pre: mkStringVar(ctx, tag & "_pre"),
                      x: mkStringVar(ctx, tag & "_x"),
                      post: mkStringVar(ctx, tag & "_post"),
                      last: last)
  if indexSplitOf.ctx != ctx:
    indexSplitOf = (ctx: ctx, ids: initTable[int, int]())
  indexSplitOf.ids[astId(ctx, sp.ix.raw)] = indexSplits.len
  indexSplits.add sp
  sp.ix

proc registeredIndexSplit*(ctx: Z3Context; a: RawZ3Ast): int =
  ## RFC-0005 S8ag. The `indexSplits` index of the split whose `ix` is `a`
  ## in `ctx`, or -1.
  if indexSplitOf.ctx != ctx: return -1
  indexSplitOf.ids.getOrDefault(astId(ctx, a), -1)

proc indexSplitRoots*(ctx: Z3Context; base: openArray[Z3Bool]): seq[Z3Bool] =
  ## RFC-0005 S8ag. The axioms of every split `base` reaches -- its `ix`
  ## occurs in `base`, or in the haystack, needle or start of a split
  ## already reached -- and the chain facts (`indexSplitChain`) between
  ## reached splits of one haystack. A split not reached is left out: its
  ## axioms mention only its own fresh constants beside terms the reached
  ## ones fix, and every value of those has an extension satisfying them,
  ## so leaving them out prunes no model and adds none of the query's.
  ##
  ## RFC-0005 S8au: the chain facts are between CONSECUTIVE reached
  ## `str.indexof` splits of one haystack (in lowering order), not every
  ## ordered pair: `n - 1` facts for `n` splits, where S8ag asserted
  ## `n (n - 1)`. Each fact is valid (implied by the two splits' axioms),
  ## so asserting any subset of them is exact; consecutive is the subset a
  ## scan chain needs. A query holds the splits of one path (the ones its
  ## own terms reach), lowered in program order, and a chained scan's
  ## next split starts at its predecessor's match: the one lowered just
  ## before it on that haystack.
  if indexSplitOf.ctx != ctx or indexSplits.len == 0: return
  var reached: seq[int]
  var isReached: HashSet[int]
  var seen: HashSet[int]
  var stack: seq[RawZ3Ast]
  for r in base: stack.add r.raw
  while true:
    while stack.len > 0:
      let t = stack.pop()
      let id = astId(ctx, t)
      if id in seen: continue
      seen.incl id
      if Z3_get_ast_kind(ctx.raw, t) != Z3_APP_AST: continue
      let k = indexSplitOf.ids.getOrDefault(id, -1)
      if k >= 0 and k notin isReached:
        isReached.incl k
        reached.add k
      let app = Z3_to_app(ctx.raw, t)
      for i in 0 ..< int(Z3_get_app_num_args(ctx.raw, app)):
        stack.add Z3_get_app_arg(ctx.raw, app, cuint(i))
    # A reached split's haystack, needle and start may hold further
    # splits (RFC-0005 S8au: a computed needle may be another find's
    # slice).
    var grew = false
    for k in reached:
      for t in [indexSplits[k].s.raw, indexSplits[k].c.raw,
                indexSplits[k].start.raw]:
        if astId(ctx, t) notin seen:
          stack.add t
          grew = true
    if not grew: break
  reached.sort()
  # RFC-0005 S8ba: the order a split's terms reach the context is fixed
  # here, once. The first query that reaches a split builds its axioms,
  # every newly reached split in lowering order and each in
  # `indexSplitAxioms`' fixed term order, before any chain or link fact;
  # later queries reuse them (`built`) and create none of its terms again.
  # Built eagerly at lowering instead, the axioms of splits no query
  # reaches sit in the context too, and Z3's cost follows what the context
  # holds (`checkCapped`): measured on Z3 5.1, that cost 4.6x the target
  # units on `r6_n36_raise_degrade`, 5.3x on `s1c_verdict` and 11x on
  # `s8au_remainder`, and turned one more S8ag (5) hit into a slow SAT.
  for k in reached:
    if not indexSplits[k].built:
      let ax = indexSplitAxioms(indexSplits[k])
      indexSplits[k].found = ax.found
      indexSplits[k].notFound = ax.notFound
      indexSplits[k].built = true
    result.add indexSplits[k].found
    result.add indexSplits[k].notFound
  var lastOn: Table[int, int]   ## haystack AST id -> latest reached split
  for k in reached:
    if indexSplits[k].last: continue
    let h = astId(ctx, indexSplits[k].s.raw)
    let prev = lastOn.getOrDefault(h, -1)
    if prev >= 0:
      result.add indexSplitChain(indexSplits[prev], indexSplits[k])
    lastOn[h] = k
  # RFC-0005 S8au: each reached `rfind` split with each reached `find`
  # split of the same haystack and needle (`indexSplitLastLink`; one fact
  # per such pair, and a query rarely holds more than one or two rfinds).
  for a in reached:
    if not indexSplits[a].last: continue
    let h = astId(ctx, indexSplits[a].s.raw)
    let n = astId(ctx, indexSplits[a].c.raw)
    for b in reached:
      if indexSplits[b].last: continue
      if astId(ctx, indexSplits[b].s.raw) == h and
         astId(ctx, indexSplits[b].c.raw) == n:
        result.add indexSplitLastLink(indexSplits[a], indexSplits[b])

# ---- RFC-0016 INT-57: an integer's rendering, decided without strings --------
#
# `$v` of a bit-vector `v` (`iekIntToStr`) is the Z3 term
# `ite(v < 0, "-" ++ str.from_int(-v), str.from_int(v))`. Its length, or a
# string order or equality between two such renderings, put to Z3 as string
# terms is decided by the sequence solver, whose step counter stopped
# advancing on `len($t) + t + 129 <= 3` (a 900 s kill under the pin settings,
# which run with no wall clock). Each is a function of `v` alone, and `v`
# ranges over at most 2^64 values whose decimal digits Nim renders with a
# leading `-` for a negative value (`$low(int)` is `-9223372036854775808`), so
# each is restated here as a bit-vector formula, exact for every value: the
# digit count is an `ite` chain over `v`'s powers-of-ten thresholds, and the
# byte order of two renderings is that of their magnitudes' digit strings,
# which is the order of `(m * 10^(L - digits(m)), m)` (the digit string padded
# on the right with zeros to `L` digits, its length breaking a tie: a shorter
# string equal so far is a prefix, and a prefix sorts first). `'-'` (0x2D)
# sorts before every digit. A term that is not a registered rendering keeps
# the string lowering.

type IntRender = object
  term: Z3String     ## the rendering (held: its address keys `intRenders`)
  v: Z3AnyAst        ## the bit-vector it renders
  width: int
  signed: bool
  radix: int         ## RFC-0016 PRC-STRLIB-f: 10 (`$v`), or 2, 8 or 16
                     ## (`fmt`'s `b`, `o`, `x`/`X` of the magnitude)
  upper: bool        ## radix 16 with `A`-`F` (`X`); else `a`-`f`

var intRenders {.threadvar.}: Table[uint, IntRender]
  ## RFC-0016 INT-57. Every `$v` of a bit-vector lowered this run, keyed by
  ## the rendering term's address (the entry holds the term, so the address
  ## is not reused while it is listed, as `intOfBV`'s are).

proc narrowRenderKind*(v: Z3AnyAst; width: int; signed: bool):
    tuple[v: Z3AnyAst, width: int, signed: bool] =
  ## RFC-0016 INT-74 / INT-144. The narrowest kind a `width`-bit `v` renders
  ## as: a sign extension under a signed rendering, or a zero extension under
  ## either (read unsigned), of an 8-, 16- or 32-bit value is that value,
  ## through nested extensions (the same integer, so the same rendering).
  let ctx = v.ctx
  var (v, width, signed) = (v, width, signed)
  let probe = wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_const(ctx.raw,
    Z3_mk_string_symbol(ctx.raw, "__int74_ext"),
    ctx.checkErr Z3_mk_bv_sort(ctx.raw, 8)))
  let sk = Z3_get_decl_kind(ctx.raw, Z3_get_app_decl(ctx.raw, Z3_to_app(ctx.raw,
    ctx.checkErr Z3_mk_sign_ext(ctx.raw, 8, probe.raw))))
  let zk = Z3_get_decl_kind(ctx.raw, Z3_get_app_decl(ctx.raw, Z3_to_app(ctx.raw,
    ctx.checkErr Z3_mk_zero_ext(ctx.raw, 8, probe.raw))))
  while Z3_get_ast_kind(ctx.raw, v.raw) == Z3_APP_AST:
    let app = Z3_to_app(ctx.raw, v.raw)
    if Z3_get_app_num_args(ctx.raw, app) != 1: break
    let k = Z3_get_decl_kind(ctx.raw, Z3_get_app_decl(ctx.raw, app))
    let inner = Z3_get_app_arg(ctx.raw, app, 0)
    let iw = int(Z3_get_bv_sort_size(ctx.raw, Z3_get_sort(ctx.raw, inner)))
    if iw notin [8, 16, 32]: break
    if k == sk and signed: discard
    elif k == zk: signed = false
    else: break
    v = wrap[Z3AnyAst](ctx, inner)
    width = iw
  (v, width, signed)

proc registerIntRender*(term: Z3String; v: Z3AnyAst; width: int;
                        signed: bool; radix = 10; upper = false) =
  ## RFC-0016 INT-57. `term` is `$v`, `v` a `width`-bit bit-vector. RFC-0016
  ## INT-74: a `v` that is a narrower kind's value extended (`int(a)` for an
  ## `int8` `a` is `sign_extend(56, a)`) is recorded as that kind: the same
  ## integer, so the same rendering, and its narrower bands are the ones
  ## `tsymex_0016_int74_renderslice` proves (a sign extension of a signed
  ## value, a zero extension of any, read as unsigned).
  ## RFC-0016 PRC-STRLIB-f (W-41f): `radix` 2, 8 or 16 registers the digits
  ## of `v` in that radix (`fmt"{x:x}"`'s digits, Nim's `mkDigit`: `0`-`9`,
  ## then `a`-`f`, or `A`-`F` when `upper`); its length and its equality
  ## with a literal are decided here (`renderLen`, `catLitCmp`); a byte of it
  ## or its order against another keeps the string lowering.
  if width notin [8, 16, 32, 64]: return
  if radix notin [2, 8, 10, 16]: return
  let (v, width, signed) = narrowRenderKind(v, width, signed)
  intRenders[cast[uint](cast[pointer](term.raw))] =
    IntRender(term: term, v: v, width: width, signed: signed, radix: radix,
              upper: upper)

proc renderOf(t: Z3String): Option[IntRender] =
  let k = cast[uint](cast[pointer](t.raw))
  if k in intRenders and
     cast[pointer](intRenders[k].term.raw) == cast[pointer](t.raw):
    return some(intRenders[k])

proc renderKindOf*(t: Z3String):
    Option[tuple[v: Z3AnyAst, width: int, signed: bool]] =
  ## RFC-0016 INT-74. The value, width and signedness `t` is registered as
  ## (after `registerIntRender`'s narrowing), for the narrowing proof.
  let r = renderOf(t)
  if r.isSome: return some((r.get.v, r.get.width, r.get.signed))

proc digitCount(x: uint64; radix = 10): int =
  var y = x
  result = 1
  while y >= uint64(radix):
    y = y div uint64(radix)
    inc result

proc pow10Text(k: int): string = "1" & repeat('0', k)

proc powText(radix, k: int): string =
  ## `radix^k` in decimal, for a `radix^k` below `2^64` (every threshold of
  ## a 64-bit magnitude's digit count is).
  if radix == 10: return pow10Text(k)
  var p = 1'u64
  for _ in 0 ..< k: p = p * uint64(radix)
  $p

proc maxMagnitude(r: IntRender): uint64 =
  ## The largest magnitude `r` renders: `2^(w-1)` (`low`) signed, `2^w - 1`.
  if r.signed: 1'u64 shl (r.width - 1)
  elif r.width == 64: high(uint64)
  else: (1'u64 shl r.width) - 1

proc bvNumOwned(ctx: Z3Context; text: string; width: int): Z3AnyAst =
  let s = ctx.checkErr Z3_mk_bv_sort(ctx.raw, cuint(width))
  wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_numeral(ctx.raw, text.cstring, s))

proc rbool(ctx: Z3Context; raw: RawZ3Ast): Z3Bool = wrap[Z3Bool](ctx, raw)

proc isNeg(ctx: Z3Context; r: IntRender): Z3Bool =
  if not r.signed: return mkBool(ctx, false)
  rbool(ctx, ctx.checkErr Z3_mk_bvslt(ctx.raw, r.v.raw,
                                      bvNumOwned(ctx, "0", r.width).raw))

proc renderLen(ctx: Z3Context; r: IntRender): Z3Int =
  ## `len($v)`: the digit count of `v`'s magnitude, one more when negative.
  proc chain(ctx: Z3Context; top: int; below: proc (k: int): Z3Bool): Z3Int =
    result = mkInt(ctx, top)
    for k in countdown(top - 1, 1):
      result = ite(below(k), mkInt(ctx, k), result)
  let w = r.width
  let v = r.v
  let radix = r.radix   # RFC-0016 PRC-STRLIB-f: the thresholds are `radix^k`
  if not r.signed:
    return chain(ctx, digitCount(maxMagnitude(r), radix), proc (k: int): Z3Bool =
      rbool(ctx, ctx.checkErr Z3_mk_bvult(ctx.raw, v.raw,
                                          bvNumOwned(ctx, powText(radix, k), w).raw)))
  let posLen = chain(ctx, digitCount(maxMagnitude(r) - 1, radix),
    proc (k: int): Z3Bool =
      rbool(ctx, ctx.checkErr Z3_mk_bvslt(ctx.raw, v.raw,
                                          bvNumOwned(ctx, powText(radix, k), w).raw)))
  let negLen = chain(ctx, digitCount(maxMagnitude(r), radix),
    proc (k: int): Z3Bool =
      rbool(ctx, ctx.checkErr Z3_mk_bvsgt(ctx.raw, v.raw,
                                          bvNumOwned(ctx, "-" & powText(radix, k), w).raw)))
  ite(isNeg(ctx, r), mkInt(ctx, 1) + negLen, posLen)

proc magnitude(ctx: Z3Context; r: IntRender; width: int): Z3AnyAst =
  ## `|v|` as an unsigned `width`-bit vector (`-low` is `2^(w-1)` unsigned).
  var m = r.v
  if r.signed:
    let neg = wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_bvneg(ctx.raw, r.v.raw))
    m = wrap[Z3AnyAst](ctx, checkedIte(ctx,
      isNeg(ctx, r).raw, neg.raw, r.v.raw))
  if width > r.width:
    m = wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_zero_ext(ctx.raw,
      cuint(width - r.width), m.raw))
  m

proc renderKeyWidth*(L: int): int =
  ## RFC-0016 INT-57. The bits a padded key of `L` digits is computed in:
  ## `10^L - 1` and one to spare.
  (L * 33220 + 9999) div 10000 + 1

proc renderPad*(ctx: Z3Context; m: Z3AnyAst; L: int): Z3AnyAst =
  ## RFC-0016 INT-57. `L - digits(m)` (8 bits) for a magnitude `m` of at
  ## most `L` digits: an `ite` chain over `m`'s thresholds.
  const ew = 8
  let width = renderKeyWidth(L)
  result = bvNumOwned(ctx, "0", ew)
  for k in countdown(L - 1, 1):
    let below = rbool(ctx, ctx.checkErr Z3_mk_bvult(ctx.raw, m.raw,
                                         bvNumOwned(ctx, pow10Text(k), width).raw))
    result = wrap[Z3AnyAst](ctx, checkedIte(ctx, below.raw,
      bvNumOwned(ctx, $(L - k), ew).raw, result.raw))

proc renderScale*(ctx: Z3Context; m, pad: Z3AnyAst; L: int): Z3AnyAst =
  ## RFC-0016 INT-57. `m * 10^pad` for an 8-bit `pad < L`: `m` scaled by
  ## `10^(2^i)` for each set bit `i` of `pad`.
  let width = renderKeyWidth(L)
  let one = bvNumOwned(ctx, "1", 1)
  result = m
  var i = 0
  while (1 shl i) <= L - 1:
    let bit = wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_extract(ctx.raw, cuint(i),
                                                              cuint(i), pad.raw))
    let isSet = rbool(ctx, checkedEq(ctx, bit.raw, one.raw))
    let scaled = wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_bvmul(ctx.raw,
      result.raw, bvNumOwned(ctx, pow10Text(1 shl i), width).raw))
    result = wrap[Z3AnyAst](ctx, checkedIte(ctx, isSet.raw,
                                                         scaled.raw, result.raw))
    inc i

proc renderKey*(ctx: Z3Context; m: Z3AnyAst; L: int):
    tuple[key, pad: Z3AnyAst] =
  ## RFC-0016 INT-57. For a magnitude `m` of at most `L` digits
  ## (`renderKeyWidth(L)` bits): its digit string padded right with zeros to
  ## `L` digits, as a number (`key = m * 10^pad`), and the pad
  ## `pad = L - digits(m)` (8 bits). The pad is an `ite` chain over `m`'s
  ## thresholds, and `m` is scaled by `10^(2^i)` for each set bit `i` of it:
  ## about `log2(L)` constant multiplications a side, not one per digit
  ## count. One full-width product per digit count (19 a side over two
  ## 64-bit renderings) stalled Z3's step counter on `$a < $b` alone, and
  ## narrowing each product to the bits its branch leaves `m` still took Z3
  ## 2.3 s on a bare solver against 0.5 s for this form. Every partial
  ## product divides the key, so none overflows the width.
  ## `tsymex_0016_int57_orderproof` proves both per digit count.
  let pad = renderPad(ctx, m, L)
  (renderScale(ctx, m, pad, L), pad)

proc renderDigits*(t: Z3String): int =
  ## RFC-0016 INT-57. The most digits a registered rendering's magnitude
  ## has (`digitCount(maxMagnitude)`), `0` when `t` is none.
  let r = renderOf(t)
  if r.isSome: digitCount(maxMagnitude(r.get)) else: 0

proc renderSignMag*(t: Z3String; width: int): tuple[neg: Z3Bool, m: Z3AnyAst] =
  ## RFC-0016 INT-57. A registered rendering's sign (`v < 0`) and magnitude
  ## `|v|`, unsigned, zero-extended to `width` bits (at least `v`'s).
  let r = renderOf(t).get
  (isNeg(t.ctx, r), magnitude(t.ctx, r, width))

proc renderOrder*(ctx: Z3Context; nx: Z3Bool; kx, px: Z3AnyAst; ny: Z3Bool;
                  ky, py: Z3AnyAst; op: IRBinop): Z3Bool =
  ## RFC-0016 INT-57. `x op y` in Nim's byte order (`op` in `==`, `<`, `<=`)
  ## for `x` the rendering of sign `nx` whose magnitude has the padded key
  ## `kx` and pad `px` (`renderKey`), `y` likewise, at one `L`. A `-` (0x2D)
  ## sorts before every digit. Two renderings of one sign order as their
  ## magnitudes' digit strings: by the padded keys (two digit strings of `L`
  ## digits order as numbers), and on a tie, where one string is the other's
  ## prefix, the shorter (the longer pad) first. Equal renderings have one
  ## sign, one key and one pad.
  ## `tsymex_0016_int57_orderproof` proves it per pair of digit counts.
  let keyEq = rbool(ctx, checkedEq(ctx, kx.raw, ky.raw))
  let padEq = rbool(ctx, checkedEq(ctx, px.raw, py.raw))
  if op == bEq:
    return (nx == ny) and keyEq and padEq
  doAssert op in {bLt, bLe}
  let keyLt = rbool(ctx, ctx.checkErr Z3_mk_bvult(ctx.raw, kx.raw, ky.raw))
  let tie = if op == bLt:
              rbool(ctx, ctx.checkErr Z3_mk_bvugt(ctx.raw, px.raw, py.raw))
            else:
              rbool(ctx, ctx.checkErr Z3_mk_bvuge(ctx.raw, px.raw, py.raw))
  let lex = keyLt or (keyEq and tie)
  ite(nx and not ny, mkBool(ctx, true),
      ite(ny and not nx, mkBool(ctx, false), lex))

proc renderCmp*(a, b: Z3String; op: IRBinop): Option[Z3Bool] =
  ## RFC-0016 INT-57. `a op b` (`==`, `!=`, `<`, `<=`, `>`, `>=`, the byte
  ## order Nim's `cmp` gives) when `a` and `b` are both renderings of
  ## bit-vectors, as a bit-vector formula (`renderOrder` over each one's sign
  ## and padded key, `renderKey`); `none` otherwise.
  if op notin {bEq, bNe, bLt, bLe, bGt, bGe}: return
  if renderOf(a).isNone or renderOf(b).isNone: return
  # RFC-0016 PRC-STRLIB-f: the padded key is a decimal one; a radix
  # rendering's order keeps the string lowering.
  if renderOf(a).get.radix != 10 or renderOf(b).get.radix != 10: return
  if op in {bGt, bGe}:
    return renderCmp(b, a, if op == bGt: bLt else: bLe)
  if op == bNe:
    return some(not renderCmp(a, b, bEq).get)
  let L = max(renderDigits(a), renderDigits(b))
  let width = renderKeyWidth(L)
  let x = renderSignMag(a, width)
  let y = renderSignMag(b, width)
  let kx = renderKey(a.ctx, x.m, L)
  let ky = renderKey(a.ctx, y.m, L)
  some(renderOrder(a.ctx, x.neg, kx.key, kx.pad, y.neg, ky.key, ky.pad, op))

const z3OpIte = 0x104
  ## `Z3_OP_ITE` in `z3_api.h`'s `Z3_decl_kind` (`Z3_OP_TRUE` 0x100, `FALSE`,
  ## `EQ`, `DISTINCT`, `ITE`), the same in every Z3 nelli links. nim-z3's
  ## `Z3DeclKindFFI` declares only the proof rules, so the kind is read as its
  ## ordinal (`heap_model.nim` does the same).

proc isIteApp*(ctx: Z3Context; t: RawZ3Ast): bool =
  ## RFC-0016 INT-57. `t` is an application of Z3's `ite`, by its declaration
  ## kind, not its display name.
  if Z3_get_ast_kind(ctx.raw, t) != Z3_APP_AST: return false
  let app = Z3_to_app(ctx.raw, t)
  Z3_get_app_num_args(ctx.raw, app) == 3 and
    ord(Z3_get_decl_kind(ctx.raw, Z3_get_app_decl(ctx.raw, app))) == z3OpIte

proc litCases(t: Z3String; budget: var int):
    Option[seq[tuple[c: Z3Bool, s: string]]] =
  ## The literal values `t` takes, each with its condition, when `t` is a
  ## tree of `ite`s over string literals (a merged `$b`, `$e`); `none` past
  ## `budget` leaves or at any other term.
  let ctx = t.ctx
  let lit = literalLen(t)
  if lit >= 0:
    let bytes = literalStringBytes(t)
    if not bytes.ok: return
    dec budget
    if budget < 0: return
    return some(@[(c: mkBool(ctx, true), s: bytes.s)])
  if not isIteApp(ctx, t.raw): return
  let (_, args) = unpackApp(t)
  let c = asZ3Bool(args[0])
  let th = litCases(wrap[Z3String](ctx, args[1].raw), budget)
  if th.isNone: return
  let el = litCases(wrap[Z3String](ctx, args[2].raw), budget)
  if el.isNone: return
  var res: seq[tuple[c: Z3Bool, s: string]]
  for x in th.get: res.add (c: c and x.c, s: x.s)
  for x in el.get: res.add (c: (not c) and x.c, s: x.s)
  some(res)

proc isConcatApp(ctx: Z3Context; t: RawZ3Ast): bool =
  ## RFC-0016 INT-57. `t` is a string concatenation (`str.++`), by its
  ## declaration kind. `Z3_OP_SEQ_CONCAT` has no fixed ordinal across the Z3
  ## builds nelli links (it follows an unnumbered run of the enum), so the
  ## kind is read off a concatenation built here.
  if Z3_get_ast_kind(ctx.raw, t) != Z3_APP_AST: return false
  let app = Z3_to_app(ctx.raw, t)
  if Z3_get_app_num_args(ctx.raw, app) < 2: return false
  let probe = mkStringVar(ctx, "__int57_cat_a") & mkStringVar(ctx, "__int57_cat_b")
  let pk = Z3_get_decl_kind(ctx.raw, Z3_get_app_decl(ctx.raw,
                                                     Z3_to_app(ctx.raw, probe.raw)))
  Z3_get_decl_kind(ctx.raw, Z3_get_app_decl(ctx.raw, app)) == pk

proc isSubstrApp(ctx: Z3Context; t: RawZ3Ast): bool =
  ## RFC-0016 INT-74. `t` is a `str.substr`, by its declaration kind (read
  ## off one built here, as `isConcatApp` does).
  if Z3_get_ast_kind(ctx.raw, t) != Z3_APP_AST: return false
  let app = Z3_to_app(ctx.raw, t)
  if Z3_get_app_num_args(ctx.raw, app) != 3: return false
  let probe = substr(mkStringVar(ctx, "__int74_sub_s"),
                     mkIntVar(ctx, "__int74_sub_i"), mkIntVar(ctx, "__int74_sub_n"))
  let pk = Z3_get_decl_kind(ctx.raw, Z3_get_app_decl(ctx.raw,
                                                     Z3_to_app(ctx.raw, probe.raw)))
  Z3_get_decl_kind(ctx.raw, Z3_get_app_decl(ctx.raw, app)) == pk

proc isStringConst*(ctx: Z3Context; t: RawZ3Ast): bool =
  ## RFC-0016 W-41g. `t` is an uninterpreted constant (a string parameter or
  ## a fresh string leaf): an application of no arguments whose declaration
  ## is uninterpreted. A literal is an interpreted application.
  if Z3_get_ast_kind(ctx.raw, t) != Z3_APP_AST: return false
  let app = Z3_to_app(ctx.raw, t)
  if Z3_get_app_num_args(ctx.raw, app) != 0: return false
  # the uninterpreted kind's ordinal is read off a constant built here, as
  # `isConcatApp` reads the concatenation's
  let probe = mkStringVar(ctx, "__w41g_const")
  let pk = Z3_get_decl_kind(ctx.raw, Z3_get_app_decl(ctx.raw,
                                                     Z3_to_app(ctx.raw, probe.raw)))
  Z3_get_decl_kind(ctx.raw, Z3_get_app_decl(ctx.raw, app)) == pk

proc smallNumeral*(ctx: Z3Context; t: RawZ3Ast): Option[int] =
  ## RFC-0016 INT-74. `t`'s value when it folds to an integer numeral in
  ## `-2^31 .. 2^31`.
  let folded = ctx.checkErr Z3_simplify(ctx.raw, t)
  if not Z3_is_numeral_ast(ctx.raw, folded): return
  var v: int64
  if not Z3_get_numeral_int64(ctx.raw, folded, addr v): return
  if v < -(1'i64 shl 31) or v > (1'i64 shl 31): return
  some(int(v))

proc appKindOf[T: Z3Term](t: T): int =
  ord(Z3_get_decl_kind(t.ctx.raw, getAppDecl(t)))

proc knownStrLen*(ctx: Z3Context; t: Z3String): int =
  ## RFC-0016 PRC-05u'. The length every model gives `t`, read off its
  ## structure, or -1. `Z3_simplify` folds `str.len` of a literal and of a
  ## concatenation of literals, but not of `str.from_code(ubv_to_int(c))`,
  ## the one-character string a byte `c` makes (`needleAsStr`): `from_code`
  ## of a code past the alphabet is `""`, and the simplifier does not read
  ## the code's range off the bit-vector's width. Every code an unsigned
  ## bit-vector of at most 17 bits holds is a character (Z3's alphabet ends
  ## at 0x2FFFF), so that string's length is 1. The rest:
  ##   - a literal: its length;
  ##   - `str.++`: the sum of the parts';
  ##   - `str.substr(s, i, n)`, `str.at(s, i)`: from `s`'s, `i` and `n`
  ##     numerals;
  ##   - `ite(c, a, b)`: the arms' when they agree.
  ## A string a character store at a symbolic index splices together
  ## (`strSetAtValue`'s unrolled form) is all of these, so a second store
  ## into it unrolls as the first did. Operators are matched by kind, read
  ## off terms built here (`isConcatApp`).
  let sv = mkStringVar(ctx, "__prc05u_len_s")
  let iv = mkIntVar(ctx, "__prc05u_len_i")
  let bv = mkBitVecVar[8](ctx, "__prc05u_len_b")
  let pCat = sv & sv
  let pSub = substr(sv, iv, iv)
  let pAt = at(sv, iv)
  let pCode = wrap[Z3String](ctx, ctx.checkErr Z3_mk_string_from_code(ctx.raw,
                                                                      iv.raw))
  let pU2I = wrap[Z3Int](ctx, ctx.checkErr Z3_mk_bv2int(ctx.raw, bv.raw, false))
  let kCat = appKindOf(pCat)
  let kSub = appKindOf(pSub)
  let kAt = appKindOf(pAt)
  let kCode = appKindOf(pCode)
  let kU2I = appKindOf(pU2I)
  var memo = initTable[int, int]()
  proc go(t: Z3AnyAst; depth: int): int =
    let id = astId(ctx, t.raw)
    if id in memo: return memo[id]
    result = -1
    if Z3_is_string(ctx.raw, t.raw):
      result = int(Z3_get_string_length(ctx.raw, t.raw))
    elif depth < 64 and getAstKind(t) == akApp:
      # every subterm is an owned handle (`unpackApp`, `getAppArg`)
      let (decl, args) = unpackApp(t)
      let k = ord(Z3_get_decl_kind(ctx.raw, decl))
      let n = args.len
      if k == kCat and n >= 2:
        var sum = 0
        for i in 0 ..< n:
          let b = go(args[i], depth + 1)
          if b < 0: (sum = -1; break)
          sum += b
        result = sum
      elif k == kCode and n == 1:
        let c = args[0]
        let lit = smallNumeral(ctx, c.raw)
        if lit.isSome:
          if lit.get >= 0 and lit.get <= 0x2FFFF: result = 1
          elif lit.get < 0: result = 0
        elif getAstKind(c) == akApp and appKindOf(c) == kU2I and
             getAppNumArgs(c) == 1:
          let x = getAppArg(c, 0)
          if Z3_get_bv_sort_size(ctx.raw, Z3_get_sort(ctx.raw, x.raw)) <= 17:
            result = 1
      elif (k == kSub and n == 3) or (k == kAt and n == 2):
        let whole = go(args[0], depth + 1)
        let i = smallNumeral(ctx, args[1].raw)
        let m = if k == kAt: some(1) else: smallNumeral(ctx, args[2].raw)
        if whole >= 0 and i.isSome and m.isSome:
          result =
            if i.get < 0 or i.get >= whole or m.get <= 0: 0
            else: min(m.get, whole - i.get)
      elif isIteApp(ctx, t.raw):
        let x = go(args[1], depth + 1)
        if x >= 0 and go(args[2], depth + 1) == x: result = x
    memo[id] = result
  result = go(toAnyAst(t), 0)
  if result < 0:
    let folded = simplify(len(t))
    if getAstKind(folded) == akNumeral:
      try: result = parseInt(getNumeralString(folded))
      except CatchableError: result = -1

# ---- RFC-0016 HRV-73d: `toHex(s: string)`, a byte string's hex digits --------
#
# `toHex(s)` (strutils) writes byte `i` of `s` as two upper-case hex digits at
# `2i` (the high nibble) and `2i + 1`. Its term is a `seq.foldl` over `s`
# (runtime_strings, `iekRadixFmt` "toHex:bytes"), exact but opaque to the
# sequence solver past a few bytes, so a registered rendering's length, byte
# and equality are restated here from its source `s`: `len = 2 * len(s)`,
# byte `i` is the digit of a nibble of `s[i div 2]` (`hexByteAt`), and a
# literal is equal when it decodes to `s` (`hexLitCmp`). Each restatement is
# the definition read at one point, so exact for every `s` (ADR-0006: every
# string byte is at most 0xFF).

type HexRender = object
  term: Z3String     ## the rendering (held, so its AST id stays its own)
  src: Z3String      ## the byte string it renders

var hexRenders {.threadvar.}: Table[int, HexRender]
  ## RFC-0016 HRV-73d. Every `toHex(s)` of a string lowered this run, keyed
  ## by the term's Z3 AST id. The entry holds the term, so no other live
  ## node takes the id; a query term with the id is the term (Z3
  ## hash-conses, so an equal fold built again is the same node).

proc registerHexRender*(term, src: Z3String) =
  ## RFC-0016 HRV-73d. `term` is `toHex(src)`.
  hexRenders[astId(term.ctx, term.raw)] = HexRender(term: term, src: src)

proc hexSrcOf*(t: Z3String): Option[Z3String] =
  ## RFC-0016 HRV-73d. The byte string `t` is the registered hex rendering
  ## of, if any.
  if hexRenders.len == 0: return
  let k = astId(t.ctx, t.raw)
  if k in hexRenders and hexRenders[k].term.ctx == t.ctx:
    return some(hexRenders[k].src)

proc substrLen*(lenU, i, n: Z3Int): Z3Int =
  ## RFC-0016 INT-74. `len(str.substr(u, i, n))` given `len(u)`: SMT-LIB's
  ## definition, `min(n, len(u) - i)`, and `0` when `i < 0`, `n <= 0` or
  ## `i >= len(u)`.
  let ctx = lenU.ctx
  let rest = lenU - i
  let zero = mkInt(ctx, 0)
  ite((i < zero) or (n <= zero) or (rest <= zero), zero, ite(rest < n, rest, n))

# ---- RFC-0016 W-41l: a wide unsigned rendering (`f`'s integer text) ---------
#
# `{x:.<p>f}` of a float from 2^53 renders the integer `m << e` (`$fint`) as
# `str.from_int(bv2int(v))` over 1024 bits, which the 64-bit `IntRender`
# cannot hold. Its length, its equality with a literal and a suffix of it are
# functions of `v` alone and are restated here as bit-vector formulas, as
# INT-57's are: the digit count is an `ite` chain over the thresholds `10^k`
# for the digit counts the path allows (`dLo .. dHi`), a literal of canonical
# digits is `v = c`, and a suffix of `s` digits of a longer text is
# `v mod 10^s = c`. `v` is the value at the narrowest width the path's facts
# allow (`bits`: `v < 2^bits` under the path, W-41k's `floatTextFacts`), and
# every formula is computed 8 bits wider, where each threshold and literal of
# at most `dHi` digits fits (`10^dHi <= 100 * 2^bits`).

type WideRender = object
  term: Z3String     ## the rendering (held: its address keys `wideRenders`)
  v: Z3AnyAst        ## the unsigned value it renders, `bits` wide
  bits: int
  dLo, dHi: int      ## the digit counts the path allows

var wideRenders {.threadvar.}: Table[int, WideRender]
  ## RFC-0016 W-41l. Every wide rendering lowered this run, keyed by the
  ## term's Z3 AST id (the entry holds the term, so no other live node takes
  ## the id, as `hexRenders`).

proc registerWideRender*(term: Z3String; v: Z3AnyAst; bits, dLo, dHi: int) =
  ## RFC-0016 W-41l. `term` is the decimal text of the unsigned `bits`-bit
  ## `v`, whose digit count is in `dLo .. dHi` on the path that built it.
  if bits < 1 or dLo < 1 or dHi < dLo: return
  wideRenders[astId(term.ctx, term.raw)] =
    WideRender(term: term, v: v, bits: bits, dLo: dLo, dHi: dHi)

proc wideOf(t: Z3String): Option[WideRender] =
  if wideRenders.len == 0: return
  let k = astId(t.ctx, t.raw)
  if k in wideRenders and wideRenders[k].term.ctx == t.ctx:
    return some(wideRenders[k])

proc wideV(r: WideRender): Z3AnyAst =
  ## `v` zero-extended by 8 bits (the width every formula is computed in).
  wrap[Z3AnyAst](r.v.ctx, r.v.ctx.checkErr Z3_mk_zero_ext(r.v.ctx.raw, 8,
                                                          r.v.raw))

proc wideLen(ctx: Z3Context; r: WideRender): Z3Int =
  ## `len` of the text: `dHi`, or the least `k` in `dLo .. dHi - 1` with
  ## `v < 10^k`.
  let v = wideV(r)
  result = mkInt(ctx, r.dHi)
  for k in countdown(r.dHi - 1, r.dLo):
    let below = rbool(ctx, ctx.checkErr Z3_mk_bvult(ctx.raw, v.raw,
                                  bvNumOwned(ctx, pow10Text(k), r.bits + 8).raw))
    result = ite(below, mkInt(ctx, k), result)

proc wideLitEq(ctx: Z3Context; r: WideRender; s: string): Z3Bool =
  ## The text equals the literal `s`: `v = c` when `s` is canonical digits
  ## (no leading zero but `0` itself) of a digit count the path allows.
  let fl = mkBool(ctx, false)
  if s.len == 0 or s.len < r.dLo or s.len > r.dHi: return fl
  if s.len > 1 and s[0] == '0': return fl
  for c in s:
    if c notin {'0' .. '9'}: return fl
  rbool(ctx, checkedEq(ctx, wideV(r).raw, bvNumOwned(ctx, s, r.bits + 8).raw))

proc wideEndsWith(ctx: Z3Context; r: WideRender; s: string): Z3Bool =
  ## The text ends with `s` and is longer than it: `len > |s|` and
  ## `v mod 10^|s| = s` read as a number (a leading zero kept).
  let fl = mkBool(ctx, false)
  if s.len == 0: return mkBool(ctx, true)
  if s.len >= r.dHi: return fl
  for c in s:
    if c notin {'0' .. '9'}: return fl
  var digits = s
  while digits.len > 1 and digits[0] == '0': digits = digits[1 .. ^1]
  let w = r.bits + 8
  let rem = wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_bvurem(ctx.raw, wideV(r).raw,
                                          bvNumOwned(ctx, pow10Text(s.len), w).raw))
  (wideLen(ctx, r) > mkInt(ctx, s.len)) and
    rbool(ctx, checkedEq(ctx, rem.raw, bvNumOwned(ctx, digits, w).raw))

proc strLenOpt(t: Z3String): Option[Z3Int] =
  ## `len(t)` without the string when `t` is a rendering (`renderLen`), a
  ## literal, or an `ite` tree over those; a concatenation with such a part
  ## (`"ab" & $t`, `s.add $t`) is the sum of its parts' lengths, the others
  ## kept as `str.len` (the theory's own identity); a `str.substr(u, i, n)`
  ## of such a `u` is `min(n, len(u) - i)`, `0` when `i < 0`, `n <= 0` or
  ## `i >= len(u)` (SMT-LIB's definition, for any `i` and `n`; INT-74);
  ## `none` otherwise.
  ## RFC-0016 W-41n: a registered rendering is read first. A radix one
  ## (`bitRadixDigits`) IS a `str.substr` of its digit concatenation, whose
  ## base is no rendering, so the substring arm answered `none` and its
  ## length stayed a `str.len` for the sequence solver (`seqQueryRLimit`
  ## since W-41h): `fmt"{x:x}".len == 17` was `beSolverUndef`.
  let ctx = t.ctx
  let r = renderOf(t)
  if r.isSome: return some(renderLen(ctx, r.get))
  if isSubstrApp(ctx, t.raw):
    let (_, args) = unpackApp(t)
    let base = strLenOpt(wrap[Z3String](ctx, args[0].raw))
    if base.isNone: return
    return some(substrLen(base.get, wrap[Z3Int](ctx, args[1].raw),
                          wrap[Z3Int](ctx, args[2].raw)))
  let wr = wideOf(t)   # RFC-0016 W-41l: `f`'s integer text from 2^53
  if wr.isSome: return some(wideLen(ctx, wr.get))
  let hx = hexSrcOf(t)
  if hx.isSome:
    # RFC-0016 HRV-73d: two digits a byte
    let o = strLenOpt(hx.get)
    let l = if o.isSome: o.get else: len(hx.get)
    return some(l + l)
  let lit = literalLen(t)
  if lit >= 0: return some(mkInt(ctx, lit))
  if isConcatApp(ctx, t.raw):
    let (_, parts) = unpackApp(t)
    var any = false
    var sum = mkInt(ctx, 0)
    for i, part in parts:
      let ps = wrap[Z3String](ctx, part.raw)
      let o = strLenOpt(ps)
      if o.isSome and literalLen(ps) < 0: any = true
      let l = if o.isSome: o.get else: len(ps)
      sum = if i == 0: l else: sum + l
    if any: return some(sum)
    return
  if not isIteApp(ctx, t.raw): return
  let (_, args) = unpackApp(t)
  let th = strLenOpt(wrap[Z3String](ctx, args[1].raw))
  if th.isNone: return
  let el = strLenOpt(wrap[Z3String](ctx, args[2].raw))
  if el.isNone: return
  some(ite(asZ3Bool(args[0]), th.get, el.get))

proc strLenOf*(t: Z3String): Z3Int =
  ## RFC-0016 INT-57. `len(t)`, restated without the string when `t` is a
  ## rendering of a bit-vector or an `ite` tree over renderings and
  ## literals (`strLenOpt`), else `str.len(t)`. Exact either way.
  let o = strLenOpt(t)
  if o.isSome: o.get else: len(t)

proc hexLenRoots*(ctx: Z3Context; base: openArray[Z3Bool]): seq[Z3Bool] =
  ## RFC-0016 HRV-73d. `len(t) == 2 * len(s)` for each registered
  ## `t = toHex(s)` that `base` reaches. The fold's length is true of its
  ## definition at every `s`, but the sequence solver reads it only by
  ## unfolding; asserted in every query it put the fold into queries that
  ## never named it (the restatements had removed it), and a sat search
  ## over a free length stalled (`s.len >= 3 and toHex(s)[5] == 'C'` was
  ## `beSolverUndef`). Reached terms only, as `indexSplitRoots`.
  if hexRenders.len == 0: return
  # Owned terms on the worklist: each subterm is wrapped as it is read.
  var seen: HashSet[int]
  var stack: seq[Z3AnyAst]
  for r in base: stack.add wrap[Z3AnyAst](ctx, r.raw)
  while stack.len > 0:
    let t = stack.pop()
    let id = astId(ctx, t.raw)
    if id in seen: continue
    seen.incl id
    if Z3_get_ast_kind(ctx.raw, t.raw) != Z3_APP_AST: continue
    let n = int(Z3_get_app_num_args(ctx.raw, Z3_to_app(ctx.raw, t.raw)))
    for i in 0 ..< n:
      stack.add wrap[Z3AnyAst](ctx, ctx.checkErr Z3_get_app_arg(ctx.raw,
        Z3_to_app(ctx.raw, t.raw), cuint(i)))
  for k, h in hexRenders:
    if h.term.ctx != ctx or k notin seen: continue
    let o = strLenOpt(h.src)
    let l = if o.isSome: o.get else: len(h.src)
    result.add len(h.term) == l + l

# RFC-0016 INT-74. A byte of a rendering, and of a slice or a concatenation
# over one, at a fixed index, as a bit-vector formula: `$v`'s byte `k` is `-`
# (0x2D) at 0 for a negative `v`, else digit `j` (from the left) of `v`'s
# magnitude `m` with `l` digits, `48 + (m div 10^(l-1-j)) mod 10`, or past the
# end. The walker reads `s[k]` as `int2bv[8](str.to_code(str.at(s, k)))`, so
# past the end is `-1`, `0xFF` as a byte; every formula here keeps that. A
# byte of a concatenation is its part's at the part's offset (the parts'
# lengths are `strLenOf`'s, split over the few offsets a fixed `k` allows); a
# byte of `str.substr(u, i, n)` at `k` is `u`'s at `i + k` when `0 <= k < n`
# and `i >= 0`, else past the end. Exact rewrites: the sequence solver never
# decided `($t & "ab")[0 .. 1][0]` against an unreachable value.

const byteAtMaxIndex = 32
  ## The largest fixed index rewritten: a concatenation's byte splits over
  ## `k + 1` offsets of each part.
const byteAtMaxParts = 8
const byteAtMaxWidth = 16
  ## The widest rendering restated: `tsymex_0016_int74_renderslice` proves
  ## every band of the 8- and 16-bit kinds against Nim's digits; a 32-bit
  ## band of seven or more digits was open at 120 s with a division by
  ## `10^k`, and at 60 s with the chain of divisions by ten below, so a
  ## wider rendering's byte stays the walker's `str.at`.

proc bvByte(ctx: Z3Context; b: int): Z3AnyAst = bvNumOwned(ctx, $b, 8)

proc digitByte(ctx: Z3Context; m: Z3AnyAst; w, digits, j: int): Z3AnyAst =
  ## Byte `j` (from the left) of the digits of `m` (a `w`-bit unsigned
  ## magnitude of at most `digits` digits), `0xFF` past its last digit. Digit
  ## `j` of an `l`-digit `m` is `q(l - 1 - j) mod 10`, where `q(0) = m` and
  ## `q(k + 1) = q(k) div 10`: one division by ten per step.
  var qs = @[m]
  for k in 1 ..< digits:
    qs.add wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_bvudiv(ctx.raw, qs[^1].raw,
      bvNumOwned(ctx, "10", w).raw))
  proc val(l: int): Z3AnyAst =
    if j >= l: return bvByte(ctx, 0xFF)
    let d = wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_bvurem(ctx.raw,
      qs[l - 1 - j].raw, bvNumOwned(ctx, "10", w).raw))
    let d8 = if w == 8: d
             else: wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_extract(ctx.raw, 7, 0, d.raw))
    wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_bvadd(ctx.raw, d8.raw,
                                                 bvByte(ctx, 48).raw))
  if j >= digits: return bvByte(ctx, 0xFF)
  result = val(digits)
  for l in countdown(digits - 1, 1):
    # wrapped (held) before `val` builds more terms
    let below = rbool(ctx, ctx.checkErr Z3_mk_bvult(ctx.raw, m.raw,
                                         bvNumOwned(ctx, pow10Text(l), w).raw))
    let lv = val(l)
    result = wrap[Z3AnyAst](ctx, checkedIte(ctx, below.raw,
                                                         lv.raw, result.raw))

proc renderByte(ctx: Z3Context; r: IntRender; k: int): Z3AnyAst =
  ## Byte `k` of `$v` (`0xFF` past the end), as an 8-bit vector.
  let digits = digitCount(maxMagnitude(r))
  let m = magnitude(ctx, r, r.width)
  let pos = digitByte(ctx, m, r.width, digits, k)
  if not r.signed: return pos
  let negB = if k == 0: bvByte(ctx, 0x2D)
             else: digitByte(ctx, m, r.width, digits, k - 1)
  wrap[Z3AnyAst](ctx, checkedIte(ctx, isNeg(ctx, r).raw,
                                             negB.raw, pos.raw))

proc strByteAt*(s: Z3String; i: Z3Int): Z3BitVec[8]

proc hexByteAt(src: Z3String; i: Z3Int): Z3BitVec[8] =
  ## RFC-0016 HRV-73d. Byte `i` of `toHex(src)` as the walker reads it
  ## (`0xFF` out of bounds): the digit of `src[i div 2]`'s high nibble at an
  ## even `i`, of its low nibble at an odd one (`HexChars[n]`, `0`-`9` then
  ## `A`-`F`), for any `i`.
  let ctx = src.ctx
  let k = smallNumeral(ctx, i.raw)
  let half = if k.isSome: mkInt(ctx, k.get div 2) else: i div 2
  let b = strByteAt(src, half)
  proc digit(n: Z3BitVec[8]): Z3BitVec[8] =
    ite(bvult(n, mkBitVec[8](10)), n + 48, n + 55)
  let hi = digit(lshr(b, mkBitVec[8](4)))
  let lo = digit(b and mkBitVec[8](15))
  let d =
    if k.isSome: (if k.get mod 2 == 0: hi else: lo)
    else: ite((i mod 2) == mkInt(ctx, 0), hi, lo)
  let o = strLenOpt(src)
  let l = if o.isSome: o.get else: len(src)
  ite((i >= mkInt(ctx, 0)) and (i < l + l), d, mkBitVec[8](0xFF))

proc byteAtOpt(t: Z3String; k: int; hit: var bool): Z3AnyAst =
  ## Byte `k` of `t` (`0xFF` past the end). A rendering, a literal, a
  ## concatenation, a `str.substr` with numeral bounds and an `ite` are
  ## restated; any other term is the walker's own read of it. `hit` is set
  ## when a rendering was restated.
  let ctx = t.ctx
  proc walkerRead(): Z3AnyAst =
    wrap[Z3AnyAst](ctx, intToBv[8](toCode(at(t, mkInt(ctx, k))), Z3BitVec[8]).raw)
  if k < 0: return bvByte(ctx, 0xFF)
  let r = renderOf(t)
  if r.isSome:
    if r.get.width > byteAtMaxWidth: return walkerRead()
    # RFC-0016 PRC-STRLIB-f: `digitByte` divides by ten; a radix rendering's
    # byte is the walker's read.
    if r.get.radix != 10: return walkerRead()
    hit = true
    return renderByte(ctx, r.get, k)
  let hx = hexSrcOf(t)
  if hx.isSome:
    # RFC-0016 HRV-73d
    hit = true
    return wrap[Z3AnyAst](ctx, hexByteAt(hx.get, mkInt(ctx, k)).raw)
  if literalLen(t) >= 0:
    let bytes = literalStringBytes(t)
    if not bytes.ok: return walkerRead()
    return bvByte(ctx, if k < bytes.s.len: ord(bytes.s[k]) else: 0xFF)
  if isConcatApp(ctx, t.raw):
    let (_, parts) = unpackApp(t)
    if parts.len > byteAtMaxParts: return walkerRead()
    var memo = initTable[(int, int), Z3AnyAst]()
    var h = false     # a closure cannot capture the `var` parameter
    proc fromPart(p, kk: int): Z3AnyAst =
      ## Byte `kk` of `parts[p] ++ ... ++ parts[^1]`.
      if (p, kk) in memo: return memo[(p, kk)]
      let x = wrap[Z3String](ctx, parts[p].raw)
      if p == parts.high:
        result = byteAtOpt(x, kk, h)
      else:
        let lx = strLenOf(x)
        # `x` holds byte `kk` when it is longer; else the byte is the
        # rest's at `kk - len(x)`, one of `kk + 1` offsets (`len(x) = kk`
        # the last)
        result = fromPart(p + 1, 0)
        for j in 0 ..< kk:
          let lenJ = lx == mkInt(ctx, j)
          let rest = fromPart(p + 1, kk - j)
          result = wrap[Z3AnyAst](ctx, checkedIte(ctx,
            lenJ.raw, rest.raw, result.raw))
        let longer = lx > mkInt(ctx, kk)
        let own = byteAtOpt(x, kk, h)
        result = wrap[Z3AnyAst](ctx, checkedIte(ctx,
          longer.raw, own.raw, result.raw))
      memo[(p, kk)] = result
    result = fromPart(0, k)
    if h: hit = true
    return
  if isSubstrApp(ctx, t.raw):
    let (_, args) = unpackApp(t)
    let i = smallNumeral(ctx, args[1].raw)
    let n = smallNumeral(ctx, args[2].raw)
    if i.isNone or n.isNone: return walkerRead()
    if i.get < 0 or n.get <= 0 or k >= n.get: return bvByte(ctx, 0xFF)
    if i.get + k > byteAtMaxIndex: return walkerRead()
    return byteAtOpt(wrap[Z3String](ctx, args[0].raw), i.get + k, hit)
  if isIteApp(ctx, t.raw):
    let (_, args) = unpackApp(t)
    let th = byteAtOpt(wrap[Z3String](ctx, args[1].raw), k, hit)
    let el = byteAtOpt(wrap[Z3String](ctx, args[2].raw), k, hit)
    return wrap[Z3AnyAst](ctx, checkedIte(ctx, args[0].raw,
                                                       th.raw, el.raw))
  walkerRead()

proc strByteRewrite*(s: Z3String; k: int): Z3BitVec[8] =
  ## RFC-0016 INT-74. `byteAtOpt` whatever `s` holds (a part it does not
  ## restate is the walker's read of it): the restatement the proofs in
  ## `tsymex_0016_int74_renderslice` check, rule by rule.
  var hit = false
  wrap[Z3BitVec[8]](s.ctx, byteAtOpt(s, k, hit).raw)

proc strByteAt*(s: Z3String; i: Z3Int): Z3BitVec[8] =
  ## RFC-0016 INT-74. `s[i]` as the walker reads it,
  ## `int2bv[8](str.to_code(str.at(s, i)))` (`0xFF` out of bounds), restated
  ## as a bit-vector formula when `i` is a numeral in `0 .. 32` and `s`'s
  ## byte there comes from a rendering (`byteAtOpt`); else that term.
  let ctx = s.ctx
  # RFC-0016 HRV-73d: a byte of `toHex(src)`, at any index
  let hx = hexSrcOf(s)
  if hx.isSome: return hexByteAt(hx.get, i)
  let k = smallNumeral(ctx, i.raw)
  if k.isSome and k.get in 0 .. byteAtMaxIndex:
    var hit = false
    let b = byteAtOpt(s, k.get, hit)
    if hit: return wrap[Z3BitVec[8]](ctx, b.raw)
  intToBv[8](toCode(at(s, i)), Z3BitVec[8])

proc hexLitCmp*(a, b: Z3String; op: IRBinop): Option[Z3Bool] =
  ## RFC-0016 HRV-73d. `toHex(s) == lit` is `s == d` when `lit` decodes to
  ## the bytes `d` (an even length, every byte in `0-9A-F`: `toHex` writes
  ## no other), else false; `toHex(s) == toHex(t)` is `s == t` (`toHex` is
  ## one-to-one: two bytes a digit pair, a pair a byte). `!=` the negation;
  ## `none` for any other operands or operator.
  if op notin {bEq, bNe}: return
  let ha = hexSrcOf(a)
  let hb = hexSrcOf(b)
  var eq: Z3Bool
  if ha.isSome and hb.isSome:
    eq = ha.get == hb.get
  elif ha.isSome or hb.isSome:
    let src = if ha.isSome: ha.get else: hb.get
    let lit = literalStringBytes(if ha.isSome: b else: a)
    if not lit.ok: return
    proc nib(c: char): int =
      case c
      of '0' .. '9': ord(c) - ord('0')
      of 'A' .. 'F': ord(c) - ord('A') + 10
      else: -1
    var ok = lit.s.len mod 2 == 0
    var decoded = ""
    if ok:
      for j in countup(0, lit.s.len - 2, 2):
        let h = nib(lit.s[j])
        let l = nib(lit.s[j + 1])
        if h < 0 or l < 0:
          ok = false
          break
        decoded.add char(h * 16 + l)
    eq = if ok: src == mkString(src.ctx, decoded)
         else: mkBool(src.ctx, false)
  else:
    return
  some(if op == bEq: eq else: not eq)

proc litCmp*(a, b: Z3String; op: IRBinop): Option[Z3Bool] =
  ## RFC-0016 INT-57. `a op b` by cases when each of `a` and `b` takes one
  ## of a few literal values (`litCases`; a merged `$b` or `$e`, at most 16
  ## pairs), the order Nim's `cmp` gives decided here; `none` otherwise.
  if op notin {bEq, bNe, bLt, bLe, bGt, bGe}: return
  if literalLen(a) >= 0 and literalLen(b) >= 0: return
  var budget = 4
  let ca = litCases(a, budget)
  if ca.isNone: return
  budget = 4
  let cb = litCases(b, budget)
  if cb.isNone: return
  var res = mkBool(a.ctx, false)
  for x in ca.get:
    for y in cb.get:
      let c = cmp(x.s, y.s)
      let holds = case op
        of bEq: c == 0
        of bNe: c != 0
        of bLt: c < 0
        of bLe: c <= 0
        of bGt: c > 0
        else: c >= 0
      if holds: res = res or (x.c and y.c)
  some(res)

# ---- RFC-0016 PRC-STRLIB-f (W-41f): a concatenation against a literal ------
#
# `p_1 ++ ... ++ p_n == "lit"`, where each part is a literal, a registered
# rendering (`$v`, or `fmt`'s digits of `|v|` in a radix), a prefix of a
# literal cut by a computed count (`fmt`'s fill, `str.substr(fill, 0, n)`) or
# an `ite` tree over literals (a merged `$b`), is decided without the string:
# the literal splits into consecutive slices, one per part, and the equality
# holds when some split has every part equal to its slice. A part's slice can
# only be one of a few lengths (a rendering has one to twenty-one bytes, a
# fill zero to its literal's length, a literal its own), and a part's equality
# with a fixed slice is a formula over its value: a rendering equals a slice
# that is a canonical render of some value `c` of its width when `v = c` (no
# other slice: no leading zero, no `-0`, no `+`, the radix's digits in the
# case `mkDigit` writes), a fill equals its literal's prefix of the slice's
# length when its count cuts there, a literal when the bytes agree. The
# match is built over (part, offset) once each, so it is a term of at most
# `parts x (|lit| + 1)` nodes, each a disjunction over the part's lengths.
#
# Measured on Z3 alone (rlimit 20M): two `str.from_int` renders of 32 bits
# in one equality are `unknown` at 20M (W-41e); the same pair from digit
# variables 8.0M (unsat) and from `10^5` chunks of digit variables 5.1M (sat)
# and 8.0M (unsat), two 64-bit chunked renders over 20M, a 64-bit hex render
# from digit variables 2.7M to 3.9M and over 20M for its negative refutation,
# a hex render from bit-vector nibbles under literal `ite`s over 20M at every
# shape. This form puts no string term to the solver: a pair of 64-bit
# renders, the three-field `fmt`, the radix shapes and their refutations are
# each decided in well under a second.

const catLitMaxWork = 20000
  ## Calls of the matcher before the comparison keeps the string lowering.
const catLitMaxLen = 256
  ## The widest literal and the most parts restated; past either the
  ## comparison keeps the string lowering.

proc maxPositive(r: IntRender): uint64 =
  ## The largest value `r` renders without a `-`.
  if r.signed: maxMagnitude(r) - 1 else: maxMagnitude(r)

proc renderLitEq(ctx: Z3Context; r: IntRender; s: string): Option[Z3Bool] =
  ## `r`'s rendering equals the literal `s`: `v = c` when `s` is the canonical
  ## render of a `c` in `v`'s range, else `none` (no value renders as `s`).
  var neg = false
  var digits = s
  if r.signed and s.len > 0 and s[0] == '-':
    neg = true
    digits = s[1 .. ^1]
  if digits.len == 0: return
  if digits.len > 1 and digits[0] == '0': return
  if neg and digits == "0": return
  var m = 0'u64
  for c in digits:
    var d = -1
    if c in {'0' .. '9'}: d = ord(c) - ord('0')
    elif r.radix == 16 and not r.upper and c in {'a' .. 'f'}: d = ord(c) - ord('a') + 10
    elif r.radix == 16 and r.upper and c in {'A' .. 'F'}: d = ord(c) - ord('A') + 10
    if d < 0 or d >= r.radix: return
    if m > (high(uint64) - uint64(d)) div uint64(r.radix): return
    m = m * uint64(r.radix) + uint64(d)
  if neg:
    if m > maxMagnitude(r): return
  elif m > maxPositive(r): return
  var u = if neg: (not m) + 1'u64 else: m
  if r.width < 64: u = u and ((1'u64 shl r.width) - 1)
  some(rbool(ctx, checkedEq(ctx, r.v.raw, bvNumOwned(ctx, $u, r.width).raw)))

proc fmtPadFill*(ctx: Z3Context; fill: char; w: int; bodyLen: Z3Int): Z3String =
  ## RFC-0016 WIN-F3b (dfBare). The fill of `fmt`'s `{x:<w}` / `{x:>w}`
  ## over a body of `bodyLen` bytes: `max(0, w - bodyLen)` bytes of `fill`
  ## (never more than `w`; `bodyLen` is never negative), the prefix of a
  ## `w`-byte literal at that count.
  let count = mkInt(ctx, w) - bodyLen
  let n = ite(count <= mkInt(ctx, 0), mkInt(ctx, 0),
              ite(count >= mkInt(ctx, w), mkInt(ctx, w), count))
  substr(mkString(ctx, repeat($fill, w)), mkInt(ctx, 0), n)

proc fmtPadTerm*(body: Z3String; fill: char; w: int; right: bool): Z3String =
  ## The padded text: the fill before `body` (`right`: right-aligned) or
  ## after it. `catLitCmp` recognises this exact term by rebuilding it.
  let pad = fmtPadFill(body.ctx, fill, w, strLenOf(body))
  if right: concat(pad, body) else: concat(body, pad)

proc catLitCmp*(a, b: Z3String; op: IRBinop): Option[Z3Bool] =
  ## RFC-0016 PRC-STRLIB-f (W-41f). `a op b` (`==`, `!=`) when one side is
  ## a literal and the other a concatenation (or one part) of literals,
  ## registered renderings, fills, and `ite`s over such concatenations (the
  ## sign branch of `fmt`'s layout, a merged `$b`), as a formula over the
  ## parts' values (the module comment above); `none` otherwise, and when
  ## every part is a literal (the rewriter's own case).
  ##
  ## The term is read where it lies: an `ite` is split at the condition, each
  ## branch followed by the parts after it, so the `fmt` layout needs no
  ## flattening to expose its renderings.
  if op notin {bEq, bNe}: return
  let ctx = a.ctx
  var (cat, lit) = (a, b)
  if literalLen(lit) < 0:
    if literalLen(cat) < 0: return
    swap(cat, lit)
  elif literalLen(cat) >= 0: return
  let lb = literalStringBytes(lit)
  if not lb.ok or lb.s.len > catLitMaxLen: return
  let L = lb.s
  let tr = mkBool(ctx, true)
  let fl = mkBool(ctx, false)
  var sawValue = false
  var bail = false
  var work = 0
  var memo = initTable[string, Z3Bool]()
  proc padOf(h: Z3String): Option[tuple[body: Z3String, fill: char, w: int,
                                        right: bool]] =
    ## `h` is `fmtPadTerm(body, fill, w, right)`, by rebuilding it.
    if not isConcatApp(ctx, h.raw): return
    let (_, parts) = unpackApp(h)
    if parts.len != 2: return
    let a = wrap[Z3String](ctx, parts[0].raw)
    let b = wrap[Z3String](ctx, parts[1].raw)
    for right in [true, false]:
      let (pad, body) = if right: (a, b) else: (b, a)
      if not isSubstrApp(ctx, pad.raw): continue
      let (_, pa) = unpackApp(pad)
      let u = wrap[Z3String](ctx, pa[0].raw)
      if literalLen(u) < 1: continue
      let ub = literalStringBytes(u)
      if not ub.ok or ub.s.len > 64 or ub.s.count(ub.s[0]) != ub.s.len: continue
      let rebuilt = fmtPadTerm(body, ub.s[0], ub.s.len, right)
      if astId(ctx, rebuilt.raw) == astId(ctx, h.raw):
        return some((body, ub.s[0], ub.s.len, right))

  proc bodyEq(body: Z3String; s: string): Z3Bool =
    ## `body == s`: the parts' comparison where it reads, else the string's.
    inc work
    if work > catLitMaxWork:
      bail = true
      return fl
    let lit = mkString(ctx, s)
    let o = catLitCmp(body, lit, bEq)
    if o.isSome: o.get else: body == lit

  proc match(items: seq[Z3String]; off: int): Z3Bool =
    ## `items[0] ++ items[1] ++ ... == L[off ..]`
    if bail: return fl
    inc work
    if work > catLitMaxWork:
      bail = true
      return fl
    if items.len == 0: return mkBool(ctx, off == L.len)
    var key = $off
    for t in items: key.add ":" & $cast[uint](t.raw)
    if key in memo: return memo[key]
    let h = items[0]
    let rest = items[1 .. ^1]
    proc opaque(): Z3Bool =
      ## RFC-0016 W-41g. A part read as a whole string (a parameter, a
      ## string-valued `substr` of one, `fmt`'s cut of one): it equals one
      ## slice of the literal from `off`, any of them, as a string equality
      ## with that slice. Exact; it does not make the comparison a value
      ## comparison (`sawValue`) on its own.
      result = fl
      for l in 0 .. L.len - off:
        result = result or
          ((h == mkString(ctx, L[off ..< off + l])) and match(rest, off + l))
    if isConcatApp(ctx, h.raw) and padOf(h).isSome:
      # RFC-0016 WIN-F3b. A padded body (`fmtPadTerm`): its fill count is
      # `max(0, w - len(body))`, and `len(body)` is read off the slice the
      # body equals, so each split of the literal is a ground fact (the
      # body's own value comparison, the fill's bytes, the count) and the
      # body's length is never put to the solver. Exact: every split of the
      # literal into fill, body and the rest is tried.
      let (body, fill, w, right) = padOf(h).get
      sawValue = true
      result = fl
      if right:
        for k in 0 .. w:
          if off + k > L.len or (k > 0 and L[off + k - 1] != fill): break
          for m in 0 .. L.len - off - k:
            if k != max(0, w - m): continue
            result = result or (bodyEq(body, L[off + k ..< off + k + m]) and
                                match(rest, off + k + m))
      else:
        for m in 0 .. L.len - off:
          let k = max(0, w - m)
          if off + m + k > L.len: continue
          if L[off + m ..< off + m + k] != repeat($fill, k): continue
          result = result or (bodyEq(body, L[off ..< off + m]) and
                              match(rest, off + m + k))
    elif isConcatApp(ctx, h.raw):
      let (_, parts) = unpackApp(h)
      var next: seq[Z3String]
      for p in parts: next.add wrap[Z3String](ctx, p.raw)
      result = match(next & rest, off)
    elif literalLen(h) >= 0:
      let b = literalStringBytes(h)
      if not b.ok:
        bail = true
        return fl
      if off + b.s.len <= L.len and L[off ..< off + b.s.len] == b.s:
        result = match(rest, off + b.s.len)
      else:
        result = fl
    elif renderOf(h).isSome:
      sawValue = true
      let r = renderOf(h).get
      let most = digitCount(maxMagnitude(r), r.radix) +
                 (if r.signed: 1 else: 0)
      result = fl
      for l in 1 .. most:
        if off + l > L.len: break
        let eq = renderLitEq(ctx, r, L[off ..< off + l])
        if eq.isNone: continue
        result = result or (eq.get and match(rest, off + l))
    elif isIteApp(ctx, h.raw):
      sawValue = true
      let (_, args) = unpackApp(h)
      let c = asZ3Bool(args[0])
      let th = match(@[wrap[Z3String](ctx, args[1].raw)] & rest, off)
      let el = match(@[wrap[Z3String](ctx, args[2].raw)] & rest, off)
      result = (c and th) or ((not c) and el)
    elif isSubstrApp(ctx, h.raw):
      # `str.substr(u, i, n)` of a literal `u` at a numeral `i >= 0`: the
      # prefix of `u[i ..]` of `n` bytes, clamped to `[0, |u| - i]`
      let (_, args) = unpackApp(h)
      let u = wrap[Z3String](ctx, args[0].raw)
      let ub = if literalLen(u) < 0: (ok: false, s: "")
               else: literalStringBytes(u)
      let i = smallNumeral(ctx, args[1].raw)
      if not ub.ok or i.isNone or i.get < 0:
        result = opaque()
        memo[key] = result
        return
      let n = wrap[Z3Int](ctx, args[2].raw)
      let tail = if i.get >= ub.s.len: "" else: ub.s[i.get .. ^1]
      sawValue = true
      result = fl
      for l in 0 .. tail.len:
        if off + l > L.len: break
        if tail[0 ..< l] != L[off ..< off + l]: continue
        let cond =
          if tail.len == 0: tr
          elif l == 0: n <= mkInt(ctx, 0)
          elif l < tail.len: n == mkInt(ctx, l)
          else: n >= mkInt(ctx, l)
        result = result or (cond and match(rest, off + l))
    elif isStringConst(ctx, h.raw):
      result = opaque()
    else:
      bail = true
      return fl
    memo[key] = result
  let eq = match(@[cat], 0)
  if bail or not sawValue: return
  some(if op == bEq: eq else: not eq)

proc renderEndsWith(ctx: Z3Context; r: IntRender; s: string): Z3Bool =
  ## RFC-0016 W-41l. `r`'s rendering is longer than `s` and ends with it:
  ## the last `|s|` bytes of a longer rendering are digits of the magnitude
  ## (a `-` leads), so `|v| mod radix^|s|` is `s` read in the radix, a
  ## leading zero kept, and `len > |s|`.
  let fl = mkBool(ctx, false)
  if s.len == 0: return mkBool(ctx, true)
  let most = digitCount(maxMagnitude(r), r.radix)
  # a longer rendering has at least `|s|` digits, more when unsigned
  if s.len > most or (s.len == most and not r.signed): return fl
  var m = 0'u64
  var p = 1'u64
  var pOver = false   # `radix^|s|` passes 2^64: the residue is `|v|` itself
  for c in s:
    var d = -1
    if c in {'0' .. '9'}: d = ord(c) - ord('0')
    elif r.radix == 16 and not r.upper and c in {'a' .. 'f'}: d = ord(c) - ord('a') + 10
    elif r.radix == 16 and r.upper and c in {'A' .. 'F'}: d = ord(c) - ord('A') + 10
    if d < 0 or d >= r.radix: return fl
    if m > (high(uint64) - uint64(d)) div uint64(r.radix): return fl
    m = m * uint64(r.radix) + uint64(d)
    if pOver or p > high(uint64) div uint64(r.radix): pOver = true
    else: p = p * uint64(r.radix)
  let mag = magnitude(ctx, r, 64)
  let rem = if pOver: mag
            else: wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_bvurem(ctx.raw,
                    mag.raw, bvNumOwned(ctx, $p, 64).raw))
  (renderLen(ctx, r) > mkInt(ctx, s.len)) and
    rbool(ctx, checkedEq(ctx, rem.raw, bvNumOwned(ctx, $m, 64).raw))

proc catSuffixLit*(a, b: Z3String): Option[Z3Bool] =
  ## RFC-0016 W-41l. `a.endsWith(b)` for a literal `b` and an `a` that is a
  ## concatenation (or one part) of literals, registered renderings (INT-57's
  ## and the wide ones), `str.substr`s of a literal at a numeral start (the
  ## zero fills of `fmt`), string constants and `ite`s over such
  ## concatenations, as a formula over the parts' values; `none` otherwise,
  ## and when no part is a value (the string lowering's own case).
  ##
  ## `catLitCmp` read left to right; a suffix is read right to left: `items
  ## ends with L[0 ..< rem]` is, for its last part `h`, either `h` is at least
  ## `rem` long and ends with all of it, or `h` is shorter and equals the
  ## piece of `L` that ends at `rem`, the parts before it ending with the
  ## rest. Exact for every value.
  let ctx = a.ctx
  if literalLen(b) < 0 or literalLen(a) >= 0: return
  let lb = literalStringBytes(b)
  if not lb.ok or lb.s.len > catLitMaxLen: return
  let L = lb.s
  let tr = mkBool(ctx, true)
  let fl = mkBool(ctx, false)
  var sawValue = false
  var bail = false
  var work = 0
  var memo = initTable[string, Z3Bool]()
  proc match(items: seq[Z3String]; rem: int): Z3Bool =
    ## `items[0] ++ ... ++ items[^1]` ends with `L[0 ..< rem]`
    if bail: return fl
    if rem == 0: return tr
    inc work
    if work > catLitMaxWork:
      bail = true
      return fl
    if items.len == 0: return fl
    var key = $rem
    for t in items: key.add ":" & $astId(ctx, t.raw)
    if key in memo: return memo[key]
    let h = items[^1]
    let init = items[0 ..< items.len - 1]
    proc piece(s: string): Z3Bool =
      ## the last part is the literal `s`
      if s.len >= rem: (if s.endsWith(L[0 ..< rem]): tr else: fl)
      elif L[rem - s.len ..< rem] == s: match(init, rem - s.len)
      else: fl
    if isConcatApp(ctx, h.raw):
      let (_, parts) = unpackApp(h)
      var next = init
      for p in parts: next.add wrap[Z3String](ctx, p.raw)
      result = match(next, rem)
    elif literalLen(h) >= 0:
      let bs = literalStringBytes(h)
      if not bs.ok:
        bail = true
        return fl
      result = piece(bs.s)
    elif renderOf(h).isSome:
      sawValue = true
      let r = renderOf(h).get
      let most = digitCount(maxMagnitude(r), r.radix) +
                 (if r.signed: 1 else: 0)
      result = renderEndsWith(ctx, r, L[0 ..< rem])
      for l in 1 .. min(most, rem):
        let eq = renderLitEq(ctx, r, L[rem - l ..< rem])
        if eq.isNone: continue
        result = result or (eq.get and match(init, rem - l))
    elif wideOf(h).isSome:
      sawValue = true
      let r = wideOf(h).get
      result = wideEndsWith(ctx, r, L[0 ..< rem])
      for l in max(1, r.dLo) .. min(r.dHi, rem):
        result = result or
          (wideLitEq(ctx, r, L[rem - l ..< rem]) and match(init, rem - l))
    elif isIteApp(ctx, h.raw):
      sawValue = true
      let (_, args) = unpackApp(h)
      let c = asZ3Bool(args[0])
      let th = match(init & @[wrap[Z3String](ctx, args[1].raw)], rem)
      let el = match(init & @[wrap[Z3String](ctx, args[2].raw)], rem)
      result = (c and th) or ((not c) and el)
    elif isSubstrApp(ctx, h.raw):
      # `str.substr(u, i, n)` of a literal `u` at a numeral `i >= 0`: the
      # prefix of `u[i ..]` of `n` bytes, clamped to `[0, |u| - i]`
      let (_, args) = unpackApp(h)
      let u = wrap[Z3String](ctx, args[0].raw)
      let ub = if literalLen(u) < 0: (ok: false, s: "")
               else: literalStringBytes(u)
      let i = smallNumeral(ctx, args[1].raw)
      if not ub.ok or i.isNone or i.get < 0:
        bail = true
        return fl
      let n = wrap[Z3Int](ctx, args[2].raw)
      let tail = if i.get >= ub.s.len: "" else: ub.s[i.get .. ^1]
      sawValue = true
      result = fl
      for l in 0 .. tail.len:
        let cond =
          if tail.len == 0: tr
          elif l == 0: n <= mkInt(ctx, 0)
          elif l < tail.len: n == mkInt(ctx, l)
          else: n >= mkInt(ctx, l)
        result = result or (cond and piece(tail[0 ..< l]))
    elif isStringConst(ctx, h.raw):
      # a whole string: at least `rem` long and ending with it, or one of
      # the shorter pieces of `L` ending at `rem`
      result = endsWith(h, mkString(ctx, L[0 ..< rem]))
      for l in 0 ..< rem:
        result = result or
          ((h == mkString(ctx, L[rem - l ..< rem])) and match(init, rem - l))
    else:
      bail = true
      return fl
    memo[key] = result
  let res = match(@[a], L.len)
  if bail or not sawValue: return
  some(res)

proc resetStringSupport*() =
  ## The per-run reset of the split registry. `notInFormOverride` is a test
  ## hook and `linkedNotInForm` a probe of the linked Z3 (the same in every
  ## run), so neither is reset.
  indexSplits = @[]                      ## RFC-0005 S8ag: reset indexof splits
  indexSplitOf = (ctx: Z3Context(nil), ids: initTable[int, int]())  ## RFC-0005 S8ag
  indexSplitCounter = 0                  ## RFC-0005 S8ag: reset split fresh-name counter
  intRenders = initTable[uint, IntRender]()  ## RFC-0016 INT-57: the run's renderings
  hexRenders = initTable[int, HexRender]()  ## RFC-0016 HRV-73d: the run's `toHex(s)`
  wideRenders = initTable[int, WideRender]()  ## RFC-0016 W-41l: the run's wide renderings

# RFC-0016 S8ck-r (INF-04): this module's per-thread state goes back to
# default on `releaseSymexThreadState` (src/nelli/thread_state.nim), so
# a thread that exits leaks none of it. A threadvar added to this module
# is named here, or tsymex_0016_s8ckr_threadstate_audit fails.
import ../thread_state

proc releaseThreadState() {.nimcall, gcsafe, raises: [].} =
  releaseToDefault(indexSplits, indexSplitOf, indexSplitCounter,
    notInFormOverride, linkedNotInForm, intRenders, hexRenders, wideRenders)

registerThreadStateRelease(releaseThreadState)
