## RFC-0016 K4c (section 8.1) -- the stdlib-body axis: one row per stdlib
## routine, type or facet the walker treats specially, keyed by
## `<module>.<name>` (`math.floorDiv`, `system.+%`, `tables.OrderedTable`) or
## `<module>.<name>/<facet>` (`sets.HashSet/iterationOrder`). Z3-free; imports
## the admission machinery, the error kinds and the check-option vocabulary.
##
## What a row says, by site:
##   * `ssBodyWalk`: the routine is walked by its Nim body, and the row carries
##     its CHECK-OPTION DELTA: `exercises`, the checks the body's operations can
##     trip. A stdlib routine's options are not the SUT's: `math.nim` pushes
##     `checks: off` over nearly all of std/math (PRC-09), so a routine there
##     runs unchecked in a build that checks. The walker reads the module's
##     push (`check_options.routineChecks`) and the row together:
##       - an option the push turns off that the body does not exercise changes
##         nothing, and is no deviation;
##       - `overflowChecks` (which Nim's zero-divisor check belongs to) that the
##         body exercises is modelled: the body is walked under the unchecked
##         arithmetic (`asUnchecked`, signed overflow and `x div 0` are
##         `ArithTrap`s), the same model a `--overflowChecks:off` build gets;
##       - any other option the push turns off AND the body exercises, and any
##         routine with no row, declines (`feCheckOption`) as before.
##     The row is read only for a routine whose options deviate from the model:
##     a routine with no deviation is walked, row or no row.
##     The same site covers every path that walks a stdlib body: a call
##     (`parseCalleeImpl`), a proc taken as a value (`parseProcAsValue`) and an
##     inlined iterator (W3-z P3); an iterator's key is
##     `<module>.<name>/iterator`, distinct from a proc of the same name.
##   * `ssCallSwitch`, `ssInfix`: the unsigned operators (`+%` ...) are `system`
##     routines over `cast[uint]`, not magics. A hand-written arm models them
##     (`parseUnsignedOp`); the arm is dispatched through `dispatchMagic`, which
##     checks it against this table (K4a-dispatch moved them here).
##   * `ssType`: the type bridge's catch-all for a stdlib generic object
##     (W-47). A row names the heads that decline; any other stdlib generic
##     object is the table's absent case, with the same kind.
##   * `ssFacet`: a property of a stdlib routine the walker cannot model,
##     refused `iNever` with the reason (STY-02, STY-06, AUD-11). The site that
##     declines because of it names the cell.
import std/options
import ./admission
import ./errorkind
import ./axis_key
import ./buildprofile
import ./stdlib_ledger

type
  StdlibSite* = enum
    ssBodyWalk    ## a call, a proc value or an inlined iterator: walked by body
    ssCallSwitch  ## the stdlib call switch (`dispatchMagic` site)
    ssInfix       ## the unsigned operators spelled infix (`dispatchMagic` site)
    ssType        ## `classifyType`'s catch-all for a stdlib generic object
    ssFacet       ## a property the walker declines; the declining site names it
    ssFloatCall   ## a float-first `std/math` call, intercepted by name and
                  ## lowered by `lowerMathCall` (never walked by body)
    ssNameCall    ## an integer `std/math` call intercepted by name and
                  ## lowered by a hand-written arm (`parseCeilDiv`), never
                  ## walked by body

  StdlibBody* = object
    exercises*: set[CheckOption]
      ## The checks the routine's body can trip (its check-option delta).
      ## Empty for a row that is not walked by body.
    deltaKnown*: bool
      ## `exercises` was worked out for this body. A ledger row (the corpus's
      ## walked routines, `stdlib_ledger`) says only that the body is walked
      ## where no option deviates; under a push it keeps declining.

  StdlibRow = AxisRow[StdlibSite, StdlibBody]

func walked(key, note: string; exercises: set[CheckOption]): StdlibRow =
  (key, modelled[StdlibSite, StdlibBody](
    StdlibBody(exercises: exercises, deltaKnown: true), {ssBodyWalk}, note,
    elsewhere = some(feUnsupportedOp)))

func unsignedOp(key, note: string): StdlibRow =
  (key, modelled[StdlibSite, StdlibBody](StdlibBody(), {ssCallSwitch, ssInfix},
                                          note,
                                          elsewhere = some(feUnsupportedOp)))

func walkedAndNamed(key, note: string): StdlibRow =
  ## A routine walked by its body whose type-argument call is also lowered by
  ## name (`none(T)`: its argument is a type, which a body walk cannot bind).
  (key, modelled[StdlibSite, StdlibBody](
    StdlibBody(exercises: {}, deltaKnown: true), {ssBodyWalk, ssNameCall},
    note, elsewhere = some(feUnsupportedOp)))

func declinedType(key, note: string): StdlibRow =
  (key, refused[StdlibSite, StdlibBody](some(feUnsupportedParamType), note))

func declinedIterator(key, note: string): StdlibRow =
  (key, refused[StdlibSite, StdlibBody](some(feUnsupportedExprKind), note))

func neverFacet(key, note: string; why: NeverReason;
                kind = feUnsupportedOp): StdlibRow =
  (key, refused[StdlibSite, StdlibBody](some(kind), note, intent = iNever,
                                         never = why))

func floatModelled(name, note: string): StdlibRow =
  ("math." & name, modelled[StdlibSite, StdlibBody](StdlibBody(),
    {ssFloatCall}, note, elsewhere = some(feUnsupportedOp)))

func libmModelled(name, cName, points: string;
                  operand = "operand"): StdlibRow =
  ## RFC-0016 PRC-41b part 2. The row of a libm function `libmCall`
  ## lowers: C `cName` (`<cName>f` for float32), exact at the Annex F
  ## `points`, a free value confirmed natively elsewhere.
  floatModelled(name, "C `" & cName & "` (importc, `" & cName & "f` for " &
    "float32): exact at C Annex F's points (" & points & "), a free value " &
    "elsewhere whose SAT model is confirmed by running `" & name & "` in " &
    "the binary on the model's " & operand & " (`libmCall`, " &
    "`familyAbstractionCheck`); an unconfirmed SAT is `sxUnknown` " &
    "(`libmUnconfirmed`)")

func libmComposedRow(name, body, parts: string): StdlibRow =
  ## RFC-0016 PRC-41b part 2. The row of a `std/math` routine that is a
  ## composition of libm rows: lowered as its body (`libmComposed`), IEEE
  ## operations in round-to-nearest-even around the modelled `parts`.
  floatModelled(name, body & ": the body itself, IEEE operations " &
    "(round-to-nearest-even) around the modelled " & parts & " " &
    "(`libmComposed`), so exact wherever they are: at their C Annex F " &
    "points, and elsewhere once each part's free value is confirmed by " &
    "running it in the binary (`familyAbstractionCheck`); an unconfirmed " &
    "SAT is `sxUnknown` (`libmUnconfirmed`)")

func loweredByName(key, note: string): StdlibRow =
  (key, modelled[StdlibSite, StdlibBody](StdlibBody(), {ssNameCall}, note,
                                          elsewhere = some(feUnsupportedOp)))

func checkDeclined(key, note: string): StdlibRow =
  (key, refused[StdlibSite, StdlibBody](some(feCheckOption), note))

const ovf = {coOverflow}

const explicitRows: seq[StdlibRow] = @[
  # PRC-09. std/math pushes `checks: off` from math.nim:157. Each body below
  # is integer arithmetic: the only check it can trip is `overflowChecks`
  # (the signed `-`, `+`, `div`, `mod` and `dec`, and the zero divisor).
  walked("math.isPowerOfTwo",
    "math.nim:324: `(x > 0) and ((x and (x - 1)) == 0)`; `x - 1` is the only " &
    "signed operation", ovf),
  walked("math.floorDiv",
    "math.nim:860: `x div y`, `x mod y`, `result.dec 1`: overflow and the " &
    "zero divisor", ovf),
  walked("math.floorMod",
    "math.nim:880: `x mod y`, `result += y`: overflow and the zero divisor",
    ovf),
  walked("math.euclDiv",
    "math.nim:897: `x div y`, `x mod y`, `dec`/`inc result`: overflow and " &
    "the zero divisor", ovf),

  # K4a-dispatch noted these are `system` routines, not magics. Their arm is
  # unchanged (`parseUnsignedOp`); the rows moved here from `magicAxis`.
  unsignedOp("system.+%",
    "`+%` (system/arithmetics.nim): a `system` routine over `cast[uint]`; " &
    "add on the operands as unsigned (S8cb, `parseUnsignedOp`)"),
  unsignedOp("system.-%",
    "`-%` (system/arithmetics.nim): a `system` routine over `cast[uint]`; " &
    "subtract on the operands as unsigned (S8cb, `parseUnsignedOp`)"),
  unsignedOp("system.*%",
    "`*%` (system/arithmetics.nim): a `system` routine over `cast[uint]`; " &
    "multiply on the operands as unsigned (S8cb, `parseUnsignedOp`)"),
  unsignedOp("system./%",
    "`/%` (system/arithmetics.nim): a `system` routine over `cast[uint]`; " &
    "divide on the operands as unsigned (S8cb, `parseUnsignedOp`)"),
  unsignedOp("system.%%",
    "`%%` (system/arithmetics.nim): a `system` routine over `cast[uint]`; " &
    "remainder on the operands as unsigned (S8cb, `parseUnsignedOp`)"),
  unsignedOp("system.<%",
    "`<%` (system/arithmetics.nim): a `system` routine over `cast[uint]`; " &
    "less-than on the operands as unsigned (S8cb, `parseUnsignedOp`)"),
  unsignedOp("system.<=%",
    "`<=%` (system/arithmetics.nim): a `system` routine over `cast[uint]`; " &
    "less-or-equal on the operands as unsigned (S8cb, `parseUnsignedOp`)"),
  # PRC-34 (S8cp-r step 5). System's generic `==` on two tuples or objects:
  # the record arm walks its instance for a record with a non-atom field
  # (`isSystemRecordEq`), so each field compares with the `==` the compiler
  # resolved through `mixin`, a user's included.
  walked("system.==",
    "system.nim:1957: `for a, b in fields(x, y): if a != b: return false`, " &
    "unrolled per field in the instance; each field's `==` is its own call " &
    "with its own row, and the body itself does no arithmetic", {}),

  # PRC-STR-b (W-34). system's generic `$` of a seq, array, set, tuple and
  # object is ordinary code (`collectionToString`, `addQuoted`, `fields`
  # unrolled per field in the instance), walked as a routine so the text is
  # the native one. Strings are appended and `len` is read: no arithmetic
  # check of its own; each element's `$` is its own call with its own row.
  walked("dollars.$",
    "dollars.nim:119..147: `collectionToString` and the tuple `$` append " &
    "`addQuoted` of each element to a string; no arithmetic", {}),
  walked("dollars.collectionToString",
    "dollars.nim:100: the `{`/`@[`/`[` prefix, each element through " &
    "`addQuoted` separated by \", \", then the suffix; the element loop's " &
    "index steps are the only signed arithmetic", ovf),
  walked("system.addQuoted",
    "system.nim:2704: a string element is quoted and escaped byte by byte " &
    "(`addEscapedChar`'s printable range, `\\x` and two hex digits for the " &
    "rest), a char the same between single quotes, any other `T` through " &
    "its `$`; the byte loop's index steps are the signed arithmetic", ovf),
  walked("objectdollar.$",
    "objectdollar.nim:5: `$` of an object, `fields` unrolled per field in " &
    "the instance, each field through `addQuoted`", {}),

  # PRC-CTR (W-38). `intToStr` (strutils.nim:1136): `$abs(x)`, then `'0' &
  # result` up to `minchars` characters and a leading '-'. The only check it
  # can trip is `overflowChecks` (`abs(low(int))`); strutils pushes no
  # `checks: off`.
  walked("strutils.intToStr",
    "strutils.nim:1136: `result = $abs(x)`, `result = '0' & result` for `1 .. " &
    "minchars - len(result)`, `result = '-' & result` for a negative `x`; " &
    "`abs(low(int))` is the one overflow", ovf),

  # PRC-STDROWS (W-36b). The calls PRC-DEF named, walked by their compiler
  # bodies. None of these modules pushes `checks: off`, so a row's delta is
  # the checks its body can trip, kept for a toolchain that does.
  walked("parseutils.parseHex",
    "parseutils.nim:159 / :812: `output = output shl 4 or T(ord(s[i]) - " &
    "ord('0'))` per hex digit, a `case` over char ranges, `inc(i, 2)` past a " &
    "`0x` / `#` prefix; `shl` wraps, the conversion to `T` does not narrow " &
    "a digit, and nothing else is signed arithmetic", ovf),
  walked("system.cmp",
    "system.nim:876: `cmp[T]` is `x == y`, `x < y`, then 0 / -1 / 1, with " &
    "the `==` and `<` the instance resolved; the string overload is its own " &
    "routine (`system.cmp/string`)", {}),
  neverFacet("system.cmp/string",
    "system.nim:2215: `cmp(x, y: string)` is `nimCmpMem` over the shorter " &
    "length (a `memcmp`), then `x.len - y.len`; the magnitude of a `memcmp` " &
    "result is the C library's (the doc says so), so only its sign is " &
    "specified: a result compared with 0 is exact (the comparison is " &
    "`<`/`<=`/`==` on the strings, PRC-STRLIB), as is the value where the " &
    "shorter string is a prefix of the longer (`x.len - y.len`, W-36e); " &
    "any other use past a differing byte declines", nrPlatform),
  walked("algorithm.sorted",
    "algorithm.nim:431: `result = newSeq`, a copy of `a`, then `sort(result, " &
    "cmp, order)`: exact for a seq of concrete length; the comparator is " &
    "called as the proc value it is", ovf),
  walked("algorithm.sort",
    "algorithm.nim:376: a bottom-up merge sort (`mergeAlt`) over the " &
    "`while s < n` / `while m >= 0` loops: exact where the length is " &
    "concrete, so the loops close; a symbolic length meets the loop unwind " &
    "bound (`algorithm.sort/symbolicLength`), except over a scalar by " &
    "`cmp`, modelled at any length (W-36i, `lowerHofOrder`), over an " &
    "`int` by a `mod`/`div` key (W-36j), over a `string` (W-36k; a " &
    "`cmp` lambda too, W-36l) and over a float (W-36m: modelled where no " &
    "element is a NaN; where one is, its place is the merge's and depends " &
    "on the values, so that arm is walked where the length is one value " &
    "on the path and declines by `algorithm.sort/symbolicLength` where " &
    "not)", ovf),
  # RFC-0016 W-36f: `isSorted` had no row (`feUnadmitted`).
  walked("algorithm.isSorted",
    "algorithm.nim:507: `result = true`, then `cmp(a[i], a[i+1]) * order > " &
    "0` over the adjacent pairs, `return false` at the first: exact where " &
    "the length is concrete (the loop unrolls, a string comparator read by " &
    "its sign, W-36e); a symbolic length meets the loop unwind bound, " &
    "except over a scalar or a `string` by `cmp`, modelled at any length " &
    "(W-36i, W-36k); the " &
    "`isSorted(a, order)` overload (algorithm.nim:534) passes `system.cmp[T]`",
    ovf),
  walked("algorithm.*",
    "algorithm.nim:55: `x * order` is `(x xor y) - y` with `y = ord(order) - " &
    "1`, the sign flip of a comparator's result: `-low(int)` overflows", ovf),
  walked("algorithm.mergeAlt",
    "algorithm.nim:329: the merge of two runs by `cmp(a[m], a[m+1]) * " &
    "order`: the product overflows for a comparator that returns " &
    "`low(int)` under `Descending`", ovf),
  walked("strutils.align",
    "strutils.nim:1382: `newString(count)`, then `result[i] = padding` for " &
    "the spaces and `result[i] = s[i - spaces]` for the string, one byte " &
    "each", ovf),
  walked("strutils.alignLeft",
    "strutils.nim:1409: `newString(count)`, the slice assignment `result[0 " &
    ".. s.len - 1] = s` (modelled, `parseStrSliceAssign`) and `result[i] = " &
    "padding` for the rest", ovf),
  # RFC-0016 W-36f: lowered by name (`parseFormatFloatCall`), exact at
  # every finite value (W-41k); `strutils.formatFloat/window` names the rest.
  loweredByName("strutils.formatFloat",
    "strutils.nim:2582: `formatBiggestFloat(f, format, precision, " &
    "decimalSep)`; lowered by name as that routine is"),
  loweredByName("strutils.formatBiggestFloat",
    "strutils.nim:2506: C's `snprintf` with `%#.*g`, `%#.*f`, `%#.*e` " &
    "(`ffDefault`, `ffDecimal`, `ffScientific`) at a precision of 0 or " &
    "more, `%g`, `%f`, `%e` at -1, then each `.` replaced by `decimalSep`: " &
    "the digits are the exact binary value rounded half to even (W-41h/" &
    "W-41i's `fmtScaledRound` and `fmtSciRound`, glibc's `1.e+03` carry " &
    "kept), a NaN `nan` or `-nan` by its sign bit (a fresh choice, " &
    "replayed); exact inside `strutils.formatFloat/window`"),

  # PRC-GEN (PRC-42). `std/options.Option` for a value type is the object
  # `(val: T, has: bool)`; its routines are walked by their bodies. The ledger
  # holds `some`, `get`, `isSome`, `isNone`; the rows below add the rest of
  # the surface the pins exercise, and `none`, whose type argument is
  # lowered by name.
  walkedAndNamed("options.none",
    "options.nim:144: `Option[T]()`, the zero pair (`has` false); the " &
    "typedesc form is lowered by name (`zeroValueForType`), the generic " &
    "form walked"),
  walked("options.option",
    "options.nim:104: `Option[T](has: true, val: val)` for a value type", {}),
  walked("options.==",
    "options.nim: both none, or both some with equal values; a `none`'s " &
    "`val` is not compared", {}),


  # W-47 (B-11, HRV-62). The stdlib generic objects the type bridge declines,
  # by row instead of by the bare catch-all. Open precision (`iModel`).
  (key: "options.Option", row: modelled[StdlibSite, StdlibBody](StdlibBody(),
    {ssType},
    "`Option[T]` of a value type is the object `(val: T, has: bool)`, read " &
    "as a user generic object (`userGenericObjectImpl`) and walked by " &
    "`options`' own bodies",
    elsewhere = some(feUnsupportedParamType))),
  # RFC-0016 PRC-STRLIB-b (W-41b). `a .. b` builds system's `HSlice[T, U]`,
  # the plain object `(a: T, b: U)`; `toSeq(a .. b)` reads its `len` and its
  # fields.
  (key: "system.HSlice", row: modelled[StdlibSite, StdlibBody](StdlibBody(),
    {ssType},
    "`HSlice[T, U]` is the plain object `(a: T, b: U)`, read as a user " &
    "generic object (`userGenericObjectImpl`) and walked by system's own " &
    "`..` and `len` bodies",
    elsewhere = some(feUnsupportedParamType))),
  walked("system...",
    "system.nim: `a .. b` is `HSlice[T, U](a: a, b: b)`", {}),
  walked("system.len",
    "system.nim:1459: `len` of an `HSlice` is `max(b - a + 1, 0)`; the " &
    "container overloads are magics", {}),
  declinedType("options.Option/pointerT",
    "an `Option` of a pointer type (`ref`, `ptr`, `pointer`, `proc`): Nim " &
    "stores `none` as `nil` in a one-field object (`when T is SomePointer`), " &
    "not the `(val, has)` pair a value type's `Option` is, which is walked"),
  # RFC-0016 PRC-42b. Both are the `itTable` map the `Table` model is, with
  # a flavor (`TabFlavor`): lookup, store, `del`, `len`, `hasKey` and a
  # `for` over the keys are the Table's; insertion order is not modelled (a
  # `for` over two or more entries is replay-gated, as a Table's hash order).
  (key: "tables.OrderedTable", row: modelled[StdlibSite, StdlibBody](StdlibBody(),
    {ssType},
    "`OrderedTable[K, V]` is the `Table` map (`itTable`, flavor " &
    "`tfOrdered`); a local's insertion order is modelled (PRC-42h: iteration, " &
    "`$` and `==` of int or string entries are exact); a " &
    "top-level parameter's witness is rendered (PRC-42d)",
    elsewhere = some(feUnsupportedParamType))),
  (key: "tables.CountTable", row: modelled[StdlibSite, StdlibBody](StdlibBody(),
    {ssType},
    "`CountTable[K]` is `Table[K, int]` (flavor `tfCount`) holding only " &
    "non-zero counts: `t[k]` of an absent key is 0, `inc` and `t[k] = v` " &
    "store, or remove at 0; (PRC-42f) `t[k] = v` of a negative count raises, " &
    "`==`, `$` (up to one entry), `merge`, `toCountTable` (an array " &
    "literal or a seq variable), and `largest`/`smallest` of a unique " &
    "extreme are exact; a tie (the slot order), `sort` and a `$` of two or " &
    "more entries are not modelled",
    elsewhere = some(feUnsupportedParamType))),
  # RFC-0016 PRC-42c. A `Deque[T]` is the seq of its elements front to back
  # (`seqDeque`): `addLast` is an add, `addFirst` an insert at 0, `popFirst`
  # reads index 0 and removes it, `popLast` is a pop; an empty one raises
  # `IndexDefect`. Its ring buffer (`head`, `tail`, the power-of-two
  # capacity) is not observable from the API, so it is not modelled; a
  # Deque PARAMETER is its seq witness (PRC-42f).
  (key: "deques.Deque", row: modelled[StdlibSite, StdlibBody](StdlibBody(),
    {ssType},
    "`Deque[T]` is the seq of its elements front to back: `addFirst`, " &
    "`addLast`, `popFirst`, `popLast`, `peekFirst`, `peekLast`, `[]`, " &
    "`[]=`, `len`, `==`, `clear` and a `for` are exact, and (PRC-42d) `in` " &
    "(int, bool, string elements), `$` (int, bool, string, char elements), " &
    "`toDeque` of an array literal or a seq variable, `shrink` of literal " &
    "counts and (PRC-42f) a top-level parameter, and (PRC-42g) `mitems`; " &
    "`hash` is not modelled",
    elsewhere = some(feUnsupportedParamType))),

  # W3-z P3b / P15 / P17. The system counting iterators are keyed
  # `<name>/iterator` (P3). Over an `int`-like counter, and over an `uint`,
  # `uint32` or `uint64` counter with a literal step, the `for` loop is
  # modelled by its own arm (`dsl_parser`, beside `..`), which never reaches
  # this key. What does: a variable step over an unsigned counter (the
  # generic body's `inc(res, step)` converts the step to the counter's type)
  # and a counter outside the ordinal types, which step with `cast[T](res)`
  # (an unsupported expression kind) inside a loop the unwind bound does not
  # close, and decline. The row names that instead of leaving it to "absent".
  declinedIterator("system.countup/iterator",
    "iterators_1.nim `countup` over an unsigned counter with a variable step, " &
    "or a counter outside the ordinal types: the body steps with " &
    "`cast[T](res)` / `inc(res, step)` over a generic type, which the " &
    "walker does not support (nnkCast), inside a loop the unwind bound " &
    "does not close; open precision"),
  declinedIterator("system.countdown/iterator",
    "iterators_1.nim `countdown` over an unsigned counter with a variable " &
    "step, or a counter outside the ordinal types: the body steps with " &
    "`cast[T](res)` / `dec(res, step)` over a generic type, which the " &
    "walker does not support (nnkCast), inside a loop the unwind bound " &
    "does not close; open precision"),

  # STY-02 (C-13): iteration order is the hash order, which depends on the
  # build (Nim version, `-d:nimStringHash2`, `-d:nimPreviewHashRef`).
  neverFacet("tables.Table/iterationOrder",
    "native order is hash order, build-sensitive; the walker enumerates one " &
    "order, stamps `feTableIterOrder` and is trusted only after in-process " &
    "replay", nrPlatform, feTableIterOrder),
  neverFacet("sets.HashSet/iterationOrder",
    "native order is hash order, build-sensitive; iteration over a HashSet " &
    "declines", nrPlatform, feUnsupportedStmtKind),

  # AUD-11 (S8au, S8aw): the `L`-against-`indexof` link covers native terms
  # only; `find`/`rfind` no longer emit `seq.last_indexof` or `str.indexof`.
  # A coverage note, not a decline: `rfind` is decided (pinned exact).
  neverFacet("strutils.rfind/indexofLink",
    "the S8aw link between `L` and `indexof` covers native terms only; the " &
    "walker emits neither `seq.last_indexof` nor `str.indexof` for `rfind` " &
    "and `find`; a coverage note, no wrong verdict", nrByDesign),

  # PRC-STRLIB (W-41). `strutils.split` of a literal receiver is folded by
  # Nim's own `split` (exact by construction); of a symbolic one its part
  # count is unbounded.
  neverFacet("strutils.split/symbolicReceiver",
    "`split` of a receiver that is not a literal: the parts are a symbolic-" &
    "length seq of strings, each free of the separator, which needs a " &
    "universal quantifier over the seq (a string-solver hang risk). A " &
    "literal separator is unrolled to 6 parts through `str.indexof` " &
    "(PRC-STRLIB-c, exact while the receiver has fewer separators; the " &
    "paths past 6 parts are a fresh seq on a tainted path); a separator " &
    "that is not a literal declines; a set of chars is the same 6 parts " &
    "over a fresh part, separator and remainder per step with a char-class " &
    "regex (PRC-STRLIB-e; a min over `indexof` hung Z3); a literal receiver " &
    "is folded by Nim's own `split`", nrTheory, seZ3StringIncomplete),

  # PRC-STRLIB-b (W-41b). `splitWhitespace` of a literal receiver is folded
  # by Nim's own routine; of a symbolic one its part count is unbounded.
  neverFacet("strutils.splitWhitespace/symbolicReceiver",
    "`splitWhitespace` of a receiver that is not a literal: the parts are " &
    "unrolled to 4 over fresh pre/core/post strings (PRC-STRLIB-d, exact up " &
    "to 4 parts, a tainted path past them); with a literal `maxsplit` the " &
    "part numbered `maxsplit` is the rest of the receiver from its first " &
    "byte, trailing whitespace kept (PRC-STRLIB-e); a `maxsplit` that is " &
    "not a literal declines; a literal receiver is folded by Nim's own " &
    "`splitWhitespace`", nrTheory, seZ3StringIncomplete),

  # PRC-STRLIB (W-41). `cmp[T]` (system.nim:876) is `==` then `<` on the
  # operands, so it is exact at every type whose operators are; the string
  # overload is `memcmp`'s value (the `system.cmp/string` facet). `binarySearch`
  # calls it.
  walked("algorithm.binarySearch",
    "algorithm.nim:167: a halving loop over `(result + b) shr 1` and " &
    "`result or step`; the signed `+` is the one overflow", ovf),
  walked("strformat.formatValue",
    "strformat.nim:493, 595: the `SomeInteger` and `string` overloads that " &
    "`fmt` and `&` expand to: `result.add $value` for an empty specifier, " &
    "the standard-format-specifier layout otherwise", ovf),
  # PRC-STRLIB-d (W-41d). A literal specifier of an integer or a string is
  # read at parse time (Nim's own `parseStandardFormatSpecifier`) and laid out
  # from `$n`, `substr` and `&`, not walked from `formatInt`.
  neverFacet("strformat.formatValue/specifier",
    "a format specifier the `fmt`/`&` lowering does not read: a width above " &
    "64 (the pad is a prefix of a literal that wide), " &
    "or any value that is not an integer, a " &
    "float, a string, a bool or an enum. An integer's width, alignment, " &
    "fill, sign, zero pad and radix (`d`, `x`, `X`, `o`, `b`, `#`), the " &
    "width, alignment and precision of a string, a bool or an enum, a float " &
    "of type `f`/`F` at every magnitude and a precision 0 to 32 " &
    "(`formatFloat`'s `%#.<p>f`: the exact value rounded half to even, " &
    "W-41h; W-41j: a wide `N` below 2^53, the integer `m << e` above), of type `e`/`E` and `g`/`G` " &
    "or none at every finite magnitude and a precision 0 to 32 (`%#.<p>e`, " &
    "`%g`, `%#.<P>g`, W-41i; W-41k: a 128-bit `N` above precision 16, the " &
    "integer `m << e` divided by `10^k` from 2^63, `m * 5^j` at 896 bits " &
    "below 2^-100), and a float " &
    "precision above 32 (a `RangeDefect`) are exact (PRC-STRLIB-d, -e and " &
    "-f)", nrTheory),
  neverFacet("strformat.alignString/nonAscii",
    "a string precision above 64 over a string with a byte above 0x7f: " &
    "the bytes kept are `runeOffset` of the precision, which the model " &
    "unrolls up to 64 runes; past it the path through such a byte is " &
    "tainted (a fresh count), never read. `alignString`'s count " &
    "(`runeLen` where `validateUtf8` holds, else the byte length) and a " &
    "precision up to 64 are exact on every byte string (W-41g)",
    nrTheory, seZ3StringIncomplete),
  walked("strformat.alignString",
    "strformat.nim:339: `result = s` for a zero `minimumWidth` (the empty " &
    "specifier); otherwise `validateUtf8` / `runeLen` over the string and " &
    "`repeat`, whose loops decline past the unwind bound", ovf),
  neverFacet("strutils.%/formatString",
    "`formatstr % args` (`strutils.%`, `format`, `addf`) interprets its " &
    "format string: a loop over `$#`, `$N`, `$name` and `${name}` that " &
    "raises `ValueError` on a bad one, so the result is a function of the " &
    "format's text, not of a fixed operation on the operands; no exact model " &
    "is built for it and the call declines (`fmt`/`&`, which expand to " &
    "`formatValue` calls at compile time, are exact)", nrByDesign),
  neverFacet("strutils.parseFloat/decimalConversion",
    "`parseFloat` (parseutils.nim `parseBiggestFloat`) reads a decimal " &
    "string into the nearest double; SMT-LIB's string theory has no " &
    "string-to-float conversion and the correctly rounded decimal-to-binary " &
    "map has no closed form in the FP theory", nrTheory,
    seUnsupportedStringOp),

  # STY-06: what the walker cannot model of the stdlib, one `never` cell each.
  neverFacet("algorithm.sort/symbolicLength",
    "sorting a symbolic-length sequence by an arbitrary comparator has no " &
    "closed form in the theory (HRV-105): the output is a permutation of " &
    "the input ordered by a relation that need not be a total order; a seq " &
    "of an integer kind or `bool` by `system.cmp` is modelled at any length " &
    "(W-36i: the stable rank, `lowerHofOrder`), as is `isSorted` of a " &
    "float and an `int` seq by a key comparator `cmp(f(x), f(y))`, `f` a " &
    "`mod`/`div` by literals (W-36j), and a seq of `string` by `cmp` " &
    "(W-36k), and a float `sort`/`sorted` off the NaN path (W-36m; a " &
    "NaN's place is the merge's, so a free-length NaN arm declines here " &
    "by name, unwalked: feUnsupportedOp), and a tuple of `int`, `bool`, " &
    "`string` or float fields by `cmp` (W-36n, lexicographic); any other " &
    "comparator or key, any other compound element, and any other `sort`, " &
    "`sorted` or `isSorted` is walked by body, exact at a concrete length, " &
    "a symbolic length declining at the walker's loop unwind (`maxLoopUnwind`)",
    nrTheory),
  neverFacet("strutils.formatFloat/window",
    "`formatFloat`/`formatBiggestFloat` outside the window their digits are " &
    "computed in (RFC-0016 W-36f): since W-41j/W-41k every finite value " &
    "and a precision up to 32 is exact in every mode, so what is left is " &
    "a `decimalSep` that is neither a literal nor a variable (a variable " &
    "is the text's point piece, W-36n; a variable format or precision " &
    "is the case split over its literal values, W-36h)",
    nrTheory),
  neverFacet("typedthreads.createThread/concurrency",
    "concurrency inside the SUT: a second thread's interleaving is not a " &
    "path the walker enumerates (HRV-105); `createThread` is a walker fault " &
    "today (W-19b)", nrTheory),
  neverFacet("unicode.toLower/fullCaseFold",
    "full Unicode case folding is not modelled (HRV-105); the string model " &
    "is byte-faithful (Cluster S)", nrTheory)]

# PRC-09 (RFC section 8.1). std/math pushes `checks: off` from math.nim:157 to
# its `{.pop.}` at math.nim:1116. Every routine of that region has a row. The
# integer routines are walked by body and carry their delta (above). A float
# routine is never walked by body: `mathInterception` (dsl_parser) lowers a
# call with a float first argument by name (`lowerMathCall`), so the push
# changes nothing for it; the row says whether that lowering models it.
const mathRows: seq[StdlibRow] = block:
  var r: seq[StdlibRow] = @[
    walked("math.nextPowerOfTwo",
      "math.nim:339: `x - 1`, shifts, `result += 1 + ord(x <= 0)`: overflow " &
      "(`low(int) - 1`)", ovf),
    walked("math.euclMod",
      "math.nim:912: `x mod y`, `result += abs(y)`: overflow (`abs`) and the " &
      "zero divisor", ovf),
    loweredByName("math.divmod",
      "math.nim:98: `(x div y, x mod y)`: C `ldiv` for `int`, `long`, " &
      "`clonglong` (an importc the walker cannot walk), a plain `div` and " &
      "`mod` otherwise; the truncating pair either way, lowered by name " &
      "(`parseDivmod`). Whether a zero divisor or `low(T) div -1` raises or " &
      "traps (SIGFPE) depends on the options where `divmod` was first " &
      "instantiated, which the walker cannot see, so those paths decline " &
      "`feCheckOption`"),
    walked("math.splitDecimal", "math.nim:1060: `abs`, `floor`, a subtraction " &
      "and a negation, each modelled exactly (IEEE), so the body is walked", {}),
    walked("math.almostEqual", "math.nim:295: `==`, `abs`, `epsilon(T)`, " &
      "float products and `T(unitsInLastPlace)`, each exact, so the body is " &
      "walked", {}),
    walked("math.sgn",
      "math.nim:1102: `ord(T(0) < x) - ord(x < T(0))`: the difference of two " &
      "booleans' ordinals cannot overflow", {}),
    loweredByName("math.ceilDiv",
      "math.nim:925: `((x.UT + (y.UT - 1)) div y.UT).T`, a same-width " &
      "reinterpretation and wrapping unsigned arithmetic, lowered by name " &
      "(`parseCeilDiv`), exact at every width inside its precondition; its " &
      "asserts follow `assertions` where the generic is first instantiated, " &
      "not the push, so a path outside the precondition declines " &
      "`feCheckOption`"),
    loweredByName("system.$/float",
      "dollars.nim:12 / formatfloat.nim: `addFloat`, Dragonbox's shortest " &
      "round-trip digits laid out by `formatDigits` (PRC-35). Modelled " &
      "exactly for NaN, the infinities, the two zeros, an integral value of " &
      "magnitude at most 2^53 (2^24 for float32: `N.0`) and a dyadic value " &
      "m/2^k, m odd, k <= 13 with |x| < 2^(54-4k) (k <= 6, |x| < " &
      "2^(25-4k) for float32), whose exact k-digit decimal is the shortest " &
      "round trip; any other value (`0.1`, `1e22`) declines at the call " &
      "(`feUnsupportedOp`), as does every value under -d:nimLegacySprintf"),
    floatModelled("toInt", "system.nim:1320: `if f >= 0: int(f+0.5) else: " &
      "int(f-0.5)`, the add in round-nearest-even and the conversion " &
      "`iekConvFloatToInt`'s (undefined outside int's range), exact"),
    floatModelled("toBiggestInt", "system.nim:1337: `toInt`'s body over " &
      "BiggestFloat and BiggestInt, the same lowering, exact"),
    floatModelled("abs", "clears the sign bit (fp.abs), exact"),
    floatModelled("min", "fp.min, exact"),
    floatModelled("max", "fp.max, exact"),
    floatModelled("toFloat32", "a float64 -> float32 conversion, fp.to_fp in " &
      "round-nearest-even (K2b); not a std/math routine, the lowering's name"),
    floatModelled("toFloat64", "a float32 -> float64 conversion, fp.to_fp, " &
      "exact (K2b); not a std/math routine, the lowering's name"),
    floatModelled("sqrt", "IEEE sqrt (fp.sqrt, RNE), exact"),
    floatModelled("floor", "roundToIntegral toward negative, exact"),
    floatModelled("ceil", "roundToIntegral toward positive, exact"),
    floatModelled("trunc", "roundToIntegral toward zero, exact"),
    floatModelled("round",
      "roundToIntegral to nearest, ties away from zero (C `round`); the " &
      "one-argument overload only"),
    floatModelled("signbit", "the sign bit, exact"),
    floatModelled("isNaN", "fp.isNaN, exact"),
    floatModelled("copySign", "the sign of the second operand on the " &
      "magnitude of the first, exact"),
    floatModelled("classify", "FloatClass from the FP predicates, exact"),
    ("math.round/places", modelled[StdlibSite, StdlibBody](StdlibBody(),
      {ssFloatCall},
      "math.nim:840: `round(x * mult) / mult`, `mult = pow(10.0, T(places))`; " &
      "modelled for `places` in 0..22, where `10^places` is representable " &
      "and so `pow` returns it exactly (a float32 `x` is computed in " &
      "float64, `pow` resolving to its float64 overload, and narrows); a " &
      "`places` outside that declines at the call (`feUnsupportedOp`), " &
      "`pow`'s result there being the C library's", elsewhere = some(feUnsupportedOp))),
    ("math.frexp/exponent", modelled[StdlibSite, StdlibBody](StdlibBody(),
      {ssFloatCall},
      "math.nim:1018: `frexp(x, exponent)` is the tuple form's two halves, " &
      "the exponent written back through the `var` actual's lvalue " &
      "(`parseFrexpVar`), exact; an actual outside the write-back's lvalue " &
      "shapes, or a non-finite `x`, declines at the call (`feUnsupportedOp`)",
      elsewhere = some(feUnsupportedOp))),
    floatModelled("mod", "math.nim:788-789: C `fmod`, float32 and float64, " &
      "the truncated-quotient remainder with `x`'s sign: a bit-level " &
      "restoring division of the aligned significands (`fmodBits`: `2^E - 1` " &
      "compare-and-subtract steps grouped by the bits of the exponent " &
      "difference), exact for every finite and non-finite operand"),
    floatModelled("degToRad", "math.nim:1090: `d * T(RadPerDeg)`, " &
      "`PI / 180.0` narrowed round-to-nearest for float32, exact"),
    floatModelled("radToDeg", "math.nim:1100: `d / T(RadPerDeg)`, exact"),
    floatModelled("frexp", "math.nim:977: C `frexp`, `(frac, exp)` from the " &
      "IEEE bit fields (a subnormal scaled by `2^precision` first), exact; " &
      "zero is `(x, 0)`, and a non-finite `x` declines at the call " &
      "(`feUnsupportedOp`): C leaves its exponent unspecified"),
  ]
  r.add floatModelled("exp", "C `exp` (importc): exact at C Annex F's " &
    "points (F.10.3.1: NaN, `+-0` -> 1, `+inf`, `-inf` -> `+0`), a free " &
    "value elsewhere whose SAT model is confirmed by running `exp` in the " &
    "binary on the model's operand (`libmCall`, `familyAbstractionCheck`); " &
    "an unconfirmed SAT is `sxUnknown` (`libmUnconfirmed`)")
  r.add floatModelled("ln", "C `log` (importc): exact at C Annex F's " &
    "points (F.10.3.7: NaN, `+-0` -> `-inf`, 1 -> `+0`, `x < 0` -> NaN, " &
    "`+inf`), a free value elsewhere whose SAT model is confirmed by " &
    "running `ln` in the binary on the model's operand (`libmCall`, " &
    "`familyAbstractionCheck`); an unconfirmed SAT is `sxUnknown` " &
    "(`libmUnconfirmed`)")
  # RFC-0016 PRC-41b part 2: the one-operand libm functions `libmCall`
  # lowers through its table (`libmRows`), each with the Annex F points it
  # states (`libmModelled`).
  for (name, cName, points) in [
      ("log10", "log10", "F.10.3.8: NaN, `+-0` -> `-inf`, 1 -> `+0`, " &
        "`x < 0` -> NaN, `+inf`"),
      ("log2", "log2", "F.10.3.10: NaN, `+-0` -> `-inf`, 1 -> `+0`, " &
        "`x < 0` -> NaN, `+inf`"),
      ("cbrt", "cbrt", "F.10.4.1: NaN, `+-0` -> `+-0`, `+-inf` -> `+-inf`"),
      ("sin", "sin", "F.10.1.6: NaN, `+-0` -> `+-0`, `+-inf` -> NaN"),
      ("cos", "cos", "F.10.1.5: NaN, `+-0` -> 1, `+-inf` -> NaN"),
      ("tan", "tan", "F.10.1.7: NaN, `+-0` -> `+-0`, `+-inf` -> NaN"),
      ("sinh", "sinh", "F.10.2.5: NaN, `+-0` -> `+-0`, `+-inf` -> `+-inf`"),
      ("cosh", "cosh", "F.10.2.4: NaN, `+-0` -> 1, `+-inf` -> `+inf`"),
      ("tanh", "tanh", "F.10.2.6: NaN, `+-0` -> `+-0`, `+-inf` -> `+-1`"),
      ("arcsin", "asin", "F.10.1.2: NaN, `+-0` -> `+-0`, `|x| > 1` -> NaN"),
      ("arccos", "acos", "F.10.1.1: NaN, 1 -> `+0`, `|x| > 1` -> NaN"),
      ("arctan", "atan", "F.10.1.3: NaN, `+-0` -> `+-0`; `+-inf` gives " &
        "`+-pi/2`, which no format represents, so it is left free"),
      ("arcsinh", "asinh", "F.10.2.2: NaN, `+-0` -> `+-0`, `+-inf` -> " &
        "`+-inf`"),
      ("arccosh", "acosh", "F.10.2.1: NaN, 1 -> `+0`, `x < 1` -> NaN, " &
        "`+inf`"),
      ("arctanh", "atanh", "F.10.2.3: NaN, `+-0` -> `+-0`, `+-1` -> " &
        "`+-inf`, `|x| > 1` -> NaN"),
      ("erf", "erf", "F.10.5.1: NaN, `+-0` -> `+-0`, `+-inf` -> `+-1`"),
      ("erfc", "erfc", "F.10.5.2: NaN, `-inf` -> 2, `+inf` -> `+0`"),
      ("gamma", "tgamma", "F.10.5.4: NaN, `+-0` -> `+-inf`, a negative " &
        "integer -> NaN, `-inf` -> NaN, `+inf`"),
      ("lgamma", "lgamma", "F.10.5.3: NaN, 1 and 2 -> `+0`, zero or a " &
        "negative integer -> `+inf`, `+-inf` -> `+inf`")]:
    r.add libmModelled(name, cName, points)
  # RFC-0016 PRC-41b part 2: the two-operand libm functions, the same table.
  for (name, cName, points) in [
      ("arctan2", "atan2", "F.10.1.4: NaN, `(+-0, x)` -> `+-0` for `x` `+0` " &
        "or above, `(+-y, +inf)` -> `+-0` for finite `y`; the cells at a " &
        "multiple of pi, which no format represents, are left free"),
      ("hypot", "hypot", "F.10.4.3: `(+-inf, y)` and `(x, +-inf)` -> `+inf` " &
        "even for a NaN operand, then NaN, `(x, +-0)` -> `|x|`, `(+-0, y)` " &
        "-> `|y|`"),
      ("pow", "pow", "F.10.4.4: `(x, +-0)` -> 1 and `(+1, y)` -> 1 even for " &
        "a NaN operand, then NaN, every zero, infinity, `-1` and " &
        "negative-base cell, an odd integer exponent exact")]:
    r.add libmModelled(name, cName, points, operand = "operands")
  # RFC-0016 PRC-41b part 2: the compositions, lowered as their bodies.
  r.add libmComposedRow("log", "math.nim:412: `ln(x) / ln(base)`", "`ln`")
  for (name, body, part) in [
      ("cot", "math.nim:590: `1.0 / tan(x)`", "tan"),
      ("sec", "math.nim:592: `1.0 / cos(x)`", "cos"),
      ("csc", "math.nim:594: `1.0 / sin(x)`", "sin"),
      ("coth", "math.nim:597: `1.0 / tanh(x)`", "tanh"),
      ("sech", "math.nim:599: `1.0 / cosh(x)`", "cosh"),
      ("csch", "math.nim:601: `1.0 / sinh(x)`", "sinh"),
      ("arccot", "math.nim:604: `arctan(1.0 / x)`", "arctan"),
      ("arcsec", "math.nim:606: `arccos(1.0 / x)`", "arccos"),
      ("arccsc", "math.nim:608: `arcsin(1.0 / x)`", "arcsin"),
      ("arccoth", "math.nim:611: `arctanh(1.0 / x)`", "arctanh"),
      ("arcsech", "math.nim:613: `arccosh(1.0 / x)`", "arccosh"),
      ("arccsch", "math.nim:615: `arcsinh(1.0 / x)`", "arcsinh")]:
    r.add libmComposedRow(name, body, "`" & part & "`")
  for name in ["isInf", "isFinite", "isNormal"]:
    r.add neverFacet("math." & name,
      "std/math on this toolchain (Nim 2.2.10) has no `" & name & "`, so no " &
      "stdlib call can name it (`compiles(" & name & "(x))` is false after " &
      "`import std/math`; the cell's native fact). A SUT routine of that name " &
      "is a user routine, which the parser walks as its own body before any " &
      "by-name lowering (`isUserCallee`); the name is not a lowering's",
      nrPlatform, feUnsupportedOpAborted)
  r.add neverFacet("math.nextafter",
    "std/math on this toolchain (Nim 2.2.10) has no `nextafter`, so no SUT " &
    "can name it (`compiles(nextafter(x, y))` is false; the cell's native " &
    "fact). The name stays recognised (`mathFpDeferredOps`) and declined: " &
    "SMT-LIB's FP theory has no next-representable-value primitive either",
    nrPlatform, feUnsupportedOpAborted)
  r

const stdlibAxis* = axisTable[StdlibSite, StdlibBody](axStdlibBody,
                                                      explicitRows & mathRows)

func ledgerRows(): seq[StdlibRow] =
  for k in ledgerKeys:
    if not stdlibAxis.hasRow(k):
      result.add (k, modelled[StdlibSite, StdlibBody](StdlibBody(), {ssBodyWalk},
        "in the corpus ledger (`stdlib_ledger`): walked by its body wherever " &
        "no check option deviates; its check-option delta is not worked out",
        elsewhere = some(feUnsupportedOp)))

const ledgerAxis = axisTable[StdlibSite, StdlibBody](axStdlibBody, ledgerRows())
  ## The routines the corpus walked (RFC section 8.1: the axis is seeded from a
  ## `feStdlibBodyWalked` ledger). Not part of `stdlibAxis`, whose rows are the
  ## universe's cells: a ledger row is admitted at `ssBodyWalk` only, and
  ## declines the moment a check option deviates (`deltaKnown` is false).

proc admitStdlibBody*(key: string; site: StdlibSite;
                      absent = some(feUnadmitted)): Admit[StdlibBody] =
  ## The stdlib-body axis, for every key: an explicit row first, then the
  ## ledger. `absent` is what a key in neither declines with (absent is a
  ## decline).
  if not stdlibAxis.hasRow(key) and ledgerAxis.hasRow(key):
    return ledgerAxis.admit(key, site, absent)
  stdlibAxis.admit(key, site, absent)

func hasStdlibRow*(key: string): bool =
  ## `key` is an explicit row of the axis (the ledger's rows are not).
  stdlibAxis.hasRow(key)

func floatCallKey*(op: string; nargs: int): string =
  ## The row of a float-first `std/math` call: `round(x, places)` is a facet.
  if op == "round" and nargs == 2: "math.round/places"
  elif op == "frexp" and nargs == 2: "math.frexp/exponent"
  elif op in ["frexpFrac", "frexpExp"]: "math.frexp"
  else: "math." & op

const fmtFloatPrecCap* = 16
  ## RFC-0016 W-41h. The widest precision `{x:.<p>f}` is modelled at: the
  ## scaled significand `m * 10^p` is below `2^(53 + 54)` (`10^16 < 2^54`),
  ## inside the 128-bit working width of `fmtScaledRound` (96 bits up to a
  ## precision of 12). RFC-0016 W-36f raised it from 12 to 16, the default
  ## precision of `formatFloat`: `%#.16g` rounds to 16 significant digits,
  ## `N < 10^17`, still one unsigned 64-bit value.

const fmtFloatPrecCapF* = 32
  ## RFC-0016 W-41j. The widest precision of type `f` (and `ffDecimal`): the
  ## wide `N` of `fmtScaledRoundBig` holds `m * 10^p < 2^160` in 192 bits,
  ## and `formatBiggestFloat` takes `range[-1..32]` (a larger one raises).
  ## RFC-0016 W-41k: `e` and `g` too (`fmtSciRoundWide`, a 128-bit `N`).

func fmtPow10Dec*(p: int): string =
  ## `10^p` in decimal (any `p >= 0`), for `mkBigBitVec`: `10^p` passes
  ## `uint64` at `p = 20`.
  result = "1"
  for _ in 0 ..< p: result.add '0'

func fmtPow10*(p: int): uint64 =
  ## `10^p`, `p <= 19`.
  result = 1
  for _ in 0 ..< p: result *= 10

func fmtMagnitudeBits*(p: int): int =
  ## The smallest `b` with `10^p <= 2^b`.
  var v = fmtPow10(p)
  var b = 0
  var t = 1'u64
  while t < v:
    t = t shl 1
    inc b
  b

func fmtMagnitudeLimitLog2*(p: int): int =
  ## `{x:.<p>f}` is exact for `|x| < 2^k`, `k` this: `|x| * 10^p < 2^62`, so
  ## the rounded integer is an unsigned 64-bit value and `Q`, `R` below fit.
  62 - fmtMagnitudeBits(p)

const
  fmtSciLowLog2* = 100
    ## RFC-0016 W-41i. `{x:e}` and `{x:g}` are exact for `x == 0` and for
    ## `2^-fmtSciLowLog2 <= |x| < 2^fmtSciHighLog2`: below it the scale
    ## `5^(p - E)` of `fmtSciRound` outgrows its working width, above it the
    ## integer part of `|x|` is not an unsigned 64-bit value. RFC-0016
    ## W-41k: the window of the narrow route only; below it is
    ## `fmtSciRoundTiny` and from its top `fmtSciRoundHuge`.
  fmtSciHighLog2* = 63

func fmtPow2F*(k: int): float64 =
  ## `2^k` as a float64, exact (`-1022 <= k <= 1023`).
  result = 1.0
  if k >= 0:
    for _ in 0 ..< k: result *= 2.0
  else:
    for _ in 0 ..< -k: result *= 0.5

func fmtPow5Dec*(j: int): string =
  ## `5^j` in decimal (any `j >= 0`): a schoolbook multiply on the digits,
  ## for `mkBigBitVec`, since `5^j` passes `uint64` at `j = 28`.
  var d = @[1]                       # little-endian decimal digits
  for _ in 0 ..< j:
    var carry = 0
    for i in 0 ..< d.len:
      let v = d[i] * 5 + carry
      d[i] = v mod 10
      carry = v div 10
    while carry > 0:
      d.add carry mod 10
      carry = carry div 10
  for i in countdown(d.high, 0): result.add char(ord('0') + d[i])

proc admitFloatCall*(op: string; nargs: int): Admit[StdlibBody] =
  ## ADM-IR. The stdlib-body axis at `ssFloatCall` for `op`: the proof
  ## `mkMathCall` takes. A name with no row is a decline of the kind a
  ## declined float row carries (`feUnsupportedOpAborted`), as the lowering
  ## reported it before the rows covered every name it models.
  admitStdlibBody(floatCallKey(op, nargs), ssFloatCall,
                  absent = some(feUnsupportedOpAborted))

proc floatCallDecline*(op: string; nargs: int): string =
  ## PRC-09. Why a float-first call of `std/math`'s `op` declines: the reason
  ## of its row (naming the cell), or "" when it is admitted at `ssFloatCall`
  ## or has no row (`mod` on floats asks this from `lower`).
  let key = floatCallKey(op, nargs)
  if stdlibAxis.hasRow(key):
    let adm = admitStdlibBody(key, ssFloatCall)
    if not adm.admitted: return adm.decline[1]

proc facetNote*(key: string): string =
  ## The reason text of a refused facet row, which names its cell
  ## (`stdlib:sets.HashSet/iterationOrder: ...`): what a decline appends.
  admitStdlibBody(key, ssFacet).decline[1]

const callDeclines*: array[3, tuple[routine, facet: string]] = [
  ## The routines whose CALL declines by a `never` facet's name, before the
  ## body is registered (`ensureProcRegistered`): STY-06's full Unicode case
  ## fold and concurrency. A walked body here would either not end
  ## (`toLower`: a binary search over the case tables) or fault the walker
  ## (`createThread`, W-19b). RFC-0016 PRC-STDROWS: the string `cmp`, whose
  ## result magnitude is the C library's; `algorithm.sort` is walked now.
  ("system.cmp/string", "system.cmp/string"),
  ("unicode.toLower", "unicode.toLower/fullCaseFold"),
  ("typedthreads.createThread", "typedthreads.createThread/concurrency")]

static:
  for d in callDeclines:
    doAssert stdlibAxis.hasRow(d.facet), "callDeclines names a missing facet " & d.facet

proc admitNameCall*(routineKey: string): Admit[StdlibBody] =
  ## RFC-0016 PRC-09. The stdlib-body axis at `ssNameCall`: the proof an
  ## integer `std/math` call lowered by name takes.
  admitStdlibBody(routineKey, ssNameCall, absent = some(feUnsupportedOp))

func callDeclineFacet*(routineKey: string): string =
  ## The facet whose row declines a call of `routineKey`, or "".
  for d in callDeclines:
    if d.routine == routineKey: return d.facet

const stdlibDispatchSites* = {ssCallSwitch, ssInfix}
  ## The sites whose `case` goes through `dispatchMagic`.

func unsignedOpKey*(arm: string): string = "system." & arm
  ## The row key of a `dispatchMagic` arm that names a `system` routine.
