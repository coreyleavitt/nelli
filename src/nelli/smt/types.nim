## Symex IR + public result/target/settings types.
##
## NB: imports of std/tables / std/sequtils / std/strutils live near
## the bottom of the file (right above the rendering helpers); the
## rest of this module is type definitions only.

import std/tables
import std/options   ## Phase 15 R12: Option[string] for HeapSnapshotEntry.aliasRef/pointsTo
export tables, options
import ./soundness   ## RFC-0005 S11: the Z3-free soundness vocabulary
export soundness
import ./errorkind   ## RFC-0016 §8.1: `SymexErrorKind`, a leaf (admission names it)
import ./admission   ## RFC-0016 ADM-IR: `Admit`, the proof a keyed-axis constructor takes
export errorkind
import ./budget      ## review R1-17: `ResourceBudget`, a Z3-free leaf
export budget
import ./buildprofile   ## RFC-0016 W1-d2: the arithmetic checks derive from the build
export buildprofile
import ./definedness   ## RFC-0016 ADM-IR: `OpaqueScan`, the proof `mkOpaqueCall` takes
export OpaqueScan, unscanned, undefinedKinds, defectNames, ubMaskOf, ubSetOf,
       replayScan, fixedUndefinedKinds, viaKeys
import ./stdlib_rows   ## RFC-0016 ADM-IR: `StdlibBody`, the proof `mkMathCall` / `mkArithBlock` take
import ./arith_regime  ## RFC-0016 review D1 S2: `ArithScope`, `ArithCheck`, the proofs and the build predicates live there
export ArithScope, ArithCheck, ArithStamp, RoutineArithFacts, stampFor, provenance, claims, keyText
##
## The architecture (per [docs/SYMEX_PLAN.md](../../../docs/SYMEX_PLAN.md))
## is a classic front-end / back-end split:
##
##   typed Nim AST  ─[dsl_parser]→  SymexProgram (this file)
##                                       │
##                                       └─[runtime]→  SymexResult
##
## The IR is intentionally small. Each phase widens it; this file
## carries only the Phase-1 fragment (int/bool, arithmetic +
## comparison, `if` / `block` / target labels). Later phases extend
## with `let`, `assign`, `return`, composite types, function calls,
## loops, etc.
##
## `ref object` is used for the variant nodes so the parser can
## construct them with ordinary heap allocation; the runtime walks
## them without ever needing to mutate the structure (it's an
## immutable view).

type
  MemOp* = enum
    moLetCursor         ## `let c = lv`: a copy, or a view of lv's memory
    moFieldDefault      ## the zero a value of the kind starts as (K3b)
  MemShare* = enum
    msValue             ## the value is the whole of it: the `let` is a copy
    msShared            ## owns heap memory a `let` may view (seq, string, ...)
    msComponents        ## decided by the components
  ZeroModel* = enum
    zmLiteral           ## a scalar, string or handle: its zero is a literal
    zmZeroValue         ## an aggregate or container: the walker's `iekZeroValue`
                        ## (every field and element zeroed, a seq empty)
    zmBase              ## a distinct: its base type's zero
  TypeOpModel* = object
    ## RFC-0016 K3a. The type x memory-op axis's payload, one type for the
    ## table; the variant keeps each operation's answer apart. It lives here,
    ## below the IR constructors, because `mkZeroValue` takes the proof
    ## (`Admit[TypeOpModel]`, ADM-IR); `typeaxes` holds the rows and the verbs.
    case op*: MemOp
    of moLetCursor: share*: MemShare
    of moFieldDefault: zero*: ZeroModel

type
  TabFlavor* = enum
    ## RFC-0016 PRC-42b. Which stdlib table an `itTable` is. All three are
    ## the same key -> value map; the flavor changes only what a lookup of a
    ## missing key does (`CountTable`: 0, no `KeyError`), and which part of
    ## the surface is modelled (insertion order is not).
    tfPlain    ## `Table[K, V]`
    tfOrdered  ## `OrderedTable[K, V]`
    tfCount    ## `CountTable[K]`: `Table[K, int]`, absent is 0

  IRBinop* = enum
    bAdd, bSub, bMul, bDiv, bMod
    bAnd, bOr, bXor              ## bool×bool→bool, or bitwise on integers —
                                 ## the runtime dispatches by operand type
    bShl, bShr                   ## bit-shifts on integers; sign-aware shr
                                 ## maps to ashr (signed) / lshr (unsigned)
    bEq, bNe                     ## polymorphic equality
    bLt, bLe, bGt, bGe           ## comparison; signed vs unsigned by IRType

  IRUnop* = enum
    uNot                         ## boolean negation
    uNeg                         ## arithmetic negation

  AssignMove* = enum
    ## RFC-0016 HRV-79o S4. What the compiler's move analysis makes of a
    ## whole assignment `dst = src` of a seq local in a lambda body
    ## (`isAssign.aMove`), decided by the parse from the typed body
    ## (`lambdaSeqMoves`): `varpartitions.computeCursors` and
    ## `injectdestructors.moveOrCopy`'s `nkSym` arm.
    amUnknown  ## not decided: the walker believes only what both readings agree on
    amCopy     ## `=copy`: `src` is a cursor, so `dst` keeps its own buffer
    amSink     ## `=sink`: the last read of an owning local, `dst` takes its buffer
  ElemHook* = enum
    ## RFC-0016 HRV-79o. What the compiler's own lifetime rule says of an
    ## element type (`isIndexAssign.iaElemHook`): `ast.hasDestructor`, true
    ## for a type that is or holds a string, seq, ref or closure, or has a
    ## user `=destroy`/`=copy`/`=sink`/`=dup`/`=wasMoved`/`=trace`.
    ehUnknown  ## not read (a later pass of the macro reads it)
    ehPlain    ## no destructor: the store stays a plain assignment
    ehPlainPtr ## as ehPlain, and c returns the type through a pointer
               ## (ccgtypes `isInvalidReturnType`): array, over 24 bytes, or
               ## an object with a type header
    ehHooked   ## a destructor: ARC lowers the store to `=sink(dest, tmp)`

  IRTypeKind* = enum
    itInt    ## Any fixed-width Nim integer
    itBool
    itString ## Phase 5: Nim `string`, encoded as Z3String.
    itTuple  ## Records: tuples (anonymous or named) and objects.
             ## Both lower to `svTuple` with per-field SymVals.
    itArray  ## Static `array[N, T]` — Phase 4 supports primitive `T`
             ## and tuples-of-primitive `T`; nested arrays are `itArray` of
             ## `itArray` (#142, closed).
    itSeq    ## Phase 5: dynamic `seq[T]` via Z3 array theory.
    itTable  ## Phase 5: `Table[K, V]` via two Z3 arrays (data + present).
    itSet    ## Phase 5: `HashSet[T]` via `Z3Array[T, Z3Bool]`.
    itVariant ## Phase 11: Nim variant object — a tagged sum type.
              ## Discriminator + per-arm field records, modelled
              ## structurally rather than flattened. See PHASE11_PLAN.md.
    itMultiVariant ## Phase 14 (ADR-0003 D1): Nim variant object with
              ## MULTIPLE `nnkRecCase` blocks — a product of tagged sum
              ## axes. Single-recCase objects keep using `itVariant`;
              ## `itMultiVariant` requires `mvAxes.len >= 2` (asserted by
              ## `mkMultiVariant`). The two kinds are intentionally
              ## structurally disjoint: canonical encodings differ
              ## (`Vr:` vs `MVr:`), cache partitions are disjoint by
              ## design.
    itUninterp ## Phase 15 Z3b: uninterpreted reference sort (the IR type of
              ## an `svUninterpRef`). Produced by cluster E; carries the
              ## sort name only.
    itFloat32  ## Phase 15 F1: IEEE float32 (Z3Fp[8,24]).
    itFloat64  ## Phase 15 F1: IEEE float64 (Z3Fp[11,53]); Nim `float`.
    itRef      ## Phase 15 Cluster R (R1a, ADR-0010): a `ref T` type — a
               ## phantom-typed reference. Carries `refPointeeTy: IRType`. The
               ## logical-heap model (per-type `Z3Array[Ref_T, T]`) lands R1+;
               ## R1a is structural and the walker STUBS any `itRef` it reaches
               ## with a classified `heUnresolvedRef` → `sxUnknown` (Invariant 3).
    itPtr      ## Phase 15 Cluster R (R1a, ADR-0010): a `ptr T` type — same heap
               ## model as `itRef`. Carries `ptrPointeeTy: IRType`. Pointer
               ## arithmetic (a `cast` through an integer) records
               ## `heUnsafeCast`.
    itDistinct ## Phase 15 G4 (ADR-0008 D4): a `distinct T` type. Maps to a
               ## FRESH uninterpreted Z3 sort named `distinctName` (a type wall
               ## between the distinct type and its base). Carries the base
               ## `IRType` so the walker can allocate/eject through to it. The
               ## sort is allocated once per distinct name per run on
               ## `WalkerStatics.distinctSorts`; inject/eject uninterpreted
               ## functions + (decidable-base-only) bijectivity axioms model the
               ## round-trip. Nesting (`distinct (distinct U)`) recurses through
               ## `distinctBase`.
    itBitSet   ## RFC-0005 S8bq (item 2): Nim's builtin `set[T]` over a small
               ## ordinal `T` (`bool`, `char`, an enum, an 8- or 16-bit int,
               ## a range): one Z3 bit-vector with a bit per value of `T`
               ## (`bitSetDomain`). Carries `bsElemTy`. Not `itSet`, which is
               ## `HashSet[T]`.

  VariantArm* = object
    ## One arm of an `itVariant`. The tag ordinal is the
    ## discriminator value that selects this arm; the field
    ## names + types describe the record valid under that tag.
    tagOrdinal*: int
    tagName*:    string
    fieldNames*: seq[string]
    fieldTypes*: seq[IRType]
    branchIx*:   int
      ## RFC-0005 S8f. The index of the `of`/`else` branch this arm came
      ## from, in source order. `of kA, kC:` yields TWO arms (one per tag)
      ## sharing one `branchIx`: Nim lets a discriminator assignment move
      ## between tags of ONE branch (the fields are kept) and raises
      ## `FieldDefect` on any other, so the reassignment walker needs the
      ## grouping, which neither the tags nor the field names carry (two
      ## field-less branches look alike). Read at parse time only, to build
      ## the reassignment statement's `vrBranches`/`vrsBranches`.
    isElse*:     bool
      ## Phase 14 cycle A2 (forward-compat): true iff this arm is the
      ## `else:` branch of an `nnkRecCase`. Walker-time arm membership
      ## constraint for an else-arm is `AND(disc != other.tagOrdinal)`
      ## over the non-else arms on the same axis — computed lazily,
      ## never materialized as a tag-set seq (catastrophic for non-
      ## enum discriminator types per A3). Default false preserves
      ## Phase 11 behavior for every existing `VariantArm` literal.

  VariantAxis* = object
    ## Phase 14 (ADR-0003 D1). One discriminator axis of an
    ## `itMultiVariant`. Each `nnkRecCase` block in a multi-recCase
    ## object becomes one `VariantAxis`.
    discName*:     string
    discTy*:       IRType
    arms*:         seq[VariantArm]
    discTags*: seq[tuple[name: string, ord: int]]
      ## Phase 14 cycle A2. Full (name, ordinal) domain of `discTy`'s
      ## enum, populated by typebridge. The walker uses ordinals to
      ## bound the disc range when an `else:` arm is present on this
      ## axis; the witness emitter uses names to render `of <tagName>:`
      ## branches for else-covered ordinals.
    parentAxis*:   int
    parentTags*:   seq[int]
      ## RFC-0016 PRC-NESTVAR. A `case` part declared inside a branch of
      ## another `case` part is an axis that exists only while the parent
      ## axis (`mvAxes[parentAxis]`, always an earlier index) holds one of
      ## `parentTags` (arm tag ordinals; -1 names the parent's `else` arm).
      ## Nested iff `parentTags.len > 0`. Every read or write gate of a
      ## field under the axis, and of its discriminator, is the conjunction
      ## along the parent chain (`axisGate`), so a wrong outer branch raises
      ## `FieldDefect` as Nim does. Part of `IRType.==` and the canonical
      ## form: two objects differing only in nesting are different types.

  IRType* = ref object  ## ref because itTuple/itArray/itVariant recurse.
    typeKey*: string
      ## RFC-0005 S8e. Compile-time only: the key (`nominalId` of the type's
      ## symbol) under which `dsl_typebridge` recorded the SYMBOL of a named
      ## user type -- an object, variant, enum or distinct -- so that
      ## `symex.emitTyAndReader` names the type by that symbol in the
      ## caller's scope, not by its spelling (which the caller may not have
      ## imported, or may bind to a different type). "" for every unnamed
      ## type. Not part of the type's identity: `==`, `$`, the canonical
      ## form and the emitted runtime literal all ignore it (the names they
      ## compare already carry the identity they always had).
    case kind*: IRTypeKind
    of itInt:
      width*: int
      signed*: bool
      hasRange*: bool          ## Issue #162. A `range[lo..hi]` IS a type in
      rangeLo*: int64          ## Nim, so its bounds belong here rather than
      rangeHi*: int64          ## only on `IRParam`. Carrying them on the
                               ## TYPE is what makes them survive into an
                               ## object field, a nested object, an array
                               ## element and a seq element for free:
                               ## `allocateSym` already recurses over types,
                               ## and asserts the bounds wherever it lands.
                               ##
                               ## Before this, `ClassifiedType.range` was
                               ## plumbed ONLY into `IRParam`, so a
                               ## range-typed FIELD kept its bounds nowhere.
                               ## Z3 was free to pick a value outside the
                               ## declared range and witness construction
                               ## then raised `RangeDefect` out of the
                               ## caller's own test process — a crash, not a
                               ## wrong verdict.
                               ##
                               ## NOT part of `IRType.==`: equality here is
                               ## structural (shape/sort), and a refinement
                               ## of the value set is not a different shape.
                               ## The same reasoning `isPlaceholder` and
                               ## `nominalId` are excluded under. It IS part
                               ## of `canonicalize`, because two programs
                               ## that differ only in a field's declared
                               ## bounds have genuinely different verdicts
                               ## and must not share a cache entry.
      enumName*: string        ## Issue #163 (rev item 1). "" for an ordinary
                               ## int/range; the enum type's OWN name (e.g.
                               ## "Ordering") when this `itInt` is the lifted
                               ## representation of a Nim `enum` (see
                               ## `dsl_typebridge.classifyType`'s enum arm).
                               ## Witness reconstruction
                               ## (`symex.emitTyAndReader`) needs the name to
                               ## emit a reader Nim will actually accept for
                               ## an enum-typed slot -- `readUInt8`/
                               ## `readUInt16` alone produce a raw unsigned
                               ## value, and Nim will not implicitly convert
                               ## that back into an enum-typed FIELD inside a
                               ## generated `nnkObjConstr`, so the whole
                               ## witness-rebuilding proc fails to COMPILE
                               ## (`symexFind` could not even be called on a
                               ## proc taking an object with a plain enum
                               ## field). Wrapping the reader in
                               ## `EnumName(...)` fixes the call-site type;
                               ## this field is what tells the reader which
                               ## name to wrap with.
                               ##
                               ## Analogous to `itTuple.nominalId` — nominal
                               ## identity carried for WITNESS/CODEGEN
                               ## purposes, not a structural/verdict property
                               ## — same reasoning `isPlaceholder` and
                               ## `nominalId` are excluded under: NOT part of
                               ## `IRType.==` (two enums with the same
                               ## width/signedness/declared range behave
                               ## byte-identically to every walker arm that
                               ## consumes an `itInt` — the walker never
                               ## reads a name). IS rendered by
                               ## `canonicalize` anyway (the conservative
                               ## default the field's own review round
                               ## specifies for a new `IRType` field, mirrors
                               ## `itTuple.objectName`'s own canonicalize
                               ## treatment) — cheap, and it forecloses any
                               ## future doubt about a generic/overload
                               ## dispatch keying on the enum's name.
      isChar*: bool           ## RFC-0005 S8am (S8z's remainder, item 3).
                               ## True iff this `itInt(width=8, signed=false)`
                               ## is the lifted representation of a Nim
                               ## `char` (`dsl_typebridge.classifyType`'s
                               ## "char" arm) rather than `byte`/`uint8` --
                               ## `char`/`byte`/`uint8` classify to the SAME
                               ## structural `IRType` (one Z3 BitVec8 sort;
                               ## the walker never reads this flag), so
                               ## before this field there was no way to tell
                               ## a `char` witness apart from a `uint8` one
                               ## at render time (`isCharAmbiguous`,
                               ## `emitTyAndReader`'s `itInt` arm always
                               ## picked `uint8`). Same provenance-only
                               ## contract as `enumName` just above: NOT
                               ## part of `IRType.==` (a `char` and a
                               ## `uint8` of the same width/signedness are
                               ## one structural shape to every walker arm),
                               ## IS rendered by `canonicalize` (same
                               ## "cheap, forecloses future doubt" default).
      enumRange*: bool        ## RFC-0005 S8bv. True iff this `itInt` is an
                               ## enum SUBRANGE (`range[a1..a2]`): the enum
                               ## `enumName` narrowed to `[rangeLo, rangeHi]`.
                               ## Its witness is `range[E(lo)..E(hi)]`, not
                               ## `E` (a `set[E]` or `seq[E]` does not fit a
                               ## `set[SE]` / `seq[SE]` slot). Same
                               ## provenance-only contract as `isChar`: NOT
                               ## part of `IRType.==`, IS rendered by
                               ## `canonicalize`.
      enumOrds*: seq[int64]   ## RFC-0016 INT-84. A HOLEY enum's declared
                               ## ordinals, ascending (empty for an enum
                               ## whose values are consecutive, and for
                               ## every non-enum `itInt`). `[rangeLo,
                               ## rangeHi]` spans the holes too; a caller
                               ## can pass no hole, so an input of the type
                               ## ranges over these values only
                               ## (`enumHoleConds`, heap_model.nim). A value
                               ## the program makes is not bounded by it: a
                               ## conversion to a holey enum checks
                               ## `low .. high` only, a cast nothing, and a
                               ## zero-initialised slot holds ordinal 0.
                               ## Not part of `IRType.==` (a refinement of
                               ## the value set, as `hasRange`); IS rendered
                               ## by `canonicalize`.
    of itBool:
      discard
    of itTuple:
      fields*: seq[IRType]
      fieldNames*: seq[string]   ## "" for positional / anonymous; nominal
                                 ## name for named-tuples and objects.
      objectName*: string        ## "" for tuple types; the nominal name
                                 ## (e.g., "Point") for object types — the
                                 ## witness constructor uses it.
      nominalId*: string         ## canonical symbol-unique nominal identity
                                 ## of a named object / generic instantiation;
                                 ## "" for anonymous tuples. Populated at
                                 ## Cluster H Step A; consumed at Step B.
      nameIsRefAlias*: bool      ## Cluster H Step C (ADR-0022 Round-2): true
                                 ## iff `objectName` NAMES A REF/PTR ALIAS
                                 ## ITSELF (`type Node = ref object` — the
                                 ## object body has no separate nameable
                                 ## symbol; `Node` denotes the `ref` type, and
                                 ## Nim's `Node(field: val, ...)` constructor
                                 ## sugar ALREADY allocates and returns a
                                 ## `ref Node`). Witness rendering
                                 ## (`emitTyAndReader`'s `itRef`/`itPtr` arm,
                                 ## `symex.nim`) MUST NOT additionally wrap
                                 ## such a pointee in `new(objectName)` +
                                 ## `cell[] = objectName(...)` — that double-
                                 ## allocates (`new(Node)` tries to build `ref
                                 ## Node` = `ref ref Body`, a genuine Nim type
                                 ## mismatch). False for a plain (non-ref)
                                 ## named object (`type Point = object`) and
                                 ## for a sym-indirected pointee (`type
                                 ## NodeRef = ref Obj` — `Obj` IS a separately
                                 ## nameable plain object; `Obj(...)` is an
                                 ## ordinary value constructor, needs the
                                 ## `new`+wrap).
      isPlaceholder*: bool       ## Cluster H Step C (ADR-0022 Round-2):
                                 ## explicit PROVENANCE flag — `true` ONLY for
                                 ## a recursion-truncated placeholder pointee
                                 ## (`namedRefPlaceholder`, empty-fielded by
                                 ## construction, built to break a
                                 ## self-referential field's compile-time
                                 ## recursion), `false` for every REAL object
                                 ## shape (including a legitimately zero-field
                                 ## `type Token = ref object`). Replaces the
                                 ## old `fields.len == 0` witness heuristic
                                 ## (`isRecursionPlaceholder`, symex.nim /
                                 ## types.nim), which was AMBIGUOUS for a
                                 ## genuine zero-field object — a proven
                                 ## non-nil `p: Token` would have mis-rendered
                                 ## as `nil`. `IRType.==` stays STRUCTURAL and
                                 ## does NOT compare this field (a full
                                 ## pointee and its own placeholder are
                                 ## `==`-unequal but share a Z3 sort via
                                 ## `nominalId` — see `refPointeeTypeId`); this
                                 ## flag is a WITNESS-RENDERING concern only.
      inheritChain*: seq[string] ## RFC-0005 S8bh (item 3). The nominal ids
                                 ## of an inheritance hierarchy's types from
                                 ## its ROOT (the type declared `of RootObj`)
                                 ## down to this one, inclusive; empty for a
                                 ## type declared without `of`. A ref of any
                                 ## type of one hierarchy names one address
                                 ## space: `refPointeeTypeId` keys the
                                 ## `Ref_<id>` sort on `inheritChain[0]`, so
                                 ## `Base(d) == b` and a `Base` parameter
                                 ## aliasing a `Derived` one compare
                                 ## addresses of ONE sort (before S8bh, two
                                 ## sorts: an ill-sorted term, or a false
                                 ## `sxUnsat` where they alias). Its length
                                 ## is the type's depth + 1: the
                                 ## down-conversion check reads the dynamic
                                 ## type's ancestor at each depth (see
                                 ## `inheritTagCode`).
      ownedFieldNames*: seq[string]  ## RFC-0005 S8bh (item 3). With
      ownedFieldIds*: seq[string]    ## `ownedFieldIds`: each field of the
                                 ## hierarchy chain and the nominal id of the
                                 ## type that DECLARES it. `fieldHeapKey`
                                 ## keys a field's heap on its declaring
                                 ## type, so `d.x` (static `Derived`) and
                                 ## `b.x` (static `Base`) read one heap, and
                                 ## two siblings' same-named fields (`Mid.y:
                                 ## int`, `Side.y: string`) stay two. Filled
                                 ## for a recursion placeholder too (names
                                 ## only, no field types), so a field read
                                 ## through a placeholder keys alike.
      recStdEq*: bool            ## RFC-0016 HRV-81e. The record's `==` and
                                 ## `hash`, where the caller's scope resolves
                                 ## them, are the stdlib's structural ones
                                 ## (system's `==` on a tuple or object over
                                 ## its fields' system `==`, hashes.nim's
                                 ## `hash`), proved by a probe semchecked in
                                 ## that scope (`symexSetEqProbe`). Set only
                                 ## on a `HashSet` element (the typebridge's
                                 ## `HashSet` arm), read only by the set
                                 ## element predicates (`isSetRecordElemTy`).
                                 ## Not part of `IRType.==`; rendered by
                                 ## `canonicalize` when true.
      cFieldOffsets*: seq[int]   ## RFC-0016 INT-90. The C byte offset of
                                 ## each field (`fields` order) as the
                                 ## compiler lays the object out for the
                                 ## target (`macros.getOffset`), -1 where it
                                 ## does not know it (an `importc` type, a
                                 ## layout pragma other than `packed`, a
                                 ## field the compiler sizes otherwise than
                                 ## the IR); empty where the parser read none
                                 ## (an anonymous tuple, a generic instance).
                                 ## Read by `viewLeaves`. Identity only, like
                                 ## `nominalId`: NOT part of `IRType.==` or
                                 ## the canonical form.
    of itArray:
      elemTy*: IRType
      size*: int
      lo*: int64              ## RFC-0005 S8am (S8z's remainder, item 5).
                               ## The array's DECLARED first index (0 for
                               ## `array[3, T]`/`array[0..2, T]`, 1 for
                               ## `array[1..3, T]`, an enum's first ordinal
                               ## for `array[E, T]`) -- `arrayIndexLow`
                               ## computed this from the raw NimNode at every
                               ## call SITE (`isIndex.ixLo`/
                               ## `isIndexAssign.iaLo`), but the TYPE itself
                               ## carried only `size`, so a witness of
                               ## `array[1..3, int]` rendered as a 0-based
                               ## `array[0..2, int]` (same length and
                               ## positional values -- replay is exact -- but
                               ## not the parameter's own type). Default 0
                               ## (every pre-existing `tArray` call site is
                               ## unchanged). Same provenance-only contract as
                               ## `enumName`/`isChar`: NOT part of
                               ## `IRType.==` (the walker's own bounds checks
                               ## and element select/store already take `lo`
                               ## as a separate statement-level argument, at
                               ## every site that needs it -- this field is
                               ## consulted ONLY by the witness renderer), IS
                               ## rendered by `canonicalize`.
    of itString:
      discard
    of itSeq:
      seqElemTy*: IRType
      seqDeque*: bool
        ## RFC-0016 PRC-42c. True for `deques.Deque[T]`: the elements front
        ## to back, as a seq holds them (`addFirst` is an insert at 0). Part
        ## of the type's identity (equality, key); default false.
      seqUnsupportedFieldReason*: string
        ## Round-6 Bug #2 (scoped decline). "" (the default) for an ordinary
        ## `itSeq` — set by `dsl_typebridge.tUnsupportedFieldSeq` for a
        ## declared object/variant field whose element kind
        ## `isBackedSeqElemTy` declines. See the doc block beside
        ## `isUnsupportedFieldPlaceholder` (below) for the full mechanism.
        ## `seqElemTy` stays the REAL element type even when this is set —
        ## needed so the witness reader can still build a correctly-typed
        ## (if content-empty) `seq[T]`.
      seqUnsupportedFieldKind*: SymexErrorKind
        ## N47-followup (walker v110): the classified `SymexErrorKind` a
        ## downstream READ of this placeholder should surface, meaningful
        ## only when `seqUnsupportedFieldReason.len > 0`. Defaults (via
        ## `tUnsupportedFieldSeq`'s `kind` param) to `seNestedSeqUnsupported`
        ## — the ORIGINAL, still-correct classification for a declared
        ## field/local whose element TYPE is structurally unbacked. An
        ## OPERATION-level degrade (e.g. `iekSeqAdd`'s width/elem-support
        ## gap on an otherwise-backed element type, runtime.nim) passes
        ## `weInternalWalkerFault` instead — that receiver's element type IS
        ## backed in general (`isBackedSeqElemTy` would say so); only THIS
        ## specific mutation's implementation is incomplete, so a downstream
        ## read of the rebound receiver must not claim "nested seq element
        ## type is not supported" (false) via `seNestedSeqUnsupported`.
        ## Mirrored onto the runtime `SymVal` alongside
        ## `seqUnsupportedFieldReason` (runtime.nim) so the read-side
        ## chokepoint (`placeholderReadDeclineMsg`/`declinePlaceholderInLower`)
        ## can report the correct kind without re-deriving it.
    of itTable:
      tabKeyTy*: IRType
      tabValTy*: IRType
      tabFlavor*: TabFlavor   ## RFC-0016 PRC-42b (default `tfPlain`)
      tabOrdSet*: bool        ## RFC-0016 114ac'': `sets.OrderedSet[K]`, the
                              ## `tfOrdered` map of its elements to `true`
    of itSet:
      setElemTy*: IRType
    of itBitSet:
      bsElemTy*: IRType   ## RFC-0005 S8bq: the base type `T` of `set[T]`
    of itVariant:
      vDiscName*:        string    # discriminator field name (any name, not just "kind")
      vDiscTy*:          IRType    # must be itInt (the enum's int representation)
      vArms*:            seq[VariantArm]   # arm-specific fields ONLY
      vDiscTags*:        seq[tuple[name: string, ord: int]]
        ## Phase 14 cycle A2. The disc enum's full (name, ordinal)
        ## domain, populated by typebridge. The walker uses the
        ## ordinals to bound the disc range when an `else:` arm is
        ## present (the non-else arms' equalities don't cover the
        ## full legal enum range). The witness emitter uses the
        ## names to render `of <tagName>:` branches for else-covered
        ## ordinals — variant construction needs static enum literals,
        ## which the of-arm tagNames alone don't supply.
      vObjectName*:      string
      vNominalId*:       string
        ## RFC-0005 S8j. The variant's canonical nominal identity
        ## (`dsl_typebridge.nominalId` of its type symbol), exactly as
        ## `itTuple.nominalId`; "" when the variant was not classified from
        ## a symbol (a value-rebuilt `tyOf`, hand-built IR). An inline
        ## `ref Obj` OBJECT FIELD classifies its pointee as an empty-fielded
        ## placeholder keyed on `nominalId(Obj)` (`classifyFieldType`, which
        ## is variant-blind by design), while every other `ref Obj`
        ## position -- a param, a nil literal, the pointee of `h.v.kind` --
        ## classifies the full variant. Without this both named the same
        ## Nim type with two `Ref_<id>` sorts (`refPointeeTypeId`), and the
        ## first cross-use was a Z3 sort error. NOT part of `IRType.==` or
        ## the canonical form, the reasoning `nominalId` is excluded under.
      vIsAxisView*:      bool
        ## RFC-0005 S8l. True only on a WALK-TIME view of one axis of an
        ## `itMultiVariant` reached through a `ref`/`ptr`
        ## (`runtime_heap.mvAxisView`): the ADR-0013 heap arms model that
        ## axis exactly as a single-axis variant, and the flag gives its
        ## discriminator heap its own key (one per axis). Never built by the
        ## parser; NOT part of `IRType.==` or the canonical form.
      vInheritChain*:    seq[string]
        ## RFC-0005 S8bn (item 8). `itTuple.inheritChain` for a variant of
        ## an inheritance hierarchy (a case object under `RootObj`, or a
        ## type derived from one): the sort and every heap the variant's
        ## own key names (discriminator, arm fields, tag levels) key on the
        ## hierarchy's root. Empty for a variant declared without `of`.
      vOwnedFieldNames*: seq[string]
      vOwnedFieldIds*:   seq[string]
        ## RFC-0005 S8bn (item 8). `itTuple.ownedFieldNames`/`Ids` for the
        ## variant's plain fields: each keys its heap on the type that
        ## declares it (`fieldHeapKey`).
      vPlainFieldNames*: seq[string]
                                    # Phase 11 post-cycle-12: plain
                                    # (non-recCase) fields shared
                                    # across arms. Excluded from
                                    # arm.fieldNames so they're
                                    # allocated once and survive
                                    # discriminator reassignment.
      vPlainFieldTypes*: seq[IRType]
      vLayoutPragma*:    string
        ## RFC-0016 PRC-07 slice B. The pragma on the object's declaration
        ## that changes its C layout: "packed", or one the layout declines
        ## ("union", "align", "importc", "bitsize"...; `dsl_typebridge.
        ## layoutPragmaOf`). "" for a plain object. Identity only, like
        ## `vNominalId`: NOT part of `IRType.==` or the canonical form.
      vNoCopyMem*:       bool
        ## RFC-0016 PRC-07 slice B. `not supportsCopyMem(T)` for the Nim type
        ## `T`, evaluated by the compiler where the parser's emitted code is
        ## semchecked (`emitIRType`): the type has a user lifetime hook, or a
        ## field with a compiler-generated one. A discriminator write on it
        ## runs the old arm's destructor/reset, so its bytes are not simply
        ## reinterpreted and the union image is not carried (`unionImageGate`).
        ## Part of `==` and the canonical form (it changes the walk).
    of itUninterp:
      uninterpName*: string   ## Phase 15 Z3b: Z3 uninterpreted-sort name.
      uninterpRefKey*: string
        ## RFC-0016 K9c follow-up. For a NAMED object the classifier could not
        ## represent (`__unsupported:<name>`: a `when` member), the key its
        ## `ref`/`ptr` sort carries everywhere else: `namedRefPlaceholder`'s,
        ## the nominal id of the type (of its hierarchy's root under `of`).
        ## A `ptr` to it from a field (`owner: ptr MemRegion`, a placeholder
        ## pointee) and one from `addr a` (`a: var MemRegion`, this type) are
        ## pointers of one Nim type and must be terms of one `Ref_T` sort
        ## (`refPointeeTypeId`); they were two, and `c.owner == addr(a)` was
        ## a Z3 sort mismatch (`weInternalWalkerFault`). "" for every other
        ## uninterpreted type.
    of itFloat32, itFloat64:
      # Phase 15 F1: sort fully determined by the kind.
      floatRange*: bool        ## RFC-0016 INT-77. A float `range[lo..hi]`:
      floatLo*: float64        ## Nim rejects `x` when `x < lo or x > hi`
      floatHi*: float64        ## (an IEEE comparison in the base width), so
                               ## the value set is that closed interval and
                               ## NaN (int6, probed: `v = NaN` stores), and
                               ## -0.0 is inside whenever 0.0 is. A store is
                               ## checked by `iekConvFloatRange`. The bounds
                               ## are held as float64,
                               ## which holds a float32 bound exactly. As
                               ## `hasRange` on `itInt`: not part of `==`
                               ## (a refinement, not a shape), part of the
                               ## canonical form, asserted wherever a value
                               ## of the type is allocated or read from a
                               ## backing store (`rangeCondsIfNeeded`).
    of itDistinct:
      distinctName*: string   ## Phase 15 G4: the Nim distinct type name; the
                              ## Z3 uninterpreted-sort name (e.g. "Meters").
      distinctBase*: IRType   ## the base type (`float64` for `distinct float64`;
                              ## may itself be `itDistinct` for nested chains).
      distinctStdEq*: bool    ## RFC-0016 HRV-81f. As `recStdEq` on a record: a
                              ## `HashSet` element whose `==` and `hash`,
                              ## where the caller's scope resolves them, are
                              ## borrowed from a builtin scalar base (the
                              ## probe, `symexSetEqProbe`).
    of itRef:
      refPointeeTy*: IRType   ## Phase 15 R1a (ADR-0010): the `ref T` pointee
                              ## type `T`. Drives the per-type `Ref_T` sort and
                              ## the `Z3Array[Ref_T, T]` heap in R1+.
      refAddrHash*: bool      ## RFC-0016 HRV-81i. A `HashSet` element whose `==`
                              ## is system's (identity) and whose `hash`, where
                              ## the caller's scope resolves it, reads the
                              ## address alone (the probe, `symexSetEqProbe`,
                              ## `refAddr`). Set only on a set element; not
                              ## part of `IRType.==`; rendered by
                              ## `canonicalize` when true.
    of itPtr:
      ptrPointeeTy*: IRType   ## Phase 15 R1a (ADR-0010): the `ptr T` pointee
                              ## type. Same heap model as `itRef`.
    of itMultiVariant:
      mvObjectName*:      string
      mvPlainFieldNames*: seq[string]
        ## Same role as `vPlainFieldNames` in `itVariant`: plain
        ## (non-recCase) prefix fields shared across all axes.
      mvPlainFieldTypes*: seq[IRType]
      mvAxes*:            seq[VariantAxis]
        ## One entry per `nnkRecCase` block. Invariant: `mvAxes.len
        ## >= 2`; enforced by `mkMultiVariant`. The parser emits
        ## `itVariant` (not `itMultiVariant`) for single-recCase
        ## objects.
      mvNominalId*:       string
        ## RFC-0005 S8l. `vNominalId` for a multi-variant: keys its
        ## `Ref_<id>` sort (`refPointeeTypeId`), so an inline `ref Obj`
        ## FIELD's placeholder pointee and a `ref Obj` param name one sort
        ## (was a Z3 sort error). NOT part of `IRType.==` or the canonical
        ## form.
      mvLayoutPragma*:    string
        ## RFC-0016 PRC-NESTVAR-f (W-71f). `vLayoutPragma` for a
        ## multi-variant: the pragma on the object's declaration that
        ## changes its C layout ("packed", or one the layout declines).
        ## Identity only, as `vLayoutPragma`.
      mvNoCopyMem*:       bool
        ## RFC-0016 PRC-NESTVAR-f (W-71f). `vNoCopyMem` for a multi-variant:
        ## `not supportsCopyMem(T)`; the byte image is not carried
        ## (`multiImageGate`). Part of `==` and the canonical form.

  ## IRExprKind prefix convention (M2):
  ##   iek* — value-producing expressions (may appear in rvalue position)
  ##   is*  — statements (sequenced; may not produce a value), see IRStmtKind
  ##   it*  — type-level IR nodes, see IRTypeKind
  IRExprKind* = enum
    iekIntLit, iekBoolLit, iekVar, iekBinop, iekUnop
    iekField     ## Phase 4: positional field access into a tuple/object.
    iekIndex     ## Phase 4: array index access; `arr[idx]`.
    iekArrayLit  ## Phase 4: static array literal `[a, b, c]`.
    iekTupleLit  ## RFC-chapulin-hardening P1 (walker v51->52): a general
                 ## N-ary tuple constructor `(a, b, c)` / named `(x: a, y: b)`
                 ## used as an EXPRESSION (e.g. `let t = (a, b)`, `return (a,
                 ## b, c)`). Builds an `itTuple`/`svTuple` SymVal from the
                 ## element expressions — the same witness machinery already
                 ## used for variant/object values, just reached from a new
                 ## construction site. Distinct from the narrow `yield
                 ## (e1,e2)` A3-S2a special-case (`parseIterBodyStmt`), which
                 ## destructures a tuple constructor directly into per-var
                 ## `let`s without ever building a tuple SymVal.
    iekVariantLit ## Round-6 A1 (ADR-0029): literal-discriminant variant
                 ## object construction `T(kind: tagLit, f1: e1, ...)` used
                 ## as an EXPRESSION. Mirrors `iekTupleLit`'s payload shape —
                 ## a pure per-env value production, no path forking (a
                 ## SYMBOLIC discriminant is NOT this kind; it is A3's
                 ## `isVariantConstructSym` STATEMENT, which needs
                 ## `paths`/`WalkCtx` to fork one path per feasible tag).
                 ## Builds an `itVariant`/`svVariant` SymVal whose
                 ## discriminator is PINNED to the literal tag (a Z3 CONST)
                 ## and whose active arm's fields come from the parsed
                 ## constructor exprs; every OTHER arm allocates
                 ## FRESH-UNCONSTRAINED fields (never zero — reading one is a
                 ## `FieldDefect` FINDING via the existing `isVariantField`
                 ## fork, not a modeling gap).
    iekMultiVariantLit ## RFC-0005 S8p: `iekVariantLit` for an
                 ## `itMultiVariant` (two or more `case` sections), every
                 ## discriminator a literal. One pinned discriminator and one
                 ## active arm per axis; the inactive arms' fields are fresh,
                 ## as `iekVariantLit`'s. Before S8p the constructor declined
                 ## at parse time and its bound stand-in was an int, which a
                 ## callee returning it met in `retBindEq` as a kind mismatch
                 ## (`weInternalWalkerFault`).
    iekVariantFieldSet ## RFC-0005 S8s: a variant or multi-variant value
                 ## with one field replaced -- the new value of `v` after
                 ## `v.f = x`. A plain field is replaced; an arm field is
                 ## replaced in every arm that declares it (`vfsTags`). The
                 ## parser puts the field's `isVariantField` read before the
                 ## assignment, so the out-of-arm path has already raised
                 ## `FieldDefect` and the surviving path is in the arm.
    iekSeqLen    ## Phase 5: `s.len` on a `seq[T]`. Returns Z3Int.
    iekStrLit    ## Phase 5: string literal (Z3String constant).
    iekFloatLit  ## Phase 15 F2: float32/float64 literal (incl. Inf/NaN/-0.0).
    iekConvIntToFloat  ## Phase 15 F5: `float(intExpr)` (rmRNE).
    iekConvFloatToInt  ## Phase 15 F5: `int(floatExpr)` (rmRTZ, truncation).
    iekConvIntWidth    ## Round-6 B2 (RFC-chapulin-hardening, ADR-0028 Leg 2):
                       ## int-family WIDTH-CONVERSION, WIDENING ONLY
                       ## (`uint16(b)` call syntax / `b.uint16` method syntax —
                       ## both desugar to the identical nnkConv shape). Zero-
                       ## vs sign-extend is keyed on the SOURCE value's OWN
                       ## signedness (`ciwSrcSigned`); the resulting SymVal's
                       ## `signed` flag takes the TARGET type's signedness
                       ## (`ciwTgtSigned`), so downstream arithmetic/compares
                       ## on the converted value are correct. Narrowing is OUT
                       ## of scope (recorded decline — no truncate primitive
                       ## is modeled; the pre-B2 identity pass-through was
                       ## silently unsound: it left the value's bit pattern
                       ## un-truncated).
    iekConvIntReinterpret  ## A1 adjudication (walker v116): SAME-WIDTH
                       ## signedness reinterpret (e.g. `uint(x)` from an
                       ## `int`, `uint32(y)` from an `int32`) — B2 originally
                       ## recorded this as a decline ("no reinterpret
                       ## primitive is modeled"), but every fixed-width Nim
                       ## int already allocates as an svBV* whose raw Z3 BV
                       ## bit pattern is signedness-agnostic (only `signed`
                       ## steers which comparison/shift-right variant a
                       ## downstream op picks — arithmetic/bitwise ops don't
                       ## care). A reinterpret is therefore NOT a missing
                       ## primitive; it's a same-width no-op at the Z3 level
                       ## plus a `signed`-tag correction the pre-B2 identity
                       ## pass-through used to skip (that omission, not the
                       ## conversion itself, was B2's actual unsoundness
                       ## finding). `cirOperand`/`cirTgtSigned` below.
    iekConvFloatRange  ## RFC-0016 int6: a float converted into a float
                       ## `range[lo..hi]` of its own width (`v = a`, `U(a)`,
                       ## the store system's `+=` makes into a range local).
                       ## The one owner of the float range check: Nim raises
                       ## `RangeDefect` when `x < lo or x > hi`, so NaN
                       ## passes; the value is the operand's.
    iekMathCall  ## Phase 15 F6: std/math float op or FP predicate
                 ## (`abs`/`sqrt`/`min`/`max`/`floor`/`ceil`/`round`/`trunc`/
                 ## `signbit`/`isNaN`/`isInf`/`isFinite`/`isNormal`), plus the
                 ## deferred ops (`classify`/`copySign`/`nextafter`/...) which
                 ## lower to a classified `feUnsupportedOp` error.
    iekContains  ## Phase 5: `x in s` / `t.contains(k)`. Returns Z3Bool.
    iekSeqAdd    ## #145: `s.add(v)` — returns new svSeq.
    iekSeqDel    ## #145: `s.del(i)` — Nim swap-with-last semantics.
    iekSeqInsert ## #145: `s.insert(v, i)` — shift later elements.
                 ## RFC-0005 S8ar: one of two phases (`insGrow`).
    iekSeqPop    ## #143: `s.pop()` — returns the popped value;
                 ## a separate isAssign updates the seq.
    iekTableSet  ## #145: returns new svTable with `[k]=v`.
    iekTabRemovedSince
                 ## RFC-0005 S8bx (item 4). Whether a key was removed from
                 ## the table `trCur` since it was the value `trBase` (a
                 ## `del`, `pop`, `take` or `clear` in between): Nim's slot
                 ## walk over a table that lost a key and kept its length
                 ## depends on the keys' hashes (`parseTableForLoop`).
    iekTableDel  ## #145: returns new svTable with k absent.
    iekSetIncl   ## #145: returns new svSet with elem included.
    iekSetExcl   ## #145: returns new svSet with elem excluded.
    # ---- Phase 15 Cluster S: full Z3 String op surface (ADR-0006,
    # byte-faithful). S1 adds these as STUBS — each carries its operands in
    # `strArgs` (and `strOp` for the unsupported-op diagnostic). S2–S11 fill in
    # the real lowering one op per cycle. Until then any S* op that reaches the
    # walker lowers to a classified `seUnsupportedStringOp` (sxUnknown), never a
    # crash or silent UNSAT (Invariant 3).
    iekStrLen        ## `s.len`            → Z3 `(str.len s)`            (S3)
    iekStrAt         ## `s[i]` read        → Z3 `(seq.at s i)`          (S3)
    iekStrSubstr     ## `s[a..b]`          → Z3 `(seq.extract …)`       (S3)
    iekStrFind       ## `s.find(sub[,start])` → Z3 `indexOf[, start]`, −1 absent
                     ## strArgs = [recv,sub] or [recv,sub,start] (S4; RFC Q1 ADR-0025)
    iekStrRfind      ## `s.rfind(sub)`     → Z3 `lastIndexOf`, −1 absent (RFC M3)
    iekStrCount      ## RFC-0005 S8cf: `s.count(sub)`, non-overlapping
    iekStrContains   ## `sub in s`         → Z3 `(seq.contains s sub)`  (S4)
    iekStrStartsWith ## `s.startsWith(p)`  → Z3 `(seq.prefixof p s)`    (S4)
    iekStrEndsWith   ## `s.endsWith(q)`    → Z3 `(seq.suffixof q s)`    (S4)
    iekStrReplaceAll ## `strutils.replace(s,o,n)` → every occurrence,
                     ## Z3 `(seq.replace_all …)` (z3WithSeqReplaceAll) (S5).
                     ## RFC-0005 S8c: the ONLY replace model -- Nim's
                     ## `replace` is all-occurrence; the first-occurrence
                     ## `iekStrReplace` it used to reach is deleted.
    iekStrSplit      ## `s.split(sep)`     → bounded split             (S5)
    iekStrJoin       ## `xs.join(sep)`     → bounded concat            (S5)
    iekStrMatch      ## `std/re` `match` / `contains` / `startsWith` /
                     ## `endsWith` → svBool (S6b; RFC-0005 S8ay: each entry
                     ## point's own formula, `regex_parser.lowerRegexEntry`).
                     ## `strOp` is `<entry>:<re|rex|?>:<pattern>`
                     ## (`encodeRegexSpec`); `strArgs == [recv, start]`
                     ## (`[recv]` for startsWith / endsWith, or when the
                     ## pattern is rejected and `start` never runs).
    iekStrFindRe     ## `find` / `matchLen` / a `findBounds` half
                     ## (`findBoundsFirst` / `findBoundsLast`) → svInt
                     ## (RFC-0005 S8ay; was a `seUnsupportedRegex` deferral).
                     ## Same `strOp` / `strArgs` as `iekStrMatch`.
    iekStrReplaceRe  ## `s.replace(re"…",x)` → the walker's per-position
                     ## unroll (S6b; RFC-0005 S8aw) or, for a receiver of
                     ## unknown length, a recursive function (S8ay); `strOp`
                     ## as `iekStrMatch`, `strArgs == [recv, replacement]`.
    iekStrCaptureRe  ## RFC-0005 S8bb: a capture group of a captures
                     ## overload's chosen match (`match` / `matchLen` /
                     ## `find` / `contains` / `findBounds` with `matches`)
                     ## → svString, `""` when the group is unset. `strOp`
                     ## as `iekStrMatch` with the entry
                     ## `capValue|<call>|<group>`; `strArgs == [recv,
                     ## start]`. Its `capWritten|<call>|<group>` twin is an
                     ## `iekStrMatch` (`strArgs == [recv, start, len]`).
    iekStrConcat     ## `a & b`            → Z3 `(seq.++ a b)`          (S3)
    iekIntToStr      ## `$i`               → Z3 `(int.to.str i)`       (S10a)
    iekStrToInt      ## `parseInt(s)`      → Z3 `(str.to.int s)`       (S10a)
    iekRadixFmt      ## Phase 16 A8: `toHex`/`toBin` on a fixed-width BV int.
                     ## `strOp` encodes `"<name>:<base>:<numDigits>"` e.g.
                     ## `"toHex:16:2"` (uint8 full-width hex) or `"toBin:2:8"`.
                     ## `strArgs[0]` is the integer operand (must lower to a BV).
                     ## Result is an svString (ITE-chain digit table, no hang).
    iekStrUnsupported ## genuinely-unsupported string op (immutability /
                      ## missing-Z3-op, e.g. `s[i]=c`, `toLower`) → S1 routing
                      ## target; lowers to a classified `seUnsupportedStringOp`.
    iekStrToLower    ## Phase 16 A9: `toLowerAscii(s)` → seq.map with BV18-ITE
                     ## fold body (ADR-0015). `strArgs[0]` is the string operand.
                     ## Result is svString (seqMapBody, quantifier-free, no hang).
                     ## Non-svString operand degrades to sxUnknown (Invariant 3).
    iekStrToUpper    ## Phase 16 A9: `toUpperAscii(s)` → seq.map with BV18-ITE
                     ## fold body (ADR-0015). `strArgs[0]` is the string operand.
                     ## Same invariants as `iekStrToLower`; ITE range 97..122 → -32.
    iekRuneToStr     ## Phase 16 A7-S2: `$r` where r: Rune → UTF-8 byte string
                     ## via `runeToUtf8Sym` (4-branch ITE, byte-level encoding).
                     ## `strArgs[0]` is the Rune's svInt term (a Z3Int operand).
                     ## Output chars ≤0xFF → byte-faithful svString (ADR-0006).
                     ## ADR-0017 Path B: additive, byte model untouched.
    iekSeqSlice      ## Round-4 (dev item 1, walker v67): `data[a..b]` /
                     ## `data[a ..< b]` slice VALUE over a seq — an
                     ## ARRAY-LAMBDA VIEW: the lowered svSeq has
                     ## `seqLen = hi - lo + 1` and
                     ## `seqData = (lambda (i) (select base (+ i lo)))`
                     ## (`Z3_mk_lambda_const` + raw `Z3_mk_select` —
                     ## element-sort-generic, quantifier-free; Z3
                     ## beta-reduces selects over the lambda natively).
                     ## Copy semantics come free: the lambda captures the
                     ## base's array AST AT SLICE TIME, so later mutation of
                     ## the base (a new store chain) cannot leak in. Bounds
                     ## follow ADR-0027: svInt proto, BV-sorted bound
                     ## declines classified. Fields: `ssBase`/`ssLo`/`ssHi`
                     ## (hi already ..<-adjusted by the parser).
    iekSeqSplice     ## RFC-0005 S8bu: the seq `spBase` with its elements
                     ## `spAt ..< spAt + spPart.len` replaced by `spPart`'s
                     ## (the same length): a `var openArray` view of a
                     ## `toOpenArray` slice written back to its storage.
                     ## Lowered as an array-lambda like `iekSeqSlice`.
    iekSeqConcat     ## RFC-0016 INT-80: `scLeft & scRight` over two seqs
                     ## (system's `&`; `seq & T` and `T & seq` take the
                     ## element as a one-element literal): length the sum,
                     ## element `i` the left's below its length and the
                     ## right's `i - len(left)` from there, an array-lambda
                     ## per data array like `iekSeqSplice`.
    iekStrStrip      ## Round-4 Slice B (ADR-0026): `strutils.strip(s,
                     ## leading, trailing, chars)` with COMPILE-TIME-literal
                     ## flags and char set → quantifier-free DECOMPOSITION
                     ## constraints (`s = pre ++ core ++ suf`; `pre`/`suf` ∈
                     ## `(union chars)*` via Z3 regex; `core`'s boundary
                     ## chars ∉ chars), asserted through the
                     ## `stripDecompConds` global sink; the expression's
                     ## VALUE is the fresh `core` string. `strArgs[0]` is
                     ## the receiver; `strOp` carries `"<L|T|LT|->:" & chars`
                     ## (the literal stripped-char set; "-" = both flags
                     ## false, identity). Non-literal flags/chars degrade at
                     ## parse time (`iekStrUnsupported`) — this kind is only
                     ## emitted for fully-literal specs.
    iekStrInOptionRegion ## Round-6 B6 (ADR-0028, option-region membership):
                     ## boolean predicate `s[start .. bound-1] ∈
                     ## ((nonzero)* "\0")*` — STAR inner segments (round-2
                     ## depth: empty keys/values and the double-NUL
                     ## terminator are themselves empty segments; `+` would
                     ## reject exactly the well-formed inputs a property
                     ## search generates). `strArgs = [recv, start, bound]`;
                     ## `strOp` unused ("" — no literal spec, unlike
                     ## `iekStrStrip`). The Z3 regex term
                     ## (`range`/`star`/`concat`/`matches`) is built entirely
                     ## at WALK time (`runtime_strings.nim`) from these three
                     ## operands — never from a user-facing pattern string,
                     ## unlike `iekStrMatch`/`iekStrFindRe`. Emitted ONLY by
                     ## `tryRecognizePairLoopIdiom`'s closed-form replacement
                     ## of the `readOptions` pair-loop shape; never reachable
                     ## from ordinary Nim surface syntax.
    iekStrSetAt      ## RFC-0005 S8ca: `s[i] = c`, the string `s` with byte
                     ## `i` replaced by the char `c` (`strArgs = [s, i, c]`):
                     ## `s[0, i) & c & s[i + 1, len)`. The index is checked
                     ## by a read before (`s[i]`, its IndexDefect fork), so
                     ## this forks nothing. S11 declined every character
                     ## write (`iekStrUnsupported`).
    iekStrChars      ## RFC-0005 S8ca: the `openArray[char]` view of a string
                     ## (`strArgs = [s]`): the walk's openArray is a seq, of
                     ## `s.len` chars, element `i` the byte `s[i]`.
    iekStrOwned      ## RFC-0016 INT-112: whether the string `s` (`strArgs =
                     ## [s]`) owns its memory (a Bool): false for a string
                     ## still on a literal's shared read-only bytes (Nim
                     ## copies them on the first `[]=`, `add` or `setLen`,
                     ## not on a write through a `var char`), a term for a
                     ## string whose ownership the walk holds as one.
    iekStrFromChars  ## RFC-0005 S8ca: the string `s` (`strArgs = [s, a]`)
                     ## after its `var openArray[char]` view `a` (a seq of
                     ## the same length) was written: byte `i` is `a[i]`.
    iekGetCurrentExn    ## Phase 15 E8: `getCurrentException()`. No-arg magic
                        ## intrinsic; the walker reads `w.frame.inFlightExn` at
                        ## lower time. Returns an opaque `svUninterpRef` keyed by
                        ## the in-flight type, or `eeNotInHandler` out of a handler.
    iekInFlightExnOf    ## RFC-0016 PRC-38b: `getCurrentException() of T`. A Bool
                        ## leaf (`exnOfTy`, T's exception type id): whether the
                        ## in-flight exception's raised type is T or a descendant,
                        ## read at lower time against the handler's record.
    iekGetCurrentExnCell ## RFC-0016 PRC-38h: the heap cell the in-flight raise
                         ## carries (its raised object), or nil when it carries none.
    iekGetCurrentExnMsg ## Phase 15 E8: `getCurrentExceptionMsg()`. No-arg magic
                        ## intrinsic; returns the in-flight exn's message string
                        ## (or "" if none), or `eeNotInHandler` out of a handler.
    iekBorrowOp         ## Phase 15 G5: a `{.borrow.}`-proc operator on a
                        ## `distinct T`. Carries the BASE operator + the two
                        ## (distinct-typed) operands. The runtime ejects both
                        ## operands to their base SymVals, applies the base op,
                        ## and — for arithmetic — RE-BOXES the result as a fresh
                        ## `svDistinct` (of `borrowDistinctTy`); for a
                        ## comparison returns the raw bool. This operates on the
                        ## G4 boxed-base value, NOT a Z3 `inject` function
                        ## application (which HANGS — see the G4 finding).
    iekLambda           ## Phase 15 Cluster C (C1, ADR-0009 D1/D8): a
                        ## value-producing lambda expression (`proc(...) = ...`
                        ## in rvalue position) with an explicit free-variable
                        ## capture list. Emitted POST-monomorphization, so
                        ## `lambdaParams`/`lambdaRetTy` carry concrete IRTypes.
                        ## The walker STUBS it (`ceNotImplemented`) in C1;
                        ## C2a builds the `(funcSym, envRecord)` `svClosure`.
    iekClosureCall      ## Phase 15 Cluster C (C1, ADR-0009 D6): a call THROUGH a
                        ## proc-valued variable (`f(args)` where `f` is a
                        ## proc-typed local/param, not a top-level proc def).
                        ## A-normalised like `isCall`. The walker STUBS it
                        ## (`ceNotImplemented`) in C1; C2b descends into the
                        ## lambda body with a GROUND per-call-site axiom.
    iekSeqLit           ## Phase 15 C4: a concrete seq literal `@[a, b, c]`
                        ## (incl. the empty `@[]`). Lowers to a CONCRETE-length
                        ## `svSeq` (seqLen pinned to the literal element count),
                        ## so a downstream HOF can take the bounded inline path.
    iekHofCall          ## Phase 15 C4 (ADR-0009): a std/sequtils higher-order
                        ## call — `filter`/`map` over `seq[T]` with a closure
                        ## argument (the closure is an `iekLambda`). Dispatched
                        ## by the walker to the inline (concrete length ≤
                        ## seqInlineThreshold) or axiom (symbolic length) path,
                        ## NOT the generic isCall descent. `fold` reaches this
                        ## node only via a hypothetical closure-taking fold;
                        ## std/sequtils `foldl`/`foldr` are TEMPLATES that the
                        ## typed macro expands to a loop before the parser runs.
    iekNil              ## Phase 15 R5 (Cluster R): the `nil` ref/ptr literal in a
                        ## comparison (`p == nil` / `nil == p`). Lowers to an
                        ## `svRef`/`svPtr` carrying the per-sort `nilConst`
                        ## (`nil_<typeId>`); `nilPointee` is the pointee type of
                        ## the ref/ptr it is compared against (resolved at parse
                        ## time from the OTHER operand). `refEq` then decides
                        ## `p == nil` as a ground equality on `Ref_T` consts.
    iekZeroValue        ## RFC-0005 S8u: Nim's zero value of `zvTy` (an
                        ## uninitialised `var t: Table[K, V]` / `HashSet[T]`
                        ## local): the walker's `defaultZero`, an empty
                        ## container. A type with no modelled zero value
                        ## declines in-band at lowering.
    iekSeqNew           ## RFC-0005 S8bc (item 5) and S8bi, unified in batch
                        ## 5: `newSeq[T](n)` / `newSeq(s, n)` (`snZeroed`:
                        ## every element `default(T)`), `newSeqUninit[T](n)`
                        ## (elements a fresh value) and `newSeqOfCap[T](n)`
                        ## (`snOfCap`: length 0, `n` only checked). Each
                        ## takes `n: Natural`; the parser guards it first
                        ## (`parseNewSeqLen`): a negative `n` raises
                        ## `RangeDefect`, one above `maxModelledInitialSize`
                        ## declines, scoped to its path.
    iekBitSet           ## RFC-0005 S8bq (item 2): an operation on builtin
                        ## `set[T]` values (`bsOp`): a literal, `contains`,
                        ## `incl` / `excl` (the new value), `+`, `-`, `*`,
                        ## `<=`, `<`, `==` and `card`.
    iekPtrCast          ## RFC-0016 INT-83: an address reinterpreted between
                        ## `pointer` and a typed `ptr`/`ref` (`cast`, or a
                        ## conversion to `pointer`): `pcArg` held at `pcTy`.

  BitSetOp* = enum
    ## RFC-0005 S8bq (item 2). An `iekBitSet` operation, and its `bsArgs`:
    bsoLit       ## `{..}`: pairs `lo, hi` (an element `e` is `e, e`)
    bsoContains  ## `contains(s, k)`: `s, k`; `k` already converted to `T`
    bsoIncl      ## `incl(s, k)`'s new value: `s, k`
    bsoExcl      ## `excl(s, k)`'s new value: `s, k`
    bsoUnion     ## `a + b`
    bsoDiff      ## `a - b`
    bsoInter     ## `a * b`
    bsoLe        ## `a <= b`: `a` is a subset of `b`
    bsoLt        ## `a < b`: a proper subset
    bsoEq        ## `a == b`
    bsoCard      ## `card(s)` / `len(s)`: `s`

  IRExpr* = ref object
    case kind*: IRExprKind
    of iekIntLit:
      ival*: int64
    of iekFloatLit:
      fval*:   float64   ## Phase 15 F2: literal value (narrowed to float32 when fwidth==32)
      fwidth*: int       ## 32 or 64
    of iekConvIntToFloat, iekConvFloatToInt:
      convOperand*: IRExpr   ## Phase 15 F5: the value being converted
      convWidth*:   int      ## target width: 32 or 64 (int->float);
                             ## 8, 16, 32 or 64 (float->int, RFC-0005 S8g)
      convSigned*:  bool     ## RFC-0005 S8g, float->int only: the target
                             ## integer type's signedness (`uint8(f)` is
                             ## unsigned). Always true for int->float.
      convSite*: string      ## K10a-float: `file:line:col` of the conversion
                             ## (float->int only; "" for a built IR), the
                             ## name of its undefined-behaviour finding
      convHasRange*: bool    ## RFC-0005 S8g, float->int only: the target is
      convLo*, convHi*: int64 ## a `range[convLo..convHi]` of the base
                             ## integer type (`Natural(f)`), whose check on
                             ## the converted value raises `RangeDefect`.
    of iekConvIntWidth:
      ciwOperand*:   IRExpr  ## Round-6 B2: the value being widened
      ciwSrcWidth*:  int     ## source width: 8, 16, or 32
      ciwSrcSigned*: bool    ## source signedness — drives zero-/sign-extend
      ciwTgtWidth*:  int     ## target width: 16, 32, or 64 (> ciwSrcWidth)
      ciwTgtSigned*: bool    ## target signedness — the result SymVal's `signed`
      ciwHasRange*: bool     ## RFC-0005 S8i: the target is a `range` (or
      ciwLo*, ciwHi*: int64  ## enum) type `[ciwLo..ciwHi]` -- `Natural(x)`,
                             ## `range[a..b](x)`, a subrange or enum
                             ## conversion. Nim checks the operand's VALUE
                             ## against the bounds (`RangeDefect`), so any
                             ## width relation is modelled here, the value
                             ## being representable in the target whenever
                             ## the check passes.
      ciwHoley*: bool        ## RFC-0016 INT-84: the target is a holey enum,
                             ## so the converted value may be a hole (Nim
                             ## checks `low .. high` only).
    of iekConvFloatRange:
      cfrOperand*: IRExpr      ## RFC-0016 int6: the float being checked
      cfrWidth*:   int         ## its width and the range's base: 32 or 64
      cfrLo*, cfrHi*: float64  ## the range's bounds (exact for float32 too)
    of iekConvIntReinterpret:
      cirOperand*:   IRExpr  ## A1 adjudication: the value being reinterpreted
      cirWidth*:     int     ## shared src==tgt width: 8, 16, 32, or 64
      cirTgtSigned*: bool    ## target signedness — the result SymVal's `signed`
    of iekMathCall:
      mathOp*:   string        ## Phase 15 F6: the std/math op name (e.g. "sqrt")
      mathArgs*: seq[IRExpr]    ## Phase 15 F6: the call arguments (1 or 2)
    of iekBoolLit:
      bval*: bool
      bvNative*: string  ## RFC-0016 HRV-07i (5): macro time only. Two
                         ## routine markers (`nativeRoutineMarker`, joined by
                         ## `\x1f`) whose native addresses the emit compares
                         ## in place of `bval` (`true`, the conservative
                         ## reading, wherever a pass rebuilds the literal).
    of iekVar:
      vname*: string
      vGlobalTy*: IRType  ## RFC-0005 S8bw: a module-level global's declared
                          ## type (`vname` is `__gl:`-named), set by the
                          ## emitter; nil for every other name. A global
                          ## read before any write is a value of this type,
                          ## not an `int` stand-in.
      vCopy*: bool        ## RFC-0005 S8bw: this read of a global only
                          ## carries its old parts back into a write of the
                          ## same global (a `valueFieldWrite` rebuild), so
                          ## its unwritten parts are not observed here.
    of iekBinop:
      bop*: IRBinop
      lhs*, rhs*: IRExpr
      bsite*: string      ## K10a-float: `file:line:col` of a signed `+`, `-`
                          ## or `*` / `div` / `mod`, the name of its
                          ## undefined-behaviour finding ("" when unknown)
      bFloatChecks*: set[CheckOption]
        ## RFC-0016 PRC-07 (float half). Of `coNan` and `coInf`, the checks
        ## the C code generator emits after this `+ - * /` when its operands
        ## are floats: the options at the routine's position for an infix
        ## operator, the build's for a compound assignment (system's generic
        ## `+=` takes the options of its definition). Empty: unchecked.
      bSiteDispatch*: bool
        ## RFC-0016 HRV-07h. A `==` of two proc values the parser writes to
        ## ask which routine a proc value holds (`splitVarProcStmt`), not a
        ## comparison of the program: answered by site, so two different
        ## routines are unequal whatever their addresses (`closureEq`).
    of iekUnop:
      uop*: IRUnop
      operand*: IRExpr
      usite*: string      ## `file:line:col` of a signed negation, the name of
                          ## its undefined-behaviour finding ("" when unknown)
    of iekField:
      obj*:        IRExpr
      fieldIx*:    int
      fieldName*:  string   ## for diagnostics; runtime dispatches by index
    of iekIndex:
      arr*:  IRExpr
      idx*:  IRExpr
    of iekArrayLit:
      lelems*: seq[IRExpr]
      lelemTy*: IRType
    of iekTupleLit:
      telems*:   seq[IRExpr]  ## the element expressions, in field order
      ttupleTy*: IRType       ## the full itTuple IRType (fields+fieldNames);
                               ## carried whole (not just one elemTy, unlike
                               ## iekArrayLit) because tuple fields may be
                               ## heterogeneous.
    of iekVariantLit:
      vlVariantTy*:   IRType      ## the full itVariant IRType (vArms,
                                   ## vDiscName, vPlainFieldNames, ...) — as
                                   ## returned by `classifyType` on the
                                   ## object-constructor node.
      vlTagOrd*:      int         ## the literal discriminant's ordinal
      vlTagName*:     string      ## diagnostic arm/tag name
      vlArmFields*:   seq[IRExpr] ## the ACTIVE arm's field exprs, in that
                                   ## arm's `VariantArm.fieldNames` order
      vlPlainFields*: seq[IRExpr] ## the shared (always-present) plain-field
                                   ## exprs, in `vlVariantTy.vPlainFieldNames`
                                   ## order
      vlZeroFilled*:  bool        ## RFC-0016 PRC-07: the constructor omits a
                                   ## field of the active arm or a plain
                                   ## field, so Nim zeroes the object before
                                   ## it writes the named ones; else its
                                   ## unwritten bytes are indeterminate
      vlDiscExpr*:    IRExpr      ## RFC-0016 HRV-07e: a SYMBOLIC
                                   ## discriminator (nil: `vlTagOrd` is it).
                                   ## Its value is one of `vlTagSet`, every
                                   ## tag of which selects the one branch
                                   ## `vlArmFields` fills (an enclosing
                                   ## `case` proved it); `vlTagOrd` is a
                                   ## member, naming the branch.
      vlTagSet*:      seq[int]    ## RFC-0016 HRV-07e: with `vlDiscExpr`
    of iekMultiVariantLit:
      mvlTy*:         IRType      ## the full itMultiVariant IRType
      mvlAxisTags*:   seq[int]    ## per axis (`mvlTy.mvAxes` order): the
                                   ## literal discriminant's ordinal
      mvlAxisFields*: seq[seq[IRExpr]]
                                   ## per axis: the ACTIVE arm's field exprs,
                                   ## in that arm's `fieldNames` order
      mvlPlainFields*: seq[IRExpr] ## `mvlTy.mvPlainFieldNames` order
      mvlZeroFilled*: bool         ## RFC-0016 PRC-NESTVAR-f (W-71f slice D):
                                   ## the constructor omits a field of the
                                   ## active chain, so Nim zeroes the object
      mvlAxisDiscs*: seq[IRExpr]   ## RFC-0016 HRV-07c: per axis, nil for a
                                   ## literal tag (`mvlAxisTags`), else the
                                   ## symbolic discriminator; such an axis's
                                   ## `mvlAxisFields` entry is EVERY arm's
                                   ## fields, in `arms` order (any arm may be
                                   ## the active one). Empty: all literal.
    of iekVariantFieldSet:
      vfsRecv*:      IRExpr       ## the variant value written into
      vfsFieldName*: string       ## the field replaced (never a discriminator)
      vfsTags*:      seq[int]     ## tag ordinals of the arms declaring it;
                                   ## empty for a plain (shared) field
      vfsVal*:       IRExpr       ## the field's new value
      vfsVariantTy*: IRType       ## RFC-0016 PRC-07 slice A: `vfVariantTy`
    of iekSeqLen:
      lenObj*: IRExpr
      lenLoc*: string            ## Round-6 B1 (siteLoc precedent, A3):
                                   ## parse-time file:line:col + `n.repr`
                                   ## for the walk-time classified-decline
                                   ## fallback arm (a receiver kind the
                                   ## svString/container backstop doesn't
                                   ## cover); "" when not populated by a
                                   ## B1-aware call site.
    of iekSeqSlice:
      ssBase*: IRExpr
      ssLo*:   IRExpr
      ssHi*:   IRExpr
      ssView*: bool    ## RFC-0005 S8bu: a `toOpenArray` view, whose
                       ## bit-vector bounds take the signed Int bridge
    of iekSeqSplice:   ## RFC-0005 S8bu
      spBase*: IRExpr
      spAt*:   IRExpr
      spPart*: IRExpr
    of iekSeqConcat:   ## RFC-0016 INT-80
      scLeft*:  IRExpr
      scRight*: IRExpr
      scAppend*: bool  ## RFC-0016 HRV-85g (989): `scLeft.add scRight` (an
                       ## `openArray` add, `&=`), the value written back to
                       ## `scLeft`: its left operand is a receiver
    of iekStrLit:
      sval*: string
    of iekContains:
      container*: IRExpr
      key*: IRExpr
    of iekTabRemovedSince:   ## RFC-0005 S8bx (item 4)
      trCur*:  IRExpr
      trBase*: IRExpr
      trMoved*: bool
        ## RFC-0016 PRC-05m. The question is instead whether `trCur` was
        ## rehashed since `trBase` (`mkTabMovedSince`): its slot count changed
        ## where both are known; where not, a key added or one removed.
      trHeld*: bool
        ## RFC-0016 PRC-05n. The question is instead whether the slot a view
        ## into `trCur` holds (fixed since `trBase`) still holds an entry
        ## after a removal (`mkTabSlotHeld`): `del`'s backshift
        ## (`delImplIdx`) may move another entry into it. A free choice.
    of iekSeqAdd, iekSetIncl, iekSetExcl, iekTableDel:
      mutRecv*: IRExpr
      mutArg*:  IRExpr
    of iekSeqDel:
      delSeq*: IRExpr
      delIdx*: IRExpr
      delShift*: bool
        ## RFC-0005 S8bl: `delete(s, i)` -- the elements after `i` move down
        ## one (`del`'s swap-with-last when false). Same defects.
    of iekSeqInsert:
      insSeq*: IRExpr
      insVal*: IRExpr
      insIdx*: IRExpr
      insGrow*: bool   ## RFC-0005 S8ar. Nim's `insert` grows the seq by
                       ## one zero element (`setLen`) BEFORE it stores
                       ## `x[i] = item`, so an `i > len` IndexDefect leaves
                       ## the seq one longer. The parser emits two
                       ## assignments: the grow phase (`insGrow`: the
                       ## Natural check of `i`, then the zero element) and
                       ## the place phase (the shift and the store, whose
                       ## IndexDefect sees the grown seq).
    of iekSeqPop:
      popSeq*: IRExpr
    of iekTableSet:
      tabRecv*: IRExpr
      tabKey*:  IRExpr
      tabVal*:  IRExpr
    of iekStrLen, iekStrAt, iekStrSubstr, iekStrFind, iekStrRfind, iekStrCount, iekStrContains,
       iekStrStartsWith, iekStrEndsWith, iekStrReplaceAll,
       iekStrSplit, iekStrJoin, iekStrMatch, iekStrFindRe, iekStrReplaceRe,
       iekStrCaptureRe,
       iekStrConcat,
       iekIntToStr, iekStrToInt, iekRadixFmt, iekStrUnsupported,
       iekStrToLower, iekStrToUpper, iekRuneToStr, iekStrStrip,
       iekStrInOptionRegion, iekStrSetAt, iekStrChars, iekStrFromChars,
       iekStrOwned:
      ## Phase 15 Cluster S (S1 scaffolding). Uniform payload: operands in
      ## `strArgs`; `strOp` names the surface op (for the unsupported
      ## diagnostic). S2–S11 read these; they are otherwise inert in S1.
      ## S6b reuses `strOp` to carry the `re"…"` PATTERN for
      ## `iekStrMatch`/`iekStrFindRe`/`iekStrReplaceRe` (no recursive IRRegex
      ## type, no new field); RFC-0005 S8ay widened it to
      ## `<entry>:<re|rex|?>:<pattern>` (`pcre_syntax.encodeRegexSpec`; a
      ## declined regex call is `iekStrUnsupported` with `regex:` before it).
      ## The pattern is read at walk time by `pcre_syntax.parsePcre`, and
      ## canonicalize already folds `strOp` into the cache key, so distinct
      ## patterns, entries and modes content-address distinctly.
      strArgs*: seq[IRExpr]
      strOp*:   string
      strRetTy*: IRType  ## Fix-slice item 5: the CALL EXPRESSION's static
                          ## Nim return type, threaded from the parser's own
                          ## `classifyType(n)` at construction. Defaults to
                          ## the `itString` sentinel (`mkStrOp`'s own
                          ## default), which is also the CORRECT answer for
                          ## every StrOpKinds member whose result type is
                          ## already implied by its `kind` alone
                          ## (`iekStrLen` -> int, `iekStrContains` -> bool,
                          ## …) — those call sites never override it. Only
                          ## `iekStrUnsupported`'s NAME-KEYED fallback arm
                          ## (an unrecognized stdlib string-method call,
                          ## `getStdlibModelFor` returns `smkUnregistered`)
                          ## is genuinely ambiguous — its real return type
                          ## could be int/bool/seq/anything — so that ONE
                          ## site passes the classified type explicitly.
                          ## `degradeStrArm` (runtime.nim) reads this to
                          ## manufacture a type-correct placeholder instead
                          ## of assuming string.
    of iekGetCurrentExn, iekGetCurrentExnMsg:
      ## Phase 15 E8: no-arg magic intrinsics; no payload. Resolved at lower
      ## time against `w.frame.inFlightExn`.
      discard
    of iekGetCurrentExnCell:
      ## RFC-0016 PRC-38h: the full `itRef` type of the cell (its nil is the
      ## answer when the in-flight record carries none).
      exnCellTy*: IRType
    of iekInFlightExnOf:
      ## RFC-0016 PRC-38b: the exception type id the in-flight one is tested
      ## against.
      exnOfTy*: string
      exnOfSlot*: string   ## RFC-0016 PRC-38c: non-empty: `e of T` over a
                           ## handler's `as e`, the record its arm holds in
                           ## this slot (`ExceptHandler.bindSlot`), not the
                           ## in-flight one.
      exnOfExact*: bool    ## RFC-0016 PRC-38f: the slot's record is of type
                           ## `exnOfTy` EXACTLY (not a subtype test); a bound
                           ## record declines. Decides which type's run-type
                           ## tags an escaping `as e` binding's cell carries.
    of iekBorrowOp:
      ## Phase 15 G5: `{.borrow.}` operator on a `distinct T`.
      borrowOp*:           IRBinop   ## the BASE operator (e.g. bAdd / bLt)
      borrowLhs*:          IRExpr
      borrowRhs*:          IRExpr
      borrowSite*:         string    ## `file:line:col` of the borrowed signed
                                     ## operator, the name of its
                                     ## undefined-behaviour finding
      borrowReturnsDistinct*: bool   ## true → re-box the base result as a fresh
                                     ## `svDistinct` (arithmetic); false →
                                     ## comparison, return the raw bool.
      borrowDistinctTy*:   IRType    ## the distinct type to re-box into
                                     ## (`itDistinct`; nil unless
                                     ## returnsDistinct). RFC-0005 S8ad: the
                                     ## TYPE, not just its name, so the
                                     ## re-box can allocate the distinct sort
                                     ## when no parameter of that type did.
      borrowUnsigned*:     int       ## RFC-0016 W-27b. 0: `borrowOp` on the
                                     ## base as it is. 8/16/32/64: a borrowed
                                     ## unsigned operator (`+%` .. `<=%`): the
                                     ## operands are read as unsigned at this
                                     ## width and an arithmetic result back
                                     ## as the signed base (system's own
                                     ## definition, `arithmetics.nim`).
    of iekLambda:
      ## Phase 15 Cluster C (C1, ADR-0009). A lambda expression.
      lambdaSite*:     tuple[siteHash: int64, declOrder: int]
                                     ## body-hash + intra-scope order index (D3)
      lambdaParams*:   seq[IRParam]  ## concrete types post-monomorphization (D8)
      lambdaBody*:     IRStmt        ## the lambda's body (descended at C2b apply)
      lambdaCaptures*: seq[string]   ## names of captured locals (free vars, D2)
      lambdaRetTy*:    IRType        ## concrete return type
      lambdaMutCaptures*: seq[string]
                                     ## RFC-0005 S9: the captures that are
                                     ## mutable locals (`var`/`for` symbols) --
                                     ## captured BY REFERENCE in Nim, so the
                                     ## walker reads them at the call, not at
                                     ## construction. A subset of
                                     ## `lambdaCaptures`; a `let`/param capture
                                     ## cannot change, and stays by value.
      lambdaAliasPairs*: seq[tuple[keep, gone: int]]
                                     ## RFC-0005 S8bh: for each pair of
                                     ## same-typed `var` formals, the body with
                                     ## formal `gone` spelled as formal `keep`
                                     ## (`lambdaAliasBodies`, parallel): the
                                     ## callee as it runs when one location is
                                     ## passed to both.
      lambdaAliasBodies*: seq[IRStmt]
      lambdaPtrLocal*: seq[bool]     ## RFC-0005 S8bh: per formal, a `ptr`
                                     ## formal every use of which stays local
                                     ## to the call (S8an's
                                     ## `ptrFormalStaysLocal`), so an `addr`
                                     ## actual may be modelled as a cell.
      lambdaOuter*: seq[string]      ## RFC-0005 S8bh: what the body can reach
                                     ## outside its formals while it runs:
                                     ## `n:<name>` per variable (a capture, a
                                     ## module-level global, transitively),
                                     ## `t:<key>` per object type a ref/ptr
                                     ## those hold may address, `*` when that
                                     ## is not known (a proc value it calls).
      lambdaFrameKey*: string        ## RFC-0016 HRV-07h: the routine as its
                                     ## stack trace prologue names it
                                     ## (`check_options.routineFrameKey`),
                                     ## "" where its code may not carry one:
                                     ## `==` against another routine is then
                                     ## declined (`routineIdentityExact`).
                                     ## HRV-07i (5): then `\x1f` and its
                                     ## code offset in the binary
                                     ## (`nativeRoutineKey`) for a routine
                                     ## the emitted code can name; at macro
                                     ## time a `\x1e` marker stands there.
    of iekClosureCall:               ## A-normalised like isCall (D6)
      ccCallee*:  string             ## name of the proc-valued variable
      ccArgs*:    seq[IRExpr]
      ccVarTys*:  seq[IRType]        ## RFC-0005 S8bh: per argument, the
                                     ## formal's type when it is a `var`
                                     ## formal (nil otherwise; empty when the
                                     ## callee has none). The walker writes
                                     ## the formal's exit value to the actual
                                     ## (an `iekVar`) after the call.
      ccAlias*:   seq[int]           ## RFC-0005 S8bh: per argument, the
                                     ## argument whose location it shares
                                     ## (itself when none); empty when none
                                     ## share. Selects `lambdaAliasBodies`.
      ccAddrArgs*: seq[int]          ## RFC-0005 S8bh: arguments that are an
                                     ## `addr lv` cell (`lambdaPtrLocal`).
      ccVarPtrSafe*: seq[int]        ## RFC-0005 S8bn (item 3): per
                                     ## argument, `IRStmt.cVarPtrSafe`'s
                                     ## code for a `var` actual.
      ccTouch*:   seq[string]        ## RFC-0005 S8bh: the variables and
                                     ## heap object types the `var`/`addr`
                                     ## actuals' locations involve (as
                                     ## `lambdaOuter`; `t:?` for a type any
                                     ## ref may address).
      ccVarLocs*: seq[VarLoc]        ## RFC-0005 S8bu: as `IRStmt.cVarLocs`,
                                     ## for this call: the walker binds a
                                     ## formal whose actual is a path into
                                     ## an address-taken variable to its
                                     ## cell (`bindVarLocs`).
      ccRetTy*:   IRType             ## RFC-0005 S8cd: the call's declared
                                     ## result type (nil for `void`): a callee
                                     ## with no target stands in a value of it.
    of iekSeqLit:                    ## Phase 15 C4: `@[a, b, c]`
      seqLitElems*:  seq[IRExpr]     ## the literal elements (concrete length)
      seqLitElemTy*: IRType          ## the element IRType
      seqLitDeclinedPlaceholder*: bool ## Round-6 N15: parse-time twin of
        ## `SymVal.isUnsupportedFieldPlaceholder` (runtime.nim). Set ONLY by
        ## `declineUnsupportedFieldRead`'s fake empty-seq stand-in, so a
        ## caller that just parsed a receiver expression can tell it declined
        ## by inspecting what `parseExpr` RETURNED — no side-channel
        ## `ctx.parseErrors.len` diff-and-inspect required. False for every
        ## ordinary seq literal (`@[..]`) and every other `zeroValueForType`
        ## stand-in.
    of iekHofCall:                   ## Phase 15 C4: filter/map/fold HOF
      hofOp*:      string            ## "filter" | "map" | "fold"
      hofSeq*:     IRExpr            ## the receiver seq expression
      hofClosure*: IRExpr            ## the closure arg (an iekLambda);
                                     ## nil for the RFC-0016 W-36i order
                                     ## ops (`isSorted`, `sorted`, and
                                     ## their `Desc` forms: by `cmp`)
      hofInit*:    IRExpr            ## fold initial accumulator (nil otherwise)
      hofRetElemTy*: IRType          ## element type of the result seq
                                     ## (map: mapper return; filter: input elem)
    of iekNil:                       ## Phase 15 R5: the `nil` ref/ptr literal
      nilPointee*: IRType            ## the pointee type of the ref/ptr it is
                                     ## compared against (an `itRef`/`itPtr` full
                                     ## type when the other operand is `ptr T`)
    of iekZeroValue:                 ## RFC-0005 S8u
      zvTy*: IRType                  ## the type whose zero value this is
      zvCap*: int64                  ## RFC-0016 W-19h: a table's slot count
        ## when it is not the default 64: the count of `initTable(n)` and
        ## its kin for a literal `n` (`slotsNeeded`), `-1` when it is not
        ## known (a computed `n`, or `clear`, which keeps the receiver's).
      zvCapVar*: string              ## RFC-0016 PRC-05m: with `zvCap` -1,
        ## the variable holding the computed `n` of `initTable(n)` and its
        ## kin (`toTable`'s `pairs.len`), whose `slotsNeeded` the lowering
        ## takes as the slot count; for `clear`, the receiver, whose count
        ## (where known) the lowering keeps; "" when none.
        ## 0 is the default. The walker tags the presence array with it
        ## (`tagTableCapacity`), so two tables of one key history and
        ## different slot counts are never the same term.
    of iekSeqNew:                    ## RFC-0005 S8bi
      snArg*:    IRExpr              ## the `Natural` argument (already guarded)
      snElemTy*: IRType              ## the element type
      snZeroed*: bool                ## elements `default(T)`, else fresh
      snOfCap*:  bool                ## `newSeqOfCap`: length 0, not `snArg`
    of iekBitSet:                    ## RFC-0005 S8bq
      bsOp*:    BitSetOp
      bsArgs*:  seq[IRExpr]          ## see `BitSetOp`
      bsSetTy*: IRType               ## the `itBitSet` of the set operand(s)
    of iekPtrCast:                   ## RFC-0016 INT-83
      pcArg*: IRExpr                 ## the address (a `ref`, `ptr`, `pointer`)
      pcTy*:  IRType                 ## the `itPtr`/`itRef` it is read as

  DiscWriteMode* = enum
    ## RFC-0005 S8cp (item 2). What an assignment to a discriminator does.
    dwmChecked   ## outside `{.cast(uncheckedAssign).}`: `FieldDefect` when the new
                 ## value selects another branch, and the branch's fields kept
    dwmZeroing   ## inside it, on an object Nim knows has a destructor and with no
                 ## nominal field type that could hold a hook: no raise; a value
                 ## different from the old one destroys the case's active fields
                 ## and zeroes its memory, same branch or not (probed natively)
    dwmHavoc     ## inside it, any other object: no raise, and a different value
                 ## either keeps the bytes or zeroes them, by whether the object
                 ## has a hook, which a macro cannot read. The new arm holds any
                 ## value (`feUncheckedDiscBytes`)

  IRStmtKind* = enum
    isBlock
    isIf
    isLet
    isAssign          ## #145: env reassignment for mutations
                      ## (s = newSeq, t = newTable, etc.)
    isWhile           ## Phase 6: bounded loop k-unrolled per
                      ## `SymexSettings.maxLoopUnwind`.
    isBreak           ## Phase 6: terminate enclosing loop body.
    isContinue        ## Phase 6: skip to next iteration's guard.
    isReturn          ## `return [expr]` — terminate this path; in callees
                      ## the optional value binds the call's return symbol
    isAssert          ## `symexAssert(cond)` — under a label target,
                      ## tighten path condition with cond; under
                      ## `tAssertionViolation`, fork to search for
                      ## `not cond` reachability
    isAssume          ## Phase 16 SND-2 (ADR-0019): `symexAssume(cond)` —
                      ## FILTER/PRUNE semantics, distinct from `isAssert`.
                      ## Conjoins `cond` into the path condition like
                      ## `isAssert`, but NEVER forks an `AssertionDefect` —
                      ## `symexAssume` cannot itself be "violated" in the
                      ## sense that opens a defect-search fork. Raises
                      ## arising from EVALUATING `cond` (e.g. a div-by-zero
                      ## inside the assumed expression) still surface — only
                      ## the assert-specific defect fork is omitted. A
                      ## distinct IR kind (not a bool flag on isAssert) so
                      ## Nim's `case`-exhaustiveness compiler-forces every
                      ## switch site to decide how isAssume behaves.
    isCall            ## A-normalised call to a user-defined proc; lookup
                      ## via `SymexProgram.procs[callee]`, walk the body
                      ## under arg bindings, bind retval to the named
                      ## fresh symbol if non-void
    isVariantField    ## Phase 11 cycle 5: A-normalised variant
                      ## arm-field access `let r = obj.field`. The
                      ## walker forks: in-arm path adds `disc IN
                      ## matchingTags` to pc and binds `r`; out-of-
                      ## arm path adds the negation and (under
                      ## stkFieldDefect target) is solved for a
                      ## witness.
    isVariantReassign ## Phase 11 cycle 6: `obj.kind = tagLiteral` —
                      ## reassigns the discriminator of a variant
                      ## variable in env. The walker updates vDisc
                      ## to the literal tag's BV constant and zero-
                      ## initialises the new arm's primitive fields
                      ## (Nim's runtime semantics).
    isVariantReassignSymbolic ## Phase 14 cycle A4 (ADR-0003 D4).
                      ## `obj.kind = symbolicRhs` — walker forks one
                      ## path per arm-ordinal of the discriminator's
                      ## enum domain; each path is constrained
                      ## `rhsExpr == k_ord`. Existing arm-field
                      ## SymVals are PRESERVED across the fork
                      ## (no zero-init — that's the static-tag
                      ## path's job per ADR-0003 D4).
    isVariantConstructSym ## Round-6 A3 (ADR-0029). `T(disc: symbolicExpr,
                      ## plainField: e, ...)` — a SYMBOLIC-discriminant
                      ## variant object CONSTRUCTOR, A-normalised (M5 idiom):
                      ## the parser hoists a fresh result temp and emits this
                      ## STATEMENT into the preamble rather than lowering the
                      ## constructor as an `iek*` expression (fork-per-tag
                      ## needs `paths`/`WalkCtx`, unavailable inside `lower()`
                      ## — see `iekVariantLit`'s doc comment). Clones
                      ## `isVariantReassignSymbolic`'s fork-per-tag shape
                      ## (one path per feasible tag, each constrained
                      ## `discExpr == tag_ord`) with the deliberate
                      ## divergence the ADR calls out: reassignment PRESERVES
                      ## arm fields; construction has no "active arm" data to
                      ## carry (Nim itself accepts a non-constant discriminant
                      ## in constructor syntax only when NO arm-specific field
                      ## is set — only `vcsPlainFields` ever carries parsed
                      ## constructor exprs), so EVERY declared arm's fields
                      ## allocate FRESH-UNCONSTRAINED, independently, in EACH
                      ## fork. `vcsTagSet` is the parse-time (possibly
                      ## `case`-branch-NARROWED, lexical/per-proc-body only —
                      ## never crossing a proc boundary) feasible-tag set;
                      ## the walker's own `maxVariantConstructorForks`
                      ## STRUCTURAL budget check (against `vcsTagSet.len`,
                      ## before any solver work) classifies a decline
                      ## (`beBudgetExhaustedUnmodelled`, RFC-0005 S6a) when
                      ## exceeded — a WALK-TIME
                      ## site with no `NimNode` to build a `siteMsg` from, so
                      ## `vcsLoc` carries the file:line:col + `n.repr`
                      ## components captured at PARSE time and rendered
                      ## VERBATIM into that decline's message.
    isIndex           ## A-normalised array index `let r = arr[idx]`.
                      ## Symbolic indexes fork the path: in-bounds path
                      ## adds `0 <= idx < N` to pc and binds r to the
                      ## ite-chain over elements; OOB path adds the
                      ## negation and (if target = stkIndexError) records
                      ## a witness.
    isIndexAssign     ## N14 (RFC-chapulin-hardening bucket-2): A-normalised
                      ## seq element ASSIGNMENT `xs[idx] = v`. Mirrors `isIndex`'s
                      ## own OOB fork (same `0 <= idx < len` predicate, same
                      ## `IndexDefect` target) but rebinds `iaRecvName` in the
                      ## surviving env to a NEW `svSeq` whose backing array is
                      ## `store(old.data, idx, v)` (`storeSeqElem`, the same
                      ## helper `lowerSeqLit`/HOF map already use for
                      ## construction) instead of binding a fresh read result.
    isSeqPop          ## N14 (RFC-chapulin-hardening bucket-2): A-normalised
                      ## `let r = mySeq.pop()`. Unlike `isIndexAssign` (single
                      ## env rebind) or `del`'s `isAssign`+`iekSeqDel` route
                      ## (single rebind, no return value), `.pop()` needs BOTH
                      ## a fresh return-value bind (`spRetName` = the popped
                      ## element, matching real Nim semantics) AND a receiver
                      ## rebind (`spRecvName`, length-1) in the SAME statement
                      ## — the shape no existing statement/expression kind
                      ## carries, hence its own kind rather than reuse. Forks
                      ## `IndexDefect` on an empty seq (Nim's own `pop()`
                      ## semantics), mirroring `isIndex`'s unconditional
                      ## Phase 16 D1a fork.
    isTargetLabel     ## `symexTarget("name")`
    isRaise           ## Phase 15 E1: `raise newException(T, msg)` or bare
                      ## `raise` (re-raise). Structural in E1 — the walker
                      ## stubs a classified `eeRaiseUnimplemented` error;
                      ## real raise-flow semantics land E2b+.
    isTry             ## Phase 15 E1: `try: … except T: … finally: …`.
                      ## Structural in E1 — walker stubs
                      ## `eeTryUnimplemented`; handler dispatch lands E3+.
    isDeref           ## Phase 15 R1a (ADR-0010): A-normalised `p[]` read,
                      ## binding a fresh let-name to the dereferenced value.
                      ## Structural in R1a — the walker STUBS it with a
                      ## classified `heUnresolvedRef`; the real `select` on
                      ## `path.heaps[T]` lands R3. `dPtrFamily` distinguishes a
                      ## `ptr T` deref (R8) from a `ref T` deref.
    isNew             ## Phase 15 R1a (ADR-0010): `new(T)` allocation, binding a
                      ## fresh ref let-name. Structural in R1a — the walker STUBS
                      ## it with `heUnresolvedRef`; the freshness counter
                      ## (`path.allocCounters`) lands R2.
    isDerefWrite      ## Phase 15 R3 (ADR-0010): `p[] = v` — a heap WRITE through
                      ## a ref/ptr deref. STRUCTURAL at R3: the walker STUBS it
                      ## with a no-op (`discard`) so a write-then-read SUT type-
                      ## checks and the read resolves through the FREE heap array.
                      ## The real `store(path.heaps[T], p, v)` semantics (and the
                      ## read-after-write / per-path isolation it enables) land R4.
    isUndefined       ## RFC-0016 PRC-07: the path reaching this node performs
                      ## an operation C leaves undefined (the object conversion
                      ## `objChecks` no longer checks). The walker ends the path
                      ## through `haltUndefined`, so what precedes it stays
                      ## exact and what follows is not modelled.
    isUnsupported     ## any AST kind the Phase-1 parser doesn't model
    isUnsafeCast      ## Phase 15 R11 (ADR-0010, RFC §R11): an unsafe POINTER
                      ## MATERIALISATION (`cast[ptr T](...)`, `addr x`,
                      ## `unsafeAddr x`) whose raw machine address is unmodelable
                      ## in the logical-heap model. The walker HALTS the path
                      ## with a classified `heUnsafeCast` (sevError) → sxUnknown
                      ## (Invariant 3 — no silent fallback). `ucReason` records
                      ## which pattern was routed (`"cast[ptr T]"`/`"addr"`).
    isTabKeys         ## RFC-0005 S8bc (item 6): `tkRetName := keys of tkRecv`,
                      ## the key sequence a `for` over a `Table`'s `pairs` /
                      ## `keys` / `values` walks. The walker binds a fresh
                      ## `seq[K]` whose length is the table's size and whose
                      ## first elements are distinct present keys (see the
                      ## walk arm); the ORDER is free -- Nim's is the hash
                      ## order -- so the path is replay-gated
                      ## (`feTableIterOrder`).
    isSetLen          ## RFC-0005 S8bl (item 1): `slRetName := setLen(slBase,
                      ## slLen)`, the value system's `setLen` magic leaves in
                      ## its `var` argument: the first `slLen` elements (or
                      ## bytes), the rest the element's zero (a string's
                      ## `'\0'`). The parser has guarded `slLen` (`RangeDefect`
                      ## below 0) and writes the result back to the argument.

  IRBranch* = object
    cond*: IRExpr     ## guard for this arm (already negation-folded for elif)
    body*: IRStmt
    edgeSlot*: int = -1
      ## RFC-0016 slice 114ab8. The native coverage slot of this arm: the
      ## literal of the `recordEdge(slot)` `{.cover.}` put as the arm's first
      ## statement, read verbatim before the parser deletes the call. -1 when
      ## the arm is not instrumented or the parser synthesised it.

  ExceptHandler* = object
    ## Phase 15 E1. One `except [T, …]: body` (or bare `except: body`) arm
    ## of an `isTry`. `typeIds` empty ⇒ bare catch-all `except:`.
    typeIds*: seq[string]  ## qualified Nim exception type names
    body*:    IRStmt
    bindSlot*: string      ## RFC-0016 HRV-21b. Non-empty when the arm's
                           ## `as e` is raised in its body (`raise e`): the
                           ## walker holds the caught exception under this
                           ## name while the arm runs, and `raise e` raises
                           ## that value (`raiseSlot`), not the in-flight one.

  VarLoc* = tuple[temp, root: string; path: seq[string]; mode: string;
                  tys: seq[IRType]]
    ## RFC-0016 SND-STRLIT-E: `tys`, for a `strchar` path of field steps
    ## through refs, the full type of the object each step is a field of
    ## (the walk's own pointee of a ref field is a depth-truncated
    ## placeholder with no field list); empty when not recorded.
    ## RFC-0005 S8bs. Where an argument the walk passes as a value came from
    ## (`IRStmt.cVarLocs`), when Nim passes it by address or shares its
    ## memory. `mode` is:
    ##   * `var`: `temp` is the temporary a `var` actual that is not a
    ##     variable is copied through and written back from;
    ##   * `addr`: `temp` is the cell an `addr lv` actual is for the call;
    ##   * `ptr`: `temp` is `#<k>`, the `k`-th argument, a by-value one Nim
    ##     passes by address (an array, an inheritable object, an object or
    ##     tuple larger than three words);
    ##   * `copy`: likewise, one Nim copies but whose seq or string memory
    ##     the copy shares (a seq, a string, an object or tuple holding one);
    ##   * `ref` (RFC-0005 S8ca): `temp` is the copy-in/copy-out temporary of
    ##     a `var` actual in a field of an object behind a ref (`grb.x`), and
    ##     `root` the temporary holding that ref (read once, at the call):
    ##     the formal is bound to the object's cell along `path`.
    ## The location is the variable `root` along `path`: a field step is
    ## the field's name, an index step `[` and the IR name of a `let`
    ## holding the index, and `?` a step the walk cannot follow.

  ViewTraceIR* = tuple[alias: int; ivName: string; strs: seq[string];
                       keyBool: bool;
                       states: seq[tuple[iter: int; present: seq[int64];
                                         holds: bool; held: int64;
                                         reset: bool]]]
    ## RFC-0016 PRC-05n step 4d (`IRStmt.cViewTraces`).
  IRStmt* = ref object
    case kind*: IRStmtKind
    of isBlock:
      stmts*: seq[IRStmt]
      blkArith*: ArithStamp
        ## RFC-0016 W1-d2c. No claim except on a routine's body block
        ## (`withCheckDeclines`). RFC-0016 review D2: sealed, the scope is
        ## private to `arith_regime`, so only `stampFor` makes a claim.
      blkFacts*: RoutineArithFacts
        ## The facts `blkArith` was decided from: the emit writes them as a
        ## literal and the generated code re-decides (`stampFor` is const-pure).
      blkScoped*: bool
        ## RFC-0016 PRC-07, int6. A routine body, in every build: the body is
        ## walked under `blkOn`, the effective set of `rangeChecks`,
        ## `boundChecks`, `fieldChecks`, `objChecks` it is compiled with
        ## (`withCheckScope`): the build's, less what its position pushed off,
        ## plus what it pushed back on. Every body is scoped, which keeps it
        ## from inheriting its caller's.
      blkOn*: set[CheckOption]
      blkLabel*: string
        ## RFC-0005 S8m. "" for a plain statement sequence. Non-empty: a
        ## BREAK TARGET -- a source `block` some `break` leaves, or the
        ## parser's synthetic body block a `for` loop's `continue` (or an
        ## unrolled loop's `break`) leaves. An `isBreak` whose `brkLabel`
        ## names it resumes after the block. The label is a parse-time synth
        ## name, unique per program.
    of isIf:
      branches*: seq[IRBranch]
      elseBody*: IRStmt          ## nil if no `else:` clause
      ifValue*: bool
        ## RFC-0016 HRV-13e item 2. Set on the `if` an if-EXPRESSION lowers
        ## to when it is one `if`/`else` whose arms each bind the result temp
        ## from an expression with no preamble. The explore walk forks it as
        ## any `if`. The concolic follow walk (`mergeValueIf`) does not
        ## record it as a decision: it joins the two arms into one path whose
        ## temp is `ite(cond, then, else)`, so a flip can choose either arm
        ## of a pure value-level `if` instead of keeping the followed one.
      ifJoin*: bool
        ## RFC-0005 S8w. Set only on the guards `lowerShortCircuitParts`
        ## (`dsl_parser.nim`) synthesises for an `and`/`or` chain: one
        ## branch, no `else`, a body that is the next operand's evaluation.
        ## The walker (`runtime.nim`'s `isIf` arm, `mergeJoinPaths`) joins
        ## the body's single survivor and the skip path back into ONE path
        ## (path condition `base and (armConds or not guard)`, each differing
        ## scalar an `ite`), so an operand of the other operator (`(a or b)
        ## and (c or d)`) no longer hands two paths to the rest of the
        ## chain: m such operands forked 2^m paths. A pair it cannot join
        ## exactly (a composite value that differs, a heap or taint that
        ## differs, more than one body survivor) stays two paths, as before.
      elseEdge*: int
        ## RFC-0016 slice 114ab8. The native coverage slot of the `else:` arm
        ## (`IRBranch.edgeSlot`'s twin): -1 when there is no instrumented
        ## source `else:` (none, or a synthetic one).
    of isLet:
      lname*: string
      lty*: IRType
      lvalue*: IRExpr
      lIsIntOffsetLocal*: bool
        ## RFC-chapulin-hardening B7r2 (walker v88). Parse-time-captured
        ## companion to `IRParam.isIntOffset`, for the case that flag
        ## cannot cover: a scan/pair-loop counter seeded directly from an
        ## INT LITERAL (`var pos = 2`), not a formal param or a bare-
        ## symbol rebind of one — `collectIntOffsetParams`'s own
        ## `findRootParam` correctly declines to trace THROUGH a literal
        ## (there is no param to promote), leaving the local BV-allocated
        ## by the type-driven `intLitProto` default, which fails
        ## `iekStrSubstr`/`iekStrInOptionRegion`'s CR-17 Int-sortedness
        ## check. Set by `collectIntOffsetLiteralLocals` (`dsl_parser.nim`)
        ## via `ctx.intOffsetLiteralLocals`; consumed by the `isLet`
        ## walker arm (`runtime.nim`) to select an `svInt` proto instead
        ## of `intLitProto(lty)`'s BV default — sound unconditionally (a
        ## literal's value is already known at parse time; no def-use
        ## tracing risk, unlike a param whose caller-supplied value is
        ## only symbolically known). A no-op for a non-literal `lvalue`
        ## (the proto is ignored by `lower`'s `iekVar` arm either way).
      lIsVarCopy*: bool
        ## RFC-0016 PRC-05j (walker 743). The binding is a `var` section's:
        ## Nim copies its value on every setting (a `var` is never a
        ## cursor), so it holds none of the memory it was bound from. A
        ## `let` (false) may be a cursor under orc and arc. Read by
        ## `bindsViewWholeShape`; part of the statement's cache key.
      lDupFormal*: bool
        ## RFC-0016 HRV-79p (walker 1032). A `var` binding whose value is a
        ## plain (not `var`, not `sink`) formal of the routine that declares
        ## the binding (not a capture): never moved and never a cursor, so
        ## the copy's buffer holds exactly the formal's length (probed c and
        ## cpp, debug, release, ASan: `var s = p`, capacity `p.len`). The
        ## walker stamps that capacity; part of the statement's cache key.
    of isAssign:
      aname*: string
      avalue*: IRExpr
      aMove*: AssignMove
        ## RFC-0016 HRV-79o S4. Set by `lambdaSeqMoves` on `dst = src` of a
        ## seq local; read by `seqCapNamed`; part of the statement's key.
    of isWhile:
      wcond*: IRExpr
      wbody*: IRStmt
      wHasAssumedBound*: bool  ## N20 (RFC-chapulin-hardening bucket-2):
                         ## parse-time signal (`collectAssumedLoopBound`,
                         ## dsl_parser.nim) — the guard references a variable
                         ## ALSO constrained by a preceding `symexAssume` in
                         ## the same proc body. Lets the k-unroll-exhaustion
                         ## classification (`beBudgetExhaustedAssumedBound`
                         ## vs. `beBudgetExhausted`) distinguish "an assumed
                         ## bound exists but the structural k-unroll can't use
                         ## it" from "genuinely unbounded" — see that error
                         ## kind's own doc comment for the full mechanism.
                         ## Default `false` for every non-generic-while
                         ## construction site (the closed-form scan
                         ## recognizers never build a plain `isWhile`).
      wCounted*: bool  ## RFC-0016 slice 114ac'''. The lowering of a `for`
                       ## over a `Table`/`OrderedTable` (`parseTableForLoop`):
                       ## the guard is `iv < trip`, `iv` a fresh counter from
                       ## 0 raised by one at the end of every iteration (a
                       ## `continue` reaches it) and written nowhere else,
                       ## `trip` the entry length fixed before the loop. Its
                       ## trip count is the length the run's pins fix, so the
                       ## concrete follow (`walkWhileFollowConcrete`) unwinds
                       ## it while the pins decide every guard, past
                       ## `maxLoopUnwind`. `false` at every other site.
    of isBreak:
      brkLabel*: string
        ## RFC-0005 S8m. "" leaves the innermost LOOP (`isWhile`), skipping
        ## any labelled block between. Non-empty: leaves the innermost
        ## enclosing `isBlock` with that `blkLabel`. The parser resolves every
        ## source `break` (labelled or not, `for`-loop `continue` too) to the
        ## construct Nim leaves.
    of isContinue:
      discard
    of isReturn:
      retExpr*: IRExpr   ## nil for void returns; callees use this to
                         ## carry the value back to the caller
    of isCall:
      callee*: string
      cargs*: seq[IRExpr]
      retName*: string   ## "" for void; else the fresh let-name the
                         ## return value binds to
      retTy*: IRType     ## return type; tBool() sentinel when void
      opaque*: bool      ## #137: when true, the walker doesn't
                         ## resolve the body — fresh retSym + path
                         ## uncertainty. Used for IO / effectful
                         ## stdlib procs.
      opaqueInert*: bool ## #163 slice 4: parse-time proof that this
                         ## opaque call cannot affect the SUT's symbolic
                         ## state — statement position (no bound result)
                         ## AND every actual argument is plainly
                         ## value-typed (`isInertOpaqueCall`,
                         ## dsl_parser.nim). Meaningless unless `opaque`
                         ## is also true. When set, the walker's
                         ## `#137` arm (runtime.nim) is a no-op: no
                         ## taint, no `w.sawUnknown`. Default `false`
                         ## for every non-opaque call and for any opaque
                         ## call the predicate did not clear.
      retIntOffsetPositions*: seq[int]  ## Round-6 B5 (ADR-0028 Leg 1,
                         ## chained composition): 0-based `retTy` tuple
                         ## positions (or `@[0]` for a bare, non-tuple
                         ## `itInt` return) that `calleeIntOffsetReturnPositions`
                         ## (dsl_parser.nim) proved are the CALLEE's own
                         ## recognized scan closed form's index symbol —
                         ## i.e. a genuine Sequence-theory Int (`iekStrFind`'s
                         ## own result), not a BV. The call's fresh retSym
                         ## placeholder (`freshRetSym`, runtime.nim) allocates
                         ## those positions as `svInt` directly instead of the
                         ## type-driven BV default, so a caller that
                         ## destructures the position into a local and passes
                         ## it on as ANOTHER scan's offset satisfies
                         ## `iekStrSubstr`/`iekStrFind`'s CR-17 Int-sortedness
                         ## requirement without a bv2int bridge. Empty ("no
                         ## positions traced") for every ordinary call —
                         ## purely an ADDITIVE precision gain, never a
                         ## soundness lever (an untraced position just keeps
                         ## the pre-existing BV default).
      opaqueHavoc*: seq[string]
                         ## RFC-0005 S8as. For an INERT opaque call
                         ## (`opaqueInert`): the IR names of the module-level
                         ## variables (and, for a routine declared inside
                         ## another, the captured enclosing variables) its
                         ## body may write -- its effect summary
                         ## (`opaqueWriteSummary`, dsl_parser.nim). The walk
                         ## rebinds each to a fresh value of its type and
                         ## records `feGlobalHavoc` (`dcFreshSymbol`). A call
                         ## whose summary is unbounded is not inert at all.
      opaqueHeapTys*: seq[IRType]
                         ## RFC-0005 S8ax. For an inert opaque call: the
                         ## `ref`/`ptr` types whose cells it may write (its
                         ## arguments', globals' and captures' types reach
                         ## them). The walk havocs each pointee's heaps.
      opaqueHeapAll*: bool
                         ## RFC-0005 S8ax. For an inert opaque call: it may
                         ## write any heap cell (a cast, inline assembly, a
                         ## method, a foreign routine, an untyped pointer).
      opaqueRaises*: seq[string]
                         ## RFC-0005 S8ax. For an inert opaque call: the
                         ## catchable exception types it may raise (its
                         ## inferred `raises` list). The walk forks a raise
                         ## of each.
      opaqueWhy*: string
                         ## RFC-0005 S8ax. For an opaque call that is not
                         ## inert: why its effects cannot be summarised
                         ## (named in its `feOpaqueCallUnmodelled`).
      opaqueDefects*: seq[string]
                         ## RFC-0005 S8be. For an inert opaque call: the
                         ## `Defect` types its body may raise, which no
                         ## `raises` list names (`opaqueDefectTypes`;
                         ## `"Defect"` for one the scan cannot name). The
                         ## walk forks a raise of each. Replaces S8ax's
                         ## `opaqueMayDefect` flag, which forked none.
      opaqueUndefined*: set[UbKind]
                         ## RFC-0016 K10b (section 9.1 item 3). For an inert
                         ## opaque call: the whole-run gate's answer for its
                         ## body, the undefined-behaviour kinds the
                         ## parameterised `scanOpaqueDefects` found it may
                         ## reach (an unchecked signed op in a checks-off
                         ## owner, an unsigned divisor, a float -> int
                         ## conversion, `ubTailUnverified` for a body it
                         ## cannot read). Read only by the gate's second walk;
                         ## the explore walk forks `opaqueDefects` as before.
      opaqueUndefinedFixed*: set[UbKind]
                         ## RFC-0016 W3-z R7. The part of `opaqueUndefined`
                         ## that holds whatever routine a proc-valued variable
                         ## the body calls through holds (`opaqueUndefinedVia`
                         ## adds `ubTailUnverified` to it, which a replay may
                         ## replace by what the routine it ran reaches).
      opaqueUndefinedVia*: seq[string]
                         ## RFC-0016 W3-z R7. The module-level proc-valued
                         ## variables the body calls through, by IR name
                         ## (`dsl_parser.procValueSites`).
      cGuardRoots*: seq[string]
                         ## RFC-0005 S8an. The IR names of the ROOT
                         ## variables of this call's `var` and `addr`
                         ## actuals. The walk passes those by copy-in/
                         ## copy-out; that is Nim's semantics only while the
                         ## callee cannot reach the root another way. A root
                         ## that is a module-level global, or a capture of
                         ## the callee, is therefore withheld from the
                         ## callee, and a callee that touches it declines
                         ## (`isCall`). Empty for a call with neither.
      cVarLocs*: seq[VarLoc]
                         ## RFC-0005 S8bs. The location of each argument
                         ## this call passes by copy-in/copy-out that is a
                         ## path into a routine's variable (`VarLoc`). When
                         ## that variable has an address cell in the walk
                         ## (`addr b` taken), the callee can reach the
                         ## location through a pointer too: the walk binds
                         ## the `var` formal to the cell at that path, so
                         ## the callee's writes through the two are one
                         ## location in its order, or declines.
      cVarPtrSafe*: seq[int]
                         ## RFC-0005 S8bn (item 3). Per argument, what a
                         ## `var` actual's location is to a `ptr` of unknown
                         ## origin (`varActualPtrSafety`): 0 a location one
                         ## may address (a global, a heap cell, a local whose
                         ## address is taken, any other shape), 1 a local
                         ## whose address is never taken (no pointer's
                         ## target), 2 the caller's own `var` formal passed
                         ## on (whatever its own actual is). Empty when the
                         ## call has no `var` actual.
      cViewAliases*: seq[tuple[viewArg, tabArg: int; keyName, tabField, viewName: string;
                                byAddr: bool; goneName, lenName: string]]
                         ## RFC-0005 S8bx (item 3). In the body of a `for`
                         ## over a Table's `mpairs` / `mvalues`, a call that
                         ## receives both the loop variable (`viewArg`, a
                         ## `var` formal: Nim's `var V` view of the slot) and
                         ## the table itself (`tabArg`): one location under
                         ## two formals. `keyName` names the loop's key in the
                         ## caller. The walker keeps the two formals equal
                         ## statement by statement in the callee
                         ## (`AddrCellEntry.slot`, `syncAddrCells`). Empty for
                         ## every other call. RFC-0005 S8cn: `tabField`, the
                         ## dotted field path from a `tabArg` that holds the
                         ## Table to the Table ("" for the Table itself).
                         ## RFC-0016 PRC-05i: `viewArg` -1, the call
                         ## receives the Table while the body holds a pointer
                         ## to the loop variable `viewName` (its address
                         ## cell is the slot's cell in the callee); ""
                         ## for every other entry.
                         ## RFC-0016 PRC-05l: `byAddr`, the `viewArg`
                         ## formal is by value but Nim passes it by address
                         ## (`ccgIntroducedPtr`: over three words, not
                         ## `{.bycopy.}`), so it is the slot's location as a
                         ## `var` view is; false for every other entry.
                         ## RFC-0016 PRC-05n: `goneName` and `lenName`, the
                         ## caller's names for the `mpairs` loop's state:
                         ## whether the view is on a slot its key has left,
                         ## and the Table's entry count when the loop began
                         ## (a one-entry Table's emptied slot is its key's
                         ## home). "" for a seq view.
      cFormalPass*: seq[tuple[arg: int; byAddr: bool]]
                         ## RFC-0016 PRC-05l-b. For a by-value formal of an
                         ## object, tuple or array type whose actual is the
                         ## caller's own formal or a `for` variable (a view
                         ## its frame or loop may hold of a Table's slot,
                         ## `bindViewAliases`, `markViewAliases`), in a call
                         ## also handing an actual to a `var` formal: whether
                         ## Nim passes it by address (`byAddr`: not on the
                         ## copied allowlist, `typeCopiedByValue`), when it
                         ## is the same location, or copies it at the call.
                         ## Empty for every other call.
      cViewTraces*: seq[ViewTraceIR]
                         ## RFC-0016 PRC-05n step 4d. For a `cViewAliases`
                         ## entry (`alias`, its index) of an `mpairs` loop
                         ## whose layout is simulated at parse time
                         ## (`tableWalkSim`, exact): the view's slot at each
                         ## point (`tabslots.viewTrace`), selected in the
                         ## callee by the iteration (`ivName`) and the keys
                         ## present. Plain values (the call is re-emitted as
                         ## literals); a key is an integer, a string key's
                         ## id into `strs`, or a bool (`keyBool`).
    of isIndex:
      ixRetName*: string
      ixArr*:     IRExpr
      ixIdx*:     IRExpr
      ixElemTy*:  IRType
      ixLoc*:     string   ## Round-6 B1 (siteLoc precedent, A3): parse-time
                            ## file:line:col + `n.repr` for the walk-time
                            ## classified-decline fallback arm; "" when not
                            ## populated by a B1-aware call site.
      ixLo*:      int64    ## RFC-0005 S8z. An ARRAY receiver's first index
                            ## (`array[1..3, T]`: 1; an enum's first ordinal).
                            ## The walker's array is positional, so Nim's
                            ## index `i` is element `i - ixLo`, and the bounds
                            ## check is `ixLo <= i < ixLo + len`. 0 for every
                            ## other receiver, and for a positional index the
                            ## parser builds itself (the `for x in arr`
                            ## unroll).
      ixCheckOnly*: bool    ## RFC-0005 S8bw. The read Nim's index check makes
                            ## before an element write at a symbolic index
                            ## (`valueFieldChecked`): its value is never
                            ## used, so it observes no unwritten part of a
                            ## global.
      ixUnchecked*: bool    ## RFC-0016 PRC-07. An array indexed by a value of
                            ## its own index type (`range`/enum), in a build
                            ## whose range checks are off: Nim emits NO check,
                            ## so an out-of-range value reads out of the array
                            ## in C (undefined), where a checked build raised
                            ## at the conversion that made the value.
    of isIndexAssign:
      iaRecvName*: string  ## the seq-typed local/param NAME being rebound —
                            ## the parse site (dsl_parser.nim's `nnkAsgn` arm)
                            ## only ever recognizes a bare `nnkSym` receiver
                            ## (matching the pre-existing `itTable`/`itString`
                            ## sibling arms one case up), so there is no
                            ## general receiver-expr to carry, unlike `isIndex`'s
                            ## `ixArr` (which also handles the `bytes(lit)[i]`
                            ## CR-20 exception — assignment has no literal-base
                            ## analogue).
      iaIdx*:      IRExpr
      iaVal*:      IRExpr
      iaLoc*:      string  ## siteLoc-captured `file:line:col: <repr>`, same
                            ## idiom as `ixLoc`, for the walk-time decline
                            ## fallback (non-svSeq receiver / placeholder).
      iaLo*:       int64   ## RFC-0005 S8z. `ixLo`'s twin: an array
                            ## receiver's first index (0 for a seq).
      iaUnchecked*: bool   ## RFC-0016 PRC-07. `ixUnchecked`'s twin.
      iaElemHook*: ElemHook ## RFC-0016 HRV-79o. The element type's lifetime
                            ## class, read by the parse (`elemHookOf`).
      iaEntryLen*: string  ## RFC-0016 HRV-79o. The `let` holding the seq's
                            ## length read BEFORE the value was parsed, set
                            ## only when parsing the value hoisted statements
                            ## ahead of this one (a call inside an operator
                            ## operand). Natively the bounds check reads that
                            ## length; a hoisted call that changed it leaves
                            ## the statement reading the new one.
    of isSeqPop:
      spRecvName*: string  ## the seq-typed local/param NAME being shrunk —
                            ## same bare-`nnkSym`-only scope as `iaRecvName`.
      spRetName*:  string  ## fresh let-name bound to the popped element.
      spLoc*:      string  ## siteLoc idiom, same purpose as `iaLoc`.
      spElemTy*:   IRType  ## RFC-0005 S8ba: the element type, so a declined
                            ## pop binds `spRetName` to a fresh value of it
                            ## (nil from a pre-S8ba caller: left unbound).
    of isVariantField:
      vfRetName*:       string
      vfRecv*:          IRExpr
      vfFieldName*:     string
      vfFieldTy*:       IRType
      vfMatchingTags*:  seq[int]  ## tag ordinals of arms containing
                                  ## `vfFieldName`
      vfLoc*:           string    ## RFC-0016 PRC-07: the source position, for
                                  ## the access's undefined-behaviour site
                                  ## (identity only, not canonicalised)
      vfWrite*:         bool      ## RFC-0016 PRC-07: the access is the check
                                  ## of a write `v.f = x` (the same
                                  ## identity-only status as `vfLoc`)
      vfVariantTy*:     IRType    ## RFC-0016 PRC-07 slice A: the receiver's
                                  ## variant type, for the C layout of a
                                  ## wrong-branch access with `fieldChecks`
                                  ## off (nil: none known). Identity only, as
                                  ## `vfLoc`: the receiver's static type is
                                  ## already in the program's key.
    of isVariantReassign:
      vrObjName*:       string    ## the variant variable in env
      vrNewTag*:        int       ## the new tag ordinal
      vrTagName*:       string    ## diagnostic, e.g. "skSquare"
      vrBranches*:      seq[seq[int]]
        ## RFC-0005 S8f. The variant's explicit tag ordinals grouped by
        ## source branch (`of kA, kC:` is one group); an ordinal in no group
        ## belongs to the `else:` branch. The walker forks `FieldDefect` when
        ## the old discriminator's branch differs from the new tag's, as Nim
        ## does at runtime, and keeps the fields otherwise.
      vrMode*:          DiscWriteMode  ## RFC-0005 S8cp (item 2)
      vrVariantTy*:     IRType    ## RFC-0016 PRC-07 slice B: the variant's
                                  ## type, for the C layout a branch-changing
                                  ## write carries the union bytes through
                                  ## (nil: none known). Identity only, as
                                  ## `vfVariantTy`.
    of isVariantReassignSymbolic:
      vrsObjName*:      string    ## the variant variable in env
      vrsDiscName*:     string    ## which axis (itMultiVariant); ""
                                    ## for single-axis itVariant
      vrsRhs*:          IRExpr    ## the symbolic RHS expression
      vrsBranches*:     seq[seq[int]]
        ## RFC-0005 S8f. As `vrBranches`, for the reassigned axis.
      vrsMode*:         DiscWriteMode  ## RFC-0005 S8cp (item 2)
      vrsVariantTy*:    IRType    ## as `vrVariantTy`
    of isVariantConstructSym:
      vcsResultVar*:    string    ## fresh temp the constructed value binds to
      vcsVariantTy*:    IRType    ## the full itVariant IRType (vArms,
                                    ## vDiscName, vPlainFieldNames, ...)
      vcsDiscExpr*:     IRExpr    ## the symbolic discriminant expression
      vcsTagSet*:       seq[int]  ## feasible tag ordinals to fork over —
                                    ## parse-time `case`-branch-narrowed, or
                                    ## every declared (non-else) arm's ordinal
                                    ## when no narrowing applied
      vcsPlainFields*:  seq[IRExpr] ## shared plain-field constructor exprs,
                                    ## in `vcsVariantTy.vPlainFieldNames` order
                                    ## (Nim itself accepts a symbolic-disc
                                    ## constructor only when no arm-specific
                                    ## field is set — see the parser's `of
                                    ## itVariant:` arm)
      vcsLoc*:          string    ## PARSE-TIME `siteMsg`-style components
                                    ## (file:line:col + `n.repr`), rendered
                                    ## VERBATIM (never reformatted) into the
                                    ## WALK-TIME budget-exceeded decline
    of isAssert, isAssume:
      acond*: IRExpr
    of isTargetLabel:
      tname*: string
    of isRaise:
      raiseTypeId*: string   ## qualified Nim type name, e.g. "ValueError"
      raiseMsg*:    IRExpr    ## nil for bare `raise` (re-raise)
      raiseIsReraise*: bool   ## true for no-argument `raise`
      raiseSlot*: string      ## RFC-0016 HRV-21b. Non-empty: `raise e` of a
                              ## handler's `as e`, the exception the arm
                              ## holding `ExceptHandler.bindSlot` caught.
      raiseCell*: IRExpr      ## RFC-0016 PRC-38h. The raised object (a ref
                              ## expression) an explicit raise carries to its
                              ## handler; nil when the raise carries none.
      raiseCrash*: bool       ## RFC-0016 HRV-07g. A native process end that
                              ## no `except` or `finally` sees (`mkCrash`):
                              ## walked as `nilDerefFork`'s nil edge is,
                              ## through `crashRaise`, never replayed.
    of isTry:
      tryBody*:     IRStmt
      tryHandlers*: seq[ExceptHandler]
      tryFinally*:  IRStmt   ## nil if no `finally`
    of isDeref:
      dRetName*:   string    ## Phase 15 R1a: fresh let-name the deref binds.
      dPtr*:       IRExpr    ## the ref/ptr expression being dereferenced.
      dElemTy*:    IRType    ## the pointee type (the deref result type). For a
                             ## FIELD deref (`dField != ""`) this is the FIELD's
                             ## type (the heap-array value sort); for a bare `p[]`
                             ## it is the whole pointee.
      dPtrFamily*: bool      ## true ⇒ a `ptr T` deref (R8); false ⇒ `ref T`.
      dField*:     string    ## Phase 15 R6: when non-empty, `p.field` field
                             ## deref — the per-(type,field) heap array is keyed
                             ## by `refPointeeTypeId(dObjTy) & "__" & dField`.
      dObjTy*:     IRType    ## Phase 15 R6: the OBJECT pointee type (the `Ref_T`
                             ## sort keys on this; nil for a bare `p[]`).
      dCell*:      bool      ## RFC-0005 S8an: the read-back of an `addr`
                             ## actual's cell after the call -- not a program
                             ## dereference, so not counted by `heapDepth`.
    of isNew:
      nRetName*:   string    ## Phase 15 R1a: fresh ref let-name the alloc binds.
      nRefTy*:     IRType    ## the allocated `itRef`/`itPtr` type.
      nAddrOf*:    string    ## RFC-0005 S8ax: non-empty for `addr x` of the
                             ## local `x`: the address cell of `x` in the
                             ## current frame, allocated on first use and
                             ## reused after (`nRetName` is its env name).
      nAddrIdx*:   IRExpr    ## RFC-0005 S8be: with `nAddrOf` a seq
                             ## variable, `addr nAddrOf[nAddrIdx]`: an element
                             ## cell (`walkElemCell`), at the index's value
                             ## when `addr` evaluates it. nil otherwise.
      nAddrField*: string    ## RFC-0005 S8bo: with `nAddrOf` a case-object
                             ## variable, `addr nAddrOf.<field>` of an arm
                             ## field: a field cell (`walkFieldCell`). ""
                             ## otherwise.
      nUninit*:    bool      ## RFC-0016 PRC-07: a ref-variant constructor
                             ## naming every field of its arm allocates
                             ## without zeroing (`nimNewObjUninit`): the
                             ## union bytes no field write reaches are
                             ## indeterminate. `new(T)` and a constructor
                             ## that omits a field zero the cell.
      nFrame*:     bool      ## RFC-0016 INT-93: with `nAddrOf` a `var` or
                             ## `let` of the routine (not a parameter, a
                             ## `result`, a global or a `{.global.}`), the
                             ## address is into that local's own frame slot,
                             ## an object no caller's pointer reaches and no
                             ## other local shares (`walkAddrCell`,
                             ## `walkFieldCell`).
      nFrameOff*:  int       ## RFC-0016 INT-93: with `nFrame`, the byte
                             ## offset of the address within the slot (0 for
                             ## the local itself, a field's C offset); -1
                             ## where the parser does not know it.
      nAddrVarTy*: IRType    ## `addr x`'s variable's own type, for the
                             ## decline text alone (`nRefTy` is the type the
                             ## expression converts to, `pointer` for a
                             ## `pointer` formal): not canonicalised, not in
                             ## the verdict. nil where the parser has not set it.
    of isDerefWrite:
      dwPtr*:      IRExpr    ## Phase 15 R3: the ref/ptr expr being written through.
      dwValue*:    IRExpr    ## the RHS value stored into `dwPtr[]`.
      dwElemTy*:   IRType    ## the pointee type (the stored value's type). For a
                             ## FIELD write (`dwField != ""`) this is the FIELD's
                             ## type (the heap-array value sort).
      dwPtrFamily*: bool     ## true ⇒ a `ptr T` write (R8); false ⇒ `ref T`.
      dwField*:    string    ## Phase 15 R6: when non-empty, `p.field = v` field
                             ## write — stores into the per-(type,field) heap
                             ## array `refPointeeTypeId(dwObjTy) & "__" & dwField`.
      dwObjTy*:    IRType    ## Phase 15 R6: the OBJECT pointee type (`Ref_T` sort).
      dwInit*:     bool      ## RFC-0005 S8l: a ref-variant CONSTRUCTOR's
                             ## initialising discriminator write -- not an
                             ## assignment, so no branch-change `FieldDefect`
                             ## check (every other disc write is checked).
      dwCell*:     bool      ## RFC-0005 S8an: the store of an `addr` actual's
                             ## value into its cell before the call -- not a
                             ## program dereference, so not counted by
                             ## `heapDepth`.
      dwInPlace*:  bool      ## RFC-0005 S8ca: the write-back of a seq one of
                             ## whose elements was just written (`p[][i] = v`,
                             ## `p.s[i] = v`): Nim writes the element in the
                             ## seq's memory, so the store is logged as an
                             ## in-place step (`Path.inPlaceSteps`), which a
                             ## by-value copy sharing that memory follows.
    of isUndefined:
      udKind*: UbKind            ## RFC-0016 PRC-07: the undefined behaviour
      udSite*: string            ## its text, `opSite` of the source position
    of isUnsupported:
      unKind*: SymexErrorKind    ## RFC-0005 S1b: the classified kind the
                                 ## walker's `isUnsupported` arm records via
                                 ## `degrade()` when a path reaches this node
                                 ## (§2.2: the node used to carry free text
                                 ## only, so the arm tainted with no error).
                                 ## A Class-A site passes the SAME kind as its
                                 ## parse-time error; a Class-B site passes
                                 ## `feUnsupportedStmtKind`.
      reason*: string            ## human-readable diagnostic
      unMarker*: int             ## RFC-0005 S8 (§2.5 point 1): the site's
                                 ## marker id, minted by the parser
                                 ## (`ParseCtx.nextMarker`, from 1) in the
                                 ## SAME act that records a Class-A site's
                                 ## `dskSiteAnchored(unMarker)` parse error.
                                 ## The walker's arm records its reach under
                                 ## the same anchor. Identity only: excluded
                                 ## from `canonicalize` (like a local's name).
      unHalt*: bool              ## RFC-0016 INT-76: the decline ends every
                                 ## path that reaches it (`walkUnsupported`
                                 ## halts) instead of tainting it through: the
                                 ## site binds no value a later read could use.
      unHidden*: seq[string]     ## RFC-0016 HRV-22: the `symexTarget` labels
                                 ## written inside the statement this marker
                                 ## stands for (the parse never entered it).
                                 ## Auto-discovery names each as a target, so
                                 ## its finding says why it is not reachable
                                 ## instead of the label vanishing.
    of isTabKeys:
      tkRetName*: string         ## RFC-0005 S8bc: the fresh let-name bound to
                                 ## the key sequence.
      tkRecv*:    IRExpr         ## the table expression.
      tkKeyTy*:   IRType         ## the table's key type (the seq's element).
      tkLoc*:     string         ## siteLoc idiom, for the walk-time decline.
    of isSetLen:
      slRetName*: string         ## RFC-0005 S8bl: the fresh let-name bound to
                                 ## the resized value.
      slBase*:    IRExpr         ## the argument's value before the call.
      slLen*:     IRExpr         ## the new length (already range-guarded).
      slTy*:      IRType         ## the argument's type (a seq or a string).
      slLoc*:     string         ## siteLoc idiom, for the walk-time decline.
      slFresh*:   bool           ## RFC-0005 S8cl: `newString`: the result is
                                 ## a new allocation, memory of its own.
      slUninit*:  bool           ## RFC-0005 S8cl (walker 605):
                                 ## `newStringUninit`: length `slLen`, bytes
                                 ## Nim leaves unspecified (a fresh string,
                                 ## the path tainted `feUnsupportedOpHavoc`).
    of isUnsafeCast:
      ucReason*: string          ## Phase 15 R11: which unsafe pointer-materialisation
                                 ## pattern was routed (`"cast[ptr T]"`, `"addr"`).
      ucMarker*: int             ## RFC-0005 S8: as `unMarker` -- the anchor of
                                 ## the paired parse-time `heUnsafeCast`.

  IRParam* = object
    name*: string
    ty*: IRType
    rangeLo*: int64
    rangeHi*: int64
    hasRange*: bool
    isVar*: bool       ## #140: var T param — callee mutations propagate
                       ## back to the caller's binding on return.
    isStringBacked*: bool
                       ## Round-6 B1 (ADR-0028 Leg 1). True for a `seq[byte]`
                       ## PARAM whose consuming loop matched the B1a
                       ## scan-shape predicate (`collectStringBackedByteSeq
                       ## Params`, `dsl_parser.nim`) with no mutation site —
                       ## `allocateSym` reads this to allocate the param via
                       ## the itString machinery (ADR-0006 byte-range +
                       ## the [0,1024] length ceiling) instead of the
                       ## ordinary array `itSeq` machinery. The DECLARED
                       ## `IRType` stays `itSeq` unchanged (this is an
                       ## allocation hint sibling to `isVar`, not a type
                       ## change).
    isIntOffset*: bool
                       ## Round-6 B4 (ADR-0028 Leg 1, ADR-0027's recorded
                       ## lift). True for an `int` PARAM whose value flows
                       ## (through at most one direct `var <i> = <param>`
                       ## local rebind) into an accumulating-scan idiom's
                       ## loop index (`collectIntOffsetParams`,
                       ## `dsl_parser.nim`). B4's closed form needs its
                       ## scan's ENTRY OFFSET as an Int-sorted
                       ## `iekStrSubstr` bound — `iekStrAt`/`iekStrFind`
                       ## tolerate a BV-allocated int via a one-way
                       ## `toZ3Int` bridge, but `iekStrSubstr` deliberately
                       ## does not (the CR-17 non-termination finding
                       ## recorded on its own runtime arm), and
                       ## `allocateSym`'s `itInt` arm otherwise always
                       ## chooses a BV representation. `runSymexImpl`'s
                       ## top-level param-allocation loop reads this
                       ## alongside the existing `isLoose`/`isOptimised`
                       ## svInt-promotion machinery to allocate an
                       ## `svInt` instead of a BV var. RFC-0005 S8t: with
                       ## its type's range and width stamp (the
                       ## sound-promotion path, as `isScanOffset`); before
                       ## S8t it was unconstrained and unstamped, so
                       ## arithmetic on it had no overflow obligation.
                       ## RFC-0005 S8w: when that promotion is turned down
                       ## (ban scan, unsigned, `isExact` with unchecked
                       ## arithmetic) it is still stamped over its type's
                       ## window, and its unchecked arithmetic wraps
                       ## (`wrapIntToWidth`); only `isLoose` leaves it
                       ## unstamped.
                       ## The DECLARED `IRType` stays `itInt` unchanged
                       ## (an allocation hint sibling to `isStringBacked`,
                       ## not a type change).
    isScanOffset*: bool
                       ## RFC-0005 S8q (as `isScanPairOffset`). True for an
                       ## entry-proc `int` PARAM that reaches a scan's loop
                       ## index (`collectScanOffsetParams`,
                       ## `dsl_parser.nim`): a B3 scan-pair (S8q), a Q1/B0
                       ## skip-while scan or a B6 pair loop (S8t).
                       ## As a bit-vector it reached the string query
                       ## through a signed `bv2int` bridge that Z3 did not
                       ## bound (`tsymex_r6_b7r_bytescan` B7R-3).
                       ## `runSymexImpl` allocates it as a Z3 Int stamped
                       ## with its width and constrained to its type's
                       ## range (the sound-promotion path, under
                       ## `isOptimised`, and since S8t under `isExact` with
                       ## checked arithmetic), so its overflow obligations
                       ## stay live. Since S8t an `isIntOffset` param is
                       ## allocated the same way.

  IRGlobal* = object
    ## RFC-0005 S8as. A module-level variable the code under test reaches
    ## (`__gl:<module>.<x>`, RFC-0005 S8an). The walk binds a global when it
    ## writes it; a read before any write takes the global's ENTRY value:
    ## the value it holds when the property runs, which other code may have
    ## set (`entryValueOf`, runtime.nim).
    name*: string      ## the IR name (`__gl:<module>.<x>`)
    ty*:   IRType
    isVar*: bool       ## a `var` (writable); false for an immutable `let`,
                       ## which no call can change
    init*: IRExpr      ## the initialiser of an immutable (`let`) global
                       ## whose initialiser is a compile-time constant:
                       ## its value whenever the property can run. nil for
                       ## a `var` (other code may have written it) and for
                       ## a `let` with any other initialiser (one value per
                       ## run, unknown): the entry value is then free.
    nonNil*: bool      ## RFC-0016 PRC-15e. A `let` `ref`/`ptr` initialised by
                       ## an allocation (`new(P)`, `P(a: 3)`, `create(P)`):
                       ## the binding is immutable and module init made it
                       ## point at one cell, so it is never nil; the cell's
                       ## fields stay free (code may have written them).
    hiddenRoute*: string
                       ## RFC-0005 S8cs. Why a store the walk does not see may
                       ## reach this global (`symexGlobalRoutes`); "" when
                       ## every store is walked, havocked or proved absent.
    routineIds*: bool
                       ## RFC-0016 HRV-07i (9). A module-level `var` seq of
                       ## routines modelled as the seq of their ids over the
                       ## set its walked writes name (`procSeqGlobalScan`).
                       ## Sound only where the global is read-closed: a read
                       ## of one that is not declines (`lower`'s `iekVar`).
    readClosed*: bool
                       ## RFC-0016 HRV-24g. The S8cs route walk lists every
                       ## code that may read this `var` (`closedReadRoutes`):
                       ## the entry routine and the routines it calls by name
                       ## through walked bodies, none foreign, and no routine
                       ## value with an unknown target. false (a hidden read:
                       ## an opaque routine, a callback, a routine value, a
                       ## hook, a thread, an `exportc` symbol) by default and
                       ## for whatever the walk could not classify.
    carried*: bool
                       ## RFC-0016 K9d-gN5a. The witness carries this global's
                       ## entry value and the replay child sets it
                       ## (`entryGlobals`, `withGlobalCarried`): a read of it
                       ## before any write is the witness's own, so its hit is
                       ## not ambient (`unwrittenAmbient`). false for every
                       ## other global, whose entry value the replay takes
                       ## from the host's process.

  ProcSig* = object
    name*:    string
    params*:  seq[IRParam]
    body*:    IRStmt
    retTy*:   IRType   ## tBool() sentinel for void; the runtime keys
                       ## off `isVoid` rather than the type itself
    isVoid*:  bool
    conceptConstraints*: seq[string]
                       ## Phase 15 G6. Per-generic-param type-class constraint
                       ## names captured from `nnkGenericParams` (`T: SomeNumber`
                       ## → "SomeNumber"). Metadata only: the parse-time
                       ## conformance check (stdlib concepts) runs in
                       ## `parseCalleeImpl` against the resolved concrete type;
                       ## user-defined concepts are trusted to the semchecker.
                       ## Empty for non-generic / unconstrained procs.
    captures*: seq[string]
                       ## RFC-0005 S8an. A routine declared inside another
                       ## routine: the IR names of the enclosing routines'
                       ## variables and parameters its body reaches (directly,
                       ## or through a nested routine it calls). Nim captures
                       ## them by reference; a walked call copies each one in
                       ## from the caller's env and its value back out on
                       ## every exit, so the callee's writes reach the
                       ## enclosing variable (`isCall`). Empty for a
                       ## module-level routine.

# ---- Public symex-level types -----------------------------------------------
# N47-followup (walker v110): kept in the SAME `type` section as the IR types
# above (no `type` keyword here) -- `IRType`'s new `seqUnsupportedFieldKind`
# field (itSeq case, above) references `SymexErrorKind` (below), and Nim only
# allows forward references among types declared within one shared section.

  SymexTargetKind* = enum
    stkLabel               ## reach a `symexTarget("name")`
    stkAssertionViolation  ## falsify any `symexAssert(cond)` on any path
    stkIndexError          ## find an array OOB index reachable on any
                           ## `arr[i]` access (Phase 4 cycle 8)
    stkFieldDefect         ## Phase 11 cycle 5: find a variant
                           ## arm-field access whose discriminator is
                           ## not in the field's arm set — the SUT
                           ## would raise FieldDefect at runtime.
    stkRaisedExn           ## Phase 15 E2a: find an input on which the SUT
                           ## raises an exception. `typeFilter` (empty = any)
                           ## restricts the search to a specific raised type.
    stkNilAccess           ## Phase 15 R5 (Cluster R): find an input on which the
                           ## SUT dereferences a nil ref/ptr — the `p[]`-of-nil
                           ## NilAccessDefect. The nil-fork's defect path is gated
                           ## on this target; under any other target only the
                           ## non-nil deref continuation surfaces.
    stkUndefined           ## RFC-0016 K10a-target (section 9.1 item 5): find an
                           ## input on which the SUT reaches undefined behaviour
                           ## of one of the listed `UbKind`s. A target, not a
                           ## status: `sxSat` comes with a witness, `sxUnsat`
                           ## means none of the LISTED kinds is reachable.

  SymexTarget* = object
    case kind*: SymexTargetKind
    of stkLabel:
      label*: string
    of stkAssertionViolation:
      discard
    of stkIndexError:
      discard
    of stkFieldDefect:
      discard
    of stkRaisedExn:
      typeFilter*: string  ## Phase 15 E2a. Empty = any raised exception.
    of stkNilAccess:
      discard              # Phase 15 R5. No payload — the witness carries `p == nil`.
    of stkUndefined:
      ubKinds*: set[UbKind]  ## RFC-0016 K10a-target. The kinds that count as a hit.

  SymexStatusKind* = enum
    sxSat       ## witness found
    sxUnsat     ## target proved unreachable / no violation possible
    sxUnknown   ## solver gave up, or every path hit an `isUnsupported` node
    sxRaised    ## Phase 15 E2a. A `raise` is reachable on a feasible path.
                ## STRUCTURAL in E2a (the walker emits this per raise-path with
                ## no handler matching / propagation / witness — those land E2b+).

  Interval* = object
    ## Closed integer interval `[lo, hi]`. Used by the abstraction
    ## layer (ADR-0001) for range tracking and BV-window containment.
    lo*, hi*: int64

  AbstractionEvidence* = enum
    aeTypeRange    ## "from typedesc range[lo..hi] (or Natural/Positive)"
    aeNumericFold  ## "from interval-composing arithmetic"
    aeVariantDisc  ## Phase 14 A6: variant discriminator promoted to
                   ## Z3Int under `isOptimised` (ADR-0003 D6 mandatory).

  AbstractionEntry* = object
    name*:        string
    interval*:    Interval
    evidence*:    AbstractionEvidence
    derivation*:  string

  AbstractionLog* = seq[AbstractionEntry]

  ObligationDisposition* = enum
    ## Issue #161 slice 2. What became of one signed-overflow proof
    ## obligation. Per the ADR-0001 amendment, a promoted (Int-sorted)
    ## value may only be used in arithmetic if the obligation is either
    ## DISCHARGED statically or KEPT LIVE for the solver; these are the
    ## two legal outcomes, and every site records which one it took.
    odDischargedStatic  ## interval arithmetic proved the result stays
                        ## inside `[low(T), high(T)]` — no fork emitted,
                        ## the solver never sees this site
    odLive              ## not proven; `overflowCondInt` was pushed and
                        ## the raise fork is the solver's to resolve

  ObligationEntry* = object
    ## One arithmetic site on a width-typed Int-sorted value.
    op*:          IRBinop
    width*:       int                ## static Nim width of the operands
    signed*:      bool
    disposition*: ObligationDisposition
    bound*:       Option[Interval]   ## the proven result interval when
                                     ## discharged; `none` when live

  ObligationLog* = seq[ObligationEntry]


func ubOrdinals*(ks: set[UbKind]): set[UbOrdinal] =
  ## RFC-0016 W1-d3. The kinds as `Soundness.witnessUndefined` stores them.
  for k in ks: result.incl UbOrdinal(ord(k) - ord(low(UbKind)))

func undefinedKinds*(s: Soundness): set[UbKind] =
  ## RFC-0016 W1-d3. `s.witnessUndefined` as kinds.
  for o in s.witnessUndefined: result.incl UbKind(ord(low(UbKind)) + int(o))

type
  DefectKind* = enum
    ## Phase 15 Z3. Nim defect families the walker may model as raise-paths.
    dkAssertionDefect    ## assert / doAssert / raiseAssert
    dkIndexDefect        ## array/seq out-of-bounds
    dkFieldDefect        ## object field access on wrong variant
    dkRangeDefect        ## range constraint violation
    dkOutOfMemoryDefect  ## allocation failure
    dkStackOverflowDefect
    dkOther              ## user-defined defect types
                         ## Phase 15 E6: `dkOther` covers ALL user-defined
                         ## `Defect` subtypes, so they cannot be excluded
                         ## individually — either all user defects are
                         ## excluded (by including `dkOther` in
                         ## `defectExclusions`) or none are.
    ## ⚠ CR-16 ORDINAL-STABILITY RULE: ALWAYS APPEND new members at the END
    ## of this enum. `defectExclusions` is a `set[DefectKind]` rendered into
    ## the cache key; inserting or reordering shifts existing ordinals and
    ## silently changes every cached `;de=` digest. Never reorder — only append.
    dkOverflowDefect     ## R16-1 (Phase 16 ADR-0011 F3): integer +/-/* overflow
    dkDivByZeroDefect    ## R16-1 (Phase 16 ADR-0011 F3): div/mod by zero

  InlinePolicy* = enum
    ## Phase 15 Z3 (def moved here from Cluster C so SymexSettings.inlinePolicy
    ## resolves before Cluster C opens). `seqInlineThreshold` is only
    ## meaningful under `ipHybrid`.
    ipAlwaysInline      ## walk body for every call site (no axiom)
    ipAlwaysAxiomatize  ## emit summary axiom; never walk body
    ipHybrid            ## walk up to seqInlineThreshold times, then axiomatize

  DeclineScopeKind* = enum
    ## RFC-0005 S8 (§2.5 "Where the scope lives"). WHERE a decline is
    ## anchored, so the verdict can ask the one question the blanket vetoes
    ## (`capForcedUnknown`/`closureForcedUnknown`) insured against instead of
    ## answering: was this decline reached? (RFC-0005 S9 deleted them and
    ## asks it: `reachJoinParseErrors`, `runtime.nim`.) The CHANNEL stays derived from
    ## `kind` (`classOf`); the scope is different data -- no existing field
    ## carries it.
    dskUnplaced     ## §2.5 point 4 ("bucket 4") -- the engine cannot say where this
                    ## decline sits, so it cannot say whether it was reached:
                    ## a walker-completeness DEFECT, not a property of the
                    ## SUT. The DEFAULT (ordinal 0) on purpose: a record built
                    ## without a scope lands here, where the S8 totality pin
                    ## (`tests/tsymex_rfc0005_s8_scope.nim`) counts it.
    dskSiteAnchored ## §2.5 point 1: a parse-time decline at a program site.
                    ## `markerId` names the `isUnsupported`/`isUnsafeCast` node
                    ## the parser minted in the same act (`declineAtSite`,
                    ## `dsl_parser.nim`); the walker records the SAME anchor
                    ## when a path reaches that node, so reach is a join on
                    ## `markerId`.
    dskSignature    ## §2.5 point 2: the unmodellable thing IS the SUT's
                    ## signature (a parameter type allocation declines before
                    ## any walk state exists). Run-wide by construction.
    dskCalleeKey    ## §2.5 point 3 (added in round 2): an unregistered-
                    ## callee decline (`geInstantiationCapped`,
                    ## `geDistinctBarrier`, `geConceptViolation`, unresolvable-
                    ## `getImpl` `feUnsupportedOp`). `calleeKey` is the
                    ## never-registered `mkCall` key (`unregisteredCalleeKey`);
                    ## the walker's missing-callee arm records the SAME key
                    ## when a path reaches the call.
    dskWalkSite     ## RFC-0005 S8, not in the RFC's §2.5 sketch (which scoped
                    ## only the PARSE-time records the veto read): a record
                    ## the WALKER made at the site it was walking -- a
                    ## `degrade`/`queueDegrade`/`closureDegrade`/`allocDegrade`
                    ## funnel, the extraction sink, or a `runSymex` boundary
                    ## abort raised mid-walk. Such a record exists only
                    ## because a path reached its site, so its reach is the
                    ## record itself; it needs no join.

  DeclineScope* = object
    ## RFC-0005 S8 (§2.5). The anchor of one `SymexErrorInfo`. Build with
    ## `siteAnchored`/`calleeKeyed`/`signatureScope`/`walkSite`; the default
    ## value is `dskUnplaced` (bucket 4).
    case kind*: DeclineScopeKind
    of dskSiteAnchored:
      markerId*: int
    of dskCalleeKey:
      calleeKey*: string
    of dskUnplaced, dskSignature, dskWalkSite:
      discard

  SymexErrorInfo* = object
    ## Phase 14 cycle C4 / Phase 15 Z3. Structured symex-error record.
    ## `kind` is a closed `SymexErrorKind` (was a free-form string);
    ## `severity` carries the invariant-7 contract.
    kind*:     SymexErrorKind
    severity*: SymexErrorSeverity
    msg*:      string
    scope*:    DeclineScope
      ## RFC-0005 S8 (§2.5). Where this decline is anchored. Meaningful on
      ## every entry `taintsRun` admits (the declines); a `sevHint`/plain
      ## `sevWarning` diagnostic is not a decline and keeps the default. The
      ## structural invariant, pinned by `tests/tsymex_rfc0005_s8_scope.nim`:
      ## no admitted entry is `dskUnplaced` except a named, enumerated one.

  # RFC-0005 S11: `SymexAnnotation`, `AnnotationViolationKind`,
  # `AnnotationViolation`, `SoundnessChannel`, `Taint` and `DegradeClass`
  # moved to the leaf module `smt/soundness.nim` (imported and re-exported
  # at the top of this file) so the Z3-free `engine/types.nim` can carry
  # them on `SymexFinding` without importing this module. Still Z3-free,
  # still reachable from here: RFC-0005 §8.2's placement constraint holds.

  SymexProgram* = object
    ## Defined here (after `SymexErrorInfo`) so `parseErrors` can name it;
    ## the other fields' types (`IRParam`/`IRStmt`/`ProcSig`) are declared in
    ## the IR `type` section above.
    params*: seq[IRParam]
    body*: IRStmt
    procs*: Table[string, ProcSig]   ## transitively reachable callees
    globals*: seq[IRGlobal]          ## RFC-0005 S8as. The module-level
                                     ## variables the walked code names, with
                                     ## their entry-value model.
    retTy*: IRType                   ## RFC-0005 S8p. The SUT's own return
                                     ## type; nil for a void SUT. The zero
                                     ## value `result` holds before the body
                                     ## writes it (`unwrittenResultZero`).
    userExnHierarchy*: Table[string, string]
                                     ## Phase 15 E4a: child -> direct-parent
                                     ## links for USER-defined exception types
                                     ## the SUT raises/catches, captured at
                                     ## parse time via `getImpl` ancestor walks
                                     ## up to a known stdlib base. Empty when
                                     ## the SUT uses only stdlib exn types.
    inFlightOfTargets*: seq[string]
                                     ## RFC-0016 PRC-38b: the exception type
                                     ## ids the program tests the in-flight
                                     ## exception against (`getCurrentException()
                                     ## of T`), in parse order. `raiseSplit`
                                     ## splits an abstract raise on each, as it
                                     ## does on each `try` arm's type.
    parseErrors*: seq[SymexErrorInfo]
                                     ## Phase 15 G1c. Errors discovered during
                                     ## parse-time monomorphization (currently
                                     ## `geInstantiationCapped` when a generic
                                     ## proc exceeds `maxInstantiationsPerProc`).
                                     ## `runSymex` drains these into the
                                     ## `RawResult.errors` so a `sevError` here
                                     ## forces `sxUnknown` (Invariant 3).
    annotationViolations*: seq[AnnotationViolation]
                                     ## RFC-0005 S8 (§13.3, i3). Parse-time
                                     ## findings that a user annotation's
                                     ## promise is false at a call site.
                                     ## Verdict-neutral: `runSymex` copies
                                     ## them onto every `RawResult` and reads
                                     ## them for nothing else.
    implDigest*: string
                                     ## RFC-0005 review R1-09. A digest of
                                     ## the source of the user routines the
                                     ## SUT calls (`impl_digest.nim`), which
                                     ## a replay runs and the IR may hold
                                     ## only as a name. Keys the program;
                                     ## the walker never reads it. Empty
                                     ## where the SUT calls none.
    implOpen*: string
                                     ## RFC-0016 INT-31. Why some body the
                                     ## SUT reaches natively is not in
                                     ## `implDigest` (a foreign body, a proc
                                     ## variable's target); "" when every
                                     ## one is. A claim a replay settled is
                                     ## then not cached.
    fieldImage*: bool
                                     ## RFC-0016 int6-f. Some region of the
                                     ## program accesses a variant field
                                     ## with `fieldChecks` off (the build's,
                                     ## or a routine's pushed-off scope).
                                     ## The C struct is one in every region,
                                     ## so the walk carries the off build's
                                     ## representation of a variant (the
                                     ## union image on c, the active member
                                     ## on cpp) everywhere
                                     ## (`heap_model.unionImageProgram`).
                                     ## Derived from the bodies' `@on{...}`
                                     ## scopes, so the key holds it already.
    pointeeShapes*: Table[string, IRType]
                                     ## RFC-0016 HRV-114ab9a. The full shape
                                     ## of each named object a ref-typed
                                     ## field of a parameter points to, by
                                     ## `nominalId`: such a field's IR
                                     ## pointee is a fieldless placeholder
                                     ## (`namedRefPlaceholder`), and the
                                     ## concolic layout binder and the
                                     ## mapped-output prediction read the
                                     ## cell by this shape
                                     ## (`runtime.resolvePointee`).

  CallStat* = object
    name*:      string
    walked*:    int   ## times this callee's body was actually walked
    cacheHits*: int   ## times the call was served from the summary cache

  CallStats* = seq[CallStat]

  HeapSnapshotEntry* = object
    ## Phase 15 R12 (ADR-0010, docs/symex/witness-format-v3.md); Cluster H
    ## H_witness (ADR-0022) extends this to the FULL reachable heap graph
    ## (ADR-0010 invariant #4). One entry per ref/ptr-typed SUT PARAM, PLUS one
    ## per REACHABLE non-param cell the model pins (an object field, or a
    ## container element) — in a SAT/raised witness. Rendered under
    ## `renderAsChoicesVersion` `"7"`. The struct SHAPE is unchanged from R12;
    ## H_witness only widens which cells get an entry and what `pointsTo` can
    ## contain for a composite (object) cell.
    ##
    ## The snapshot records, for each cell, what the LOGICAL HEAP committed to
    ## in the SAT model: the abstract address it bound to (`value`), the
    ## modelled pointee rendering (`pointsTo`), and the alias group it belongs
    ## to. Refs that share a `Ref_T` address render as the SAME cell: the
    ## FIRST-DISCOVERED name for an address is the PRIMARY and carries
    ## `pointsTo`; every other cell aliasing the same address carries
    ## `aliasRef = <primary>` (and no `pointsTo`). For param-vs-param aliasing
    ## "first-discovered" is the lexicographically-first PARAM NAME (R12,
    ## unchanged); a reachable (non-param) cell that turns out to alias an
    ## earlier param OR an earlier reachable cell (including a CYCLE back to
    ## an ancestor) is discovered in depth-first traversal order. A nil ref has
    ## `value == "nil"` and `pointsTo == none`.
    ##
    ## Cell naming: a param keeps its bare name (unchanged). A reachable cell
    ## is named by its ACCESS PATH from the param that reached it first: a
    ## field hop appends `.<field>` (`p.next`, `p.next.next`); a container
    ## index appends `[<i>]` (`s[0]`, `arr[1]`).
    ##
    ## `pointsTo` for a COMPOSITE (object) cell is a structural rendering
    ## `"{f1=v1, f2=v2}"`: a primitive field renders its stringified value; a
    ## nil ref/ptr field renders inline as `"nil"`; a non-nil ref/ptr field
    ## renders `"@<cellName>"` — look up that name in this same `seq` (it may
    ## itself be a param, a fresh cell, or an alias entry); a field whose
    ## heap array was never materialised on the winning path (never touched by
    ## the SUT) renders `"<unobserved>"` (Invariant 3 — never fabricate); a
    ## field one hop beyond the effective heap-depth budget renders
    ## `"<max-heap-depth>"` (the hop is never taken); a field of a
    ## container/variant/nested-by-value-object type (not yet witness-
    ## renderable through the field-split heap) renders `"<unsupported>"` — a
    ## documented ceiling, not a crash or a guess. A non-object (primitive)
    ## pointee's `pointsTo` is just the stringified value, as in R12.
    ##
    ## RFC-0005 S8h changes three things, and the typed witness is now built
    ## FROM this snapshot (so it holds nil, aliasing and cycles too):
    ##   * `pointsTo` is the heap the SUT is CALLED with (the model's input
    ##     heap), not the heap at the end of the path -- a value the SUT
    ##     writes before reading it is not an input and no longer shows.
    ##   * Every `ref`/`ptr` position of a param gets an entry, including one
    ##     inside a by-value param (`h.n`, `t.1`, `v.@<ord>.f`, `arr[0]`); a
    ##     cell's non-param fields are still inline `"nil"` when nil. Cells
    ##     are discovered breadth-first (params and their by-value positions
    ##     first, in declaration order), so a cell reachable along two paths
    ##     is named by the shorter.
    ##   * There is no `"<max-heap-depth>"` cut: the walk follows the model's
    ##     addresses to nil or back to a named cell. A variant cell renders
    ##     its discriminator and ACTIVE branch; a scalar pointee whose heap
    ##     the path never materialised has `pointsTo == none`.
    name*:     string          ## the param name, or a reachable cell's access
                               ## path (declaration/discovery order preserved
                               ## by the surrounding `seq`)
    sort*:     string          ## the `Ref_<typeId>` / `ptr`-family sort name
    value*:    string          ## "nil", or the model rendering of the address
    pointsTo*: Option[string]  ## the modelled pointee value rendering; `none`
                               ## for a nil ref or a non-primary alias member
    aliasRef*: Option[string]  ## `some(primary)` when this cell aliases an
                               ## earlier cell's address; `none` otherwise

  DefectFinding*[T] = object
    ## ADR-0012 D2. One non-winning sxRaised path discovered during a
    ## symexFind run — an incidentally found defect or exception raise.
    ## Also the element type of `allRaiseFindings` (which unions the winning
    ## raise with the diagnostics channel). `isDefect` distinguishes stdlib
    ## Defect subtypes from ordinary Exception subtypes.
    raisedTypeId*: string
    defectKind*:   DefectKind
    isDefect*:     bool
    raisedMsg*:    Option[string]
    witness*:      T
    heapSnapshot*: seq[HeapSnapshotEntry]
    witnessUndefined*: set[UbOrdinal]
      ## RFC-0016 W3-z R5 (U7). The undefined behaviours this raise's path
      ## read through (`Soundness.witnessUndefined`); read with `hostRunnable`.
    witnessUnsafe*: bool
      ## This raise's own `Soundness.witnessUnsafe`.

func hostRunnable*[T](d: DefectFinding[T]): bool =
  ## RFC-0016 W3-z R5 (U7). Whether this raise's witness may be run in the
  ## caller's process.
  hostRunnable(d.witnessUndefined, d.witnessUnsafe)

type
  UndefinedFinding*[T] = object
    ## RFC-0016 K10a-target (section 9.1 item 5). One undefined behaviour the
    ## run reached: its kind, the source anchor of the op, and the input that
    ## reaches it. Listed on `SymexResult.undefined` whatever the target; under
    ## `tUndefined` the winning one is also the verdict's witness. Not a
    ## `DefectFinding`: `diagnostics` is typed for raised Defects.
    kind*:    UbKind = ubUnsignedDivZero   ## a default: the range omits 0
    site*:    string   ## the op's anchor, as the halt names it
    witness*: T

  EntryApply* = tuple[apply, restore: proc () {.closure.},
                      alias: proc (p: pointer): pointer {.closure.}]
    ## RFC-0016 PRC-15c. See `SymexResult.entryApply`: `apply` sets the
    ## globals (remembering what they held), `restore` puts them back.

  SymexResult*[T] = object
    abstractions*: AbstractionLog
    obligations*:  ObligationLog
      ## Issue #161 slice 2. Every signed-overflow proof obligation raised
      ## during THIS run, and whether it was discharged by the static
      ## interval analysis or handed to the solver. The audit trail for
      ## the ADR-0001 amendment: a verifier that silently chooses which
      ## obligations to prove itself is not one you can check. Like
      ## `abstractions`, it records this run's exploration (`symexFind`
      ## has no cache, so every result is a fresh walk).
    callStats*:    CallStats   ## per-callee walk + cache-hit counts
    heapSnapshot*: seq[HeapSnapshotEntry]
      ## Phase 15 R12. The heap-snapshot witness (one entry per ref/ptr param)
      ## on a SAT/raised result. EMPTY (the `heapSnapshot` key ABSENT, not null)
      ## for a SUT with no ref/ptr params — every prior cluster's witness is
      ## unchanged (backward compat). See `HeapSnapshotEntry` and
      ## docs/symex/witness-format-v3.md.
    errors*:       seq[SymexErrorInfo]
      ## Phase 15 F6. Classified errors surfaced during the run. On an
      ## `sxUnknown` verdict caused by an unsupported op, `errors[0].kind`
      ## is `feUnsupportedOp` (Invariant 3 — never a silent UNSAT).
    annotationViolations*: seq[AnnotationViolation]
      ## RFC-0005 S8 (§13.3, i3). Every call site where a user annotation's
      ## promise (today: `{.symexTransparent.}`) was found false. Loud and
      ## verdict-NEUTRAL: it never changes `status`, and a call it names is
      ## still tainted through its own `feOpaqueCallUnmodelled` entry in
      ## `errors`.
    soundness*:    Soundness
      ## RFC-0005 S11 (§8.1). The winning path's taint, the run coordinate
      ## and how a SAT claim was settled -- one common field, so every status
      ## (including `sxRaised`) is auditable without a `case`. Read it
      ## through `trusted()`; the per-cause view is `gaps()`.
    bounds*:       ResourceBudget
      ## RFC-0005 S11 (§8.2). The bound echo: the `ResourceBudget` this run
      ## used, on every status. An `sxUnsat` is a proof only under these
      ## bounds -- and by §2.3 it has no under-approximating error to say
      ## so, so the settings are the one carrier (RFC-0011 / RFC-0008).
    diagnostics*:  seq[DefectFinding[T]]
      ## ADR-0012 D2. Incidentally-discovered defect/exception raises found
      ## while searching for the primary target. Populated by the reduction
      ## in `runSymex`: every non-winning `sxRaised` in `w.found` becomes a
      ## `DefectFinding[T]` here. Best-effort, not exhaustive (the walk may
      ## stop on the first `sxSat` before all paths are explored). Always
      ## empty for `sxUnsat`/`sxUnknown` results.
    undefined*:    seq[UndefinedFinding[T]]
      ## RFC-0016 K10a-target. Every undefined behaviour the run reached and
      ## solved, under any target (best-effort, bounded by
      ## `maxUndefinedFindings`, like `diagnostics`). Each rhymes with
      ## `FindingUndefined` on `SymexFinding`. A halt under another target
      ## names `tUndefined` as the next query.
    entryApply*: EntryApply
      ## RFC-0016 PRC-15c. Sets each `ref`/`ptr` global the witness chose an
      ## entry value for (nil, or a cell with the witnessed fields) and returns
      ## the closure that puts them back; nil when the run read no such global.
      ## The native judge (`pinFind`) runs the witness under it, as the replay
      ## child does.
    case status*: SymexStatusKind
    of sxSat:
      witness*: T
    of sxUnsat, sxUnknown:
      discard
    of sxRaised:
      raisedTypeId*: string   ## Phase 15 E2a. Qualified raised exception type.
      raisedWitness*: T        ## Phase 15 E2b. The reconstructed SUT input that
                               ## reaches the raise (satisfies the raise-path
                               ## condition). Distinct name from the `sxSat`
                               ## `witness` field (Nim forbids a repeated field
                               ## name across variant branches).
      raisedMsg*: Option[string]
                               ## RFC-0016 HRV-12. The message the raise carries
                               ## when the walk holds it exactly (a literal, or a
                               ## local it folded to one, or a `&` of those);
                               ## `none` for a symbolic or otherwise unevaluated
                               ## message, never a guess. Before HRV-12 the
                               ## winning raise dropped it at this boundary.

  IntegerSemantics* = enum
    isExact      ## BV[W] always. Phase 1 default.
    isOptimised  ## BV[W] + selective Z3Int abstraction (Phase 2 lands this).
    isLoose      ## Z3Int everywhere, unsound. Research-only.

  # `ResourceBudget` moved to the leaf `smt/budget.nim` (review R1-17) so
  # `SymexFinding` can carry it; imported and re-exported above.

  SymexSettings* = object
    integerSemantics*: IntegerSemantics = isOptimised
    budget*: ResourceBudget
      ## CR-9(b): all resource caps consolidated into one sub-object.
      ## No initializer on purpose (RFC-0010): a nested object field picks up
      ## its own type's declared field defaults recursively, so
      ## `SymexSettings().budget == ResourceBudget()` without restating them.
    acceptUnknownAsCovered*: bool
      ## Phase 7. When `assertCoveredBy` receives `sxUnknown` from the
      ## solver (timeout, unwind exhaustion, opaque-call uncertainty),
      ## the default is to raise — we cannot *prove* coverage. Setting
      ## this to `true` downgrades UNKNOWN to a soft pass for
      ## environments that treat UNKNOWN as "best-effort attempted".
    defectExclusions*: set[DefectKind] =
        {dkOutOfMemoryDefect, dkStackOverflowDefect}
      ## Phase 15 Z3. Defect families the walker must NOT model as
      ## raise-paths. Default excludes OOM + stack-overflow (modelling
      ## those yields spurious sxRaised for virtually all real SUTs).
    inlinePolicy*: InlinePolicy = ipHybrid
      ## Phase 15 Z3. Call-summary strategy (Cluster C owns the axiom
      ## construction; the type/field live here). Default `ipHybrid`.
    wholeRunDefinedness*: bool = not defined(nelliGateOff)
      ## RFC-0016 K10b (section 9.1 item 3). A trusted `sxSat` needs the whole
      ## run defined, not only the prefix up to the label: the explore walk
      ## stops at the first hit, so with this on the winner is checked by a
      ## second walk from the entry in concrete-follow mode under the
      ## witness's model pins, past the label to a routine exit. An undefined
      ## side the pins do not rule out, an opaque call whose body may be
      ## undefined, a decline, an exhausted budget or a lossy witness adds its
      ## `UbKind` to `Soundness.witnessUndefined` (`ubTailUnverified` for the
      ## unanswerable ones), so the verdict is not `trusted()` and replay
      ## cannot lift it. Off: 0.9.2's behaviour, the `sxSat` trusted on its
      ## prefix. In the cache key. The default is `false` only under
      ## `-d:nelliGateOff`, the perf reading's build (the K10 SUT set with the
      ## gate off against the default); it is not a supported configuration.
    replay*: bool = true
      ## RFC-0005 S10 (§2.3 rule 3). When a run's only SAT lies on a
      ## replay-eligible `scSpurious` path, the entry macro EXECUTES `fn` on
      ## the solver's witness and reports `sxSat`/`sxRaised` only if the real
      ## run reaches the target. On by default, which is a contract change:
      ## `fn` and everything it calls must LINK and LOAD in the calling
      ## binary (an `importc` with no definition, or a `dynlib` the host
      ## lacks, now fails the build or the start-up), and its side effects
      ## happen for real at verdict time. `replay = false` opts out: the
      ## macro emits no reference to `fn`, and a candidate stays `sxUnknown`
      ## as before S10. Static at every entry macro. In the cache key.
    replayTimeoutMs*: int = 10_000
      ## RFC-0005 S8be. The wall time one replay of a candidate's witness may
      ## take. A witness can drive the real `fn` into a loop the model never
      ## saw (a foreign or opaque routine's own), and a replay that does not
      ## end hung the entry macro with it. RFC-0005 S8ct: the replay runs in a
      ## child process, killed past this bound (`roTimedOut`: the candidate
      ## stays `sxUnknown`, with a `feReplayTimedOut` hint). `<= 0` leaves the
      ## child unbounded. In the cache key when not the default.
    replayConcurrency*: int = 4
      ## RFC-0016 INT-32 (item 8). How many candidates' replay children run at
      ## once (`replayInOrder`), so a candidate whose replay hangs until
      ## `replayTimeoutMs` does not hold back the ones after it. The verdict
      ## is the same at any value: the winner is the first candidate in order
      ## that confirms, and no earlier one still running is given up on.
      ## `<= 1` runs them one after another. Not in the cache key
      ## (`symexSettingsNeutral`).

# ---- RFC-0005 S1: the channel algebra (§2.2) -------------------------------

func pathTaint*(c: DegradeClass): Taint =
  ## RFC-0005 §2.2. The PATH coordinate a degrade of class `c` joins into the
  ## surviving path's `taint`. Consumed by the SAT rule (`scSpurious`); the
  ## path's `scIncomplete` bit is inert by design (§2.1: uniformity is worth
  ## two idle bits). Its codomain is `{}`, `{scSpurious}` or ⊤ -- closed under
  ## union, so no path ever carries `{scIncomplete}` alone (§2.6).
  case c
  of dcFreshSymbol:                            {scSpurious}
  of dcSubstituted, dcFabricated, dcNoAnswer:  {scSpurious, scIncomplete}
  of dcOmitted:                                {}

func runTaint*(c: DegradeClass): Taint =
  ## RFC-0005 §2.2. The RUN coordinate a drained `sevError` of class `c`
  ## contributes to `runTaint` at drain time. Consumed by the UNSAT rule
  ## (`scIncomplete`); the run's `scSpurious` bit is diagnostics-only (§8.1).
  case c
  of dcFreshSymbol:                            {scSpurious}
  of dcSubstituted, dcNoAnswer:                {scSpurious, scIncomplete}
  of dcFabricated, dcOmitted:                  {scIncomplete}

func channels*(k: SymexErrorKind): tuple[path, run: Taint] =
  ## RFC-0005 §2.2 convenience: both coordinates of kind `k`'s class.
  (pathTaint(classOf(k)), runTaint(classOf(k)))

func taintsRun*(e: SymexErrorInfo): bool =
  ## RFC-0005 §2.2's SEVERITY RULE, as one predicate: does drained entry `e`
  ## contribute to the run coordinate? Every `sevError` does; `sevWarning` /
  ## `sevHint` entries do not (Invariant 7: they never forced sxUnknown) --
  ## with ONE carve-out, landed by S6b per RFC §3.1: `eeUnknownExnType` is a
  ## behaviour substitution (a named handler skipped, a boundary defect-ness
  ## guessed) recorded at `sevWarning` for its consumers, so it taints at
  ## its class's coordinate anyway. `runTaintOf` and `checkUnsatOverTaintOnly`
  ## both read this, so the two can never disagree about which entries count.
  e.severity == sevError or e.kind == eeUnknownExnType

func runTaintOf*(errors: openArray[SymexErrorInfo]): Taint =
  ## RFC-0005 §2.2 "The run coordinate is derived, not written". The union of
  ## `runTaint(classOf(e.kind))` over every entry in `errors` that
  ## `taintsRun` admits (every `sevError`, plus the `eeUnknownExnType`
  ## warning -- the severity rule and its one carve-out). `runSymexImpl`
  ## applies this to the drained sinks (`exnWarnings` ∪ `prog.parseErrors` ∪
  ## `closureErrs`) to produce `WalkCtx.runTaint`; S1b's correspondence pin
  ## and S11's `checkUnsatOverTaintOnly` read the SAME predicate, so
  ## recording and classification have one source of truth.
  for e in errors:
    if taintsRun(e):
      result = result + runTaint(classOf(e.kind))

func siteAnchored*(markerId: int): DeclineScope =
  ## RFC-0005 S8. §2.5 point 1: anchored at the parser-minted marker node
  ## `markerId` (`isUnsupported.unMarker` / `isUnsafeCast.ucMarker`).
  DeclineScope(kind: dskSiteAnchored, markerId: markerId)

func calleeKeyed*(calleeKey: string): DeclineScope =
  ## RFC-0005 S8. §2.5 point 3: anchored at a never-registered `mkCall` key.
  DeclineScope(kind: dskCalleeKey, calleeKey: calleeKey)

func signatureScope*(): DeclineScope =
  ## RFC-0005 S8. §2.5 point 2: the SUT's signature is the unmodellable thing.
  DeclineScope(kind: dskSignature)

func walkSite*(): DeclineScope =
  ## RFC-0005 S8. Recorded by the walker at the site it reached.
  DeclineScope(kind: dskWalkSite)

func `==`*(a, b: DeclineScope): bool =
  ## RFC-0005 S8. Structural equality (the system `==` does not iterate a
  ## case object's branch fields).
  if a.kind != b.kind: return false
  case a.kind
  of dskSiteAnchored: a.markerId == b.markerId
  of dskCalleeKey: a.calleeKey == b.calleeKey
  of dskUnplaced, dskSignature, dskWalkSite: true

func `$`*(s: DeclineScope): string =
  case s.kind
  of dskSiteAnchored: "siteAnchored(" & $s.markerId & ")"
  of dskCalleeKey: "calleeKey(" & s.calleeKey & ")"
  of dskUnplaced: "unplaced"
  of dskSignature: "signature"
  of dskWalkSite: "walkSite"

func `==`*(a, b: SymexErrorInfo): bool =
  ## RFC-0005 S8: spelled out because `scope` is a case object.
  a.kind == b.kind and a.severity == b.severity and a.msg == b.msg and
    a.scope == b.scope

func unplacedDeclines*(errors: openArray[SymexErrorInfo]): seq[SymexErrorInfo] =
  ## RFC-0005 S8 (§2.5 point 4, §6.6). The bucket-4 members of `errors`: every
  ## entry `taintsRun` admits (a decline) whose scope is `dskUnplaced`. The
  ## invariant S9 deleted the blanket vetoes on is that this is empty for
  ## every run; the S8 totality pin enumerates any exception by name. A
  ## non-empty result blocks both `sxSat` and `sxUnsat`
  ## (`decideVerdict`'s `reachUnknown`, RFC-0005 S9).
  for e in errors:
    if taintsRun(e) and e.scope.kind == dskUnplaced:
      result.add e

func trusted*[T](r: SymexResult[T]): bool =
  ## RFC-0005 §8.1 -- the single predicate the RFC exists to license. A
  ## `sxSat`/`sxRaised` is trusted when its winning path is clean or the real
  ## `fn` confirmed it (`trustedSat`); a `sxUnsat` when nothing in the run
  ## under-approximated (`trustedUnsat`); a `sxUnknown` never.
  case r.status
  of sxSat, sxRaised: trustedSat(r.soundness)
  of sxUnsat:         trustedUnsat(r.soundness)
  of sxUnknown:       false

func gapsOf*(errors: openArray[SymexErrorInfo]):
    seq[tuple[class: DegradeClass, e: SymexErrorInfo]] =
  ## RFC-0005 S11. The body of `gaps()`, over a bare error list (shared with
  ## `SymexFinding.gaps`, whose record holds no `SymexResult`). Every entry
  ## `taintsRun` admits -- exactly the entries `runTaintOf` builds
  ## `soundness.runTaint` from -- paired with its `classOf`, in error-list
  ## order. Hints and plain warnings decided nothing and are left out.
  for e in errors:
    if taintsRun(e):
      result.add (class: classOf(e.kind), e: e)

func gaps*[T](r: SymexResult[T]): seq[tuple[class: DegradeClass, e: SymexErrorInfo]] =
  ## RFC-0005 §8.1 -- the per-cause view. `soundness.runTaint` is the join
  ## over every decline, so on a real SUT it is often ⊤ ("model gap" and
  ## "budget problem" at once); this lists each cause with its class, and the
  ## class names the lever:
  ##   * `dcOmitted`      -- a path was dropped at a bound: raise the budget
  ##                         the message names (`maxLoopUnwind`,
  ##                         `maxCallDepth`, heap depth,
  ##                         `maxClosureInlineCount`, ...). Fixable by the
  ##                         caller.
  ##   * `dcFreshSymbol`,
  ##     `dcSubstituted`  -- a model gap: engine work, or mark the call
  ##                         `{.symexTransparent.}` if it really is inert.
  ##   * `dcFabricated`   -- the bound was hit and the continuation is
  ##                         fiction (the k-unroll survivor); raising the
  ##                         bound it names is the lever.
  ##   * `dcNoAnswer`     -- the solver ran out of resources, or a walker
  ##                         defect.
  ## Empty on a clean run and on a result served from the cache.
  gapsOf(r.errors)

proc checkUnsatOverTaintOnly*[T](r: SymexResult[T]) =
  ## RFC-0005 §4.3 (landed S4): the checked justification for a pin that
  ## flipped `sxUnknown` -> `sxUnsat`. Asserts `r.status == sxUnsat` AND that
  ## every drained entry `taintsRun` admits (each `sevError`, plus the
  ## `eeUnknownExnType` warning) maps through `classOf` to a class
  ## whose run coordinate lacks `scIncomplete` -- i.e. the run is
  ## over-approximation-only, so the UNSAT is licensed by §0.1 rather than by
  ## a classification slip. Reads `runTaintOf`, the same function the drain
  ## derives `WalkCtx.runTaint` from (one source of truth). Raises an
  ## `AssertionDefect` naming the offending kind(s) otherwise, so a test
  ## calls it as a statement.
  var offending: seq[string]
  for e in r.errors:
    if taintsRun(e) and scIncomplete in runTaint(classOf(e.kind)):
      offending.add $e.kind & " (" & $classOf(e.kind) & ")"
  if r.status != sxUnsat or offending.len > 0:
    raiseAssert "checkUnsatOverTaintOnly: status=" & $r.status &
      " (want sxUnsat); under-approximating sevError kinds: " & $offending

# ---- Constructors -----------------------------------------------------------
#
# Plain constructor procs over the variant types. The parser builds the
# IR at macro time using these (or the generated NimNode equivalent);
# the runtime consumes the IR built by the emitted code at runtime.

proc mkIntLit*(v: int64): IRExpr =
  IRExpr(kind: iekIntLit, ival: v)

proc mkFloatLit*(v: float64, width = 64): IRExpr =   ## Phase 15 F2
  IRExpr(kind: iekFloatLit, fval: v, fwidth: width)
proc mkFloat32Lit*(v: float32): IRExpr =             ## Phase 15 F2
  IRExpr(kind: iekFloatLit, fval: float64(v), fwidth: 32)

proc mkConvIntToFloat*(e: IRExpr, targetWidth = 64): IRExpr =   ## Phase 15 F5
  IRExpr(kind: iekConvIntToFloat, convOperand: e, convWidth: targetWidth,
         convSigned: true)
proc mkConvFloatToInt*(e: IRExpr, targetWidth = 64, signed = true,
                       hasRange = false, lo = 0'i64, hi = 0'i64,
                       site = ""): IRExpr =
  ## Phase 15 F5; RFC-0005 S8g added the target's signedness, the narrow
  ## widths and a `range` target's bounds.
  IRExpr(kind: iekConvFloatToInt, convOperand: e, convWidth: targetWidth,
         convSigned: signed, convHasRange: hasRange, convLo: lo, convHi: hi,
         convSite: site)

proc mkConvIntWidth*(e: IRExpr, srcWidth: int, srcSigned: bool,
                      tgtWidth: int, tgtSigned: bool,
                      hasRange = false, lo = 0'i64, hi = 0'i64,
                      holey = false): IRExpr =
  ## Round-6 B2: WIDENING-only int-family width conversion. Zero-/sign-
  ## extend is keyed on `srcSigned` (the SOURCE value's own signedness);
  ## `tgtSigned` becomes the resulting SymVal's `signed` flag.
  ## RFC-0005 S8i: a `range` target (`hasRange`, bounds `lo..hi`) is
  ## range-checked on the operand's value, so it admits any width relation.
  ## RFC-0005 S8j: an unchecked NARROWING (an unsigned target: `uint8(x)`
  ## of an `int`) keeps the low `tgtWidth` bits.
  doAssert hasRange or tgtWidth != srcWidth,
    "mkConvIntWidth: a same-width conversion is a reinterpret — src=" &
    $srcWidth & " tgt=" & $tgtWidth
  IRExpr(kind: iekConvIntWidth, ciwOperand: e, ciwSrcWidth: srcWidth,
         ciwSrcSigned: srcSigned, ciwTgtWidth: tgtWidth, ciwTgtSigned: tgtSigned,
         ciwHasRange: hasRange, ciwLo: lo, ciwHi: hi, ciwHoley: holey)

proc carriesRangeCheck*(e: IRExpr, ty: IRType): bool =
  ## RFC-0005 S8j. True iff `e` is an integer conversion that range-checks
  ## its operand (S8i's `ciwHasRange`) into bounds inside `ty`'s declared
  ## range. A store of such a value into a `ty`-typed slot needs no second
  ## check: the conversion already raised `RangeDefect` for every value
  ## outside those bounds. Nim inserts exactly this conversion on the RHS of
  ## `q = x`, `p.f = x` and `s[i] = x` into a range-typed target, and checks
  ## once (probed: `q = 11` with `q: range[0..10]` raises one `RangeDefect`).
  ## A value-field write takes it as its check (`parseAsgn`), and declines
  ## a range field's RHS without one.
  e != nil and e.kind == iekConvIntWidth and e.ciwHasRange and
    ty != nil and ty.kind == itInt and ty.hasRange and
    e.ciwLo >= ty.rangeLo and e.ciwHi <= ty.rangeHi

proc mkConvFloatRange*(e: IRExpr, width: int, lo, hi: float64): IRExpr =
  ## RFC-0016 int6. `e`, a float of `width` bits, converted into the float
  ## range `[lo..hi]` of that width: `RangeDefect` where `e < lo or e > hi`.
  doAssert width in [32, 64], "mkConvFloatRange: width " & $width
  IRExpr(kind: iekConvFloatRange, cfrOperand: e, cfrWidth: width,
         cfrLo: lo, cfrHi: hi)

proc mkConvIntReinterpret*(e: IRExpr, width: int, tgtSigned: bool): IRExpr =
  ## A1 adjudication (walker v116): SAME-WIDTH signedness reinterpret (e.g.
  ## `uint(x)` from an `int`). No widening/narrowing — the underlying Z3 BV
  ## bit pattern is unchanged; only the result SymVal's `signed` tag flips to
  ## `tgtSigned`.
  IRExpr(kind: iekConvIntReinterpret, cirOperand: e, cirWidth: width,
         cirTgtSigned: tgtSigned)

proc mkMathCall*(math: Admit[StdlibBody]; op: string;
                 args: seq[IRExpr]): IRExpr =   ## Phase 15 F6
  ## RFC-0016 ADM-IR (section 8.1). A std/math float call is lowered by name
  ## (`lowerMathCall`); `math` is the stdlib-body axis's answer for that
  ## routine at `ssFloatCall` (`admitFloatCall`), so a call whose row is
  ## declined or absent has no node: the parser declines instead.
  doAssert math.admitted, "mkMathCall: " & math.decline[1]
  doAssert math.cell.key == floatCallKey(op, args.len),
    "mkMathCall: " & render(math.cell) & " is not the row of " & op
  IRExpr(kind: iekMathCall, mathOp: op, mathArgs: args)

proc mkBoolLit*(v: bool): IRExpr =
  IRExpr(kind: iekBoolLit, bval: v)

proc discTagLit*(e: IRExpr): IRExpr =
  ## RFC-0005 batch 6. A discriminant tag or `case` label as the ordinal
  ## literal the variant machinery reads: since S8bn (item 7) a `bool`
  ## constant the typed AST folded to `0`/`1` parses to `iekBoolLit`, which
  ## the static-tag paths took for a symbolic tag (`VBox(on: true, a: 0)`
  ## declined as an A3 constructor with an arm-specific field).
  if e != nil and e.kind == iekBoolLit:
    IRExpr(kind: iekIntLit, ival: (if e.bval: 1 else: 0))
  else: e

proc mkVar*(name: string): IRExpr =
  IRExpr(kind: iekVar, vname: name)

proc mkGlobalVar*(name: string; ty: IRType; copy = false): IRExpr =
  ## RFC-0005 S8bw. A read of the module-level global `name` (`__gl:`-named)
  ## whose declared type is `ty`; `copy` when it is a rebuild's copy.
  IRExpr(kind: iekVar, vname: name, vGlobalTy: ty, vCopy: copy)

proc mkBinop*(op: IRBinop, lhs, rhs: IRExpr): IRExpr =
  IRExpr(kind: iekBinop, bop: op, lhs: lhs, rhs: rhs)

proc withSite*(e: IRExpr, site: string): IRExpr =
  ## K10a-float: stamp a binop, a negation or a borrowed operator with its
  ## source site.
  case e.kind
  of iekBinop: e.bsite = site
  of iekUnop: e.usite = site
  of iekBorrowOp: e.borrowSite = site
  else: discard
  e

proc mkUnop*(op: IRUnop, operand: IRExpr): IRExpr =
  IRExpr(kind: iekUnop, uop: op, operand: operand)

proc asSiteDispatch*(e: IRExpr): IRExpr =
  ## RFC-0016 HRV-07h: stamp a parser-written proc value `==` as a dispatch
  ## by site (`bSiteDispatch`).
  if e.kind == iekBinop: e.bSiteDispatch = true
  e

proc withFloatChecks*(e: IRExpr, on: set[CheckOption]): IRExpr =
  ## RFC-0016 PRC-07: stamp a binop with the float checks it is compiled with.
  if e.kind == iekBinop: e.bFloatChecks = on
  e

proc mkBorrowOp*(op: IRBinop, lhs, rhs: IRExpr,
                 returnsDistinct: bool, distinctTy: IRType;
                 unsignedWidth = 0): IRExpr =
  ## Phase 15 G5: a `{.borrow.}`-proc operator on a `distinct T`.
  ## RFC-0016 W-27b: `unsignedWidth` > 0 for a borrowed unsigned operator
  ## (`borrowUnsigned`).
  IRExpr(kind: iekBorrowOp, borrowOp: op, borrowLhs: lhs, borrowRhs: rhs,
         borrowReturnsDistinct: returnsDistinct,
         borrowDistinctTy: distinctTy, borrowUnsigned: unsignedWidth)

proc mkLambda*(siteHash: int64, declOrder: int, params: seq[IRParam],
               body: IRStmt, captures: seq[string], retTy: IRType,
               mutCaptures: seq[string] = @[]): IRExpr =
  ## Phase 15 Cluster C (C1, ADR-0009). A lambda expression node. `siteHash`/
  ## `declOrder` form the formatting-stable lambda-site key (D3); `params`/
  ## `retTy` are concrete post-monomorphization (D8); `captures` are the
  ## free-variable names snapshotted from the enclosing scope (D2).
  ## RFC-0005 S9: `mutCaptures` names the captures read by reference (see
  ## `lambdaMutCaptures`); empty for a lambda that captures no mutable local.
  IRExpr(kind: iekLambda, lambdaSite: (siteHash, declOrder),
         lambdaParams: params, lambdaBody: body,
         lambdaCaptures: captures, lambdaRetTy: retTy,
         lambdaMutCaptures: mutCaptures)

proc mkClosureCall*(callee: string, args: seq[IRExpr];
                    varTys: seq[IRType] = @[]; alias: seq[int] = @[];
                    addrArgs: seq[int] = @[];
                    touch: seq[string] = @[];
                    locs: seq[VarLoc] = @[];
                    varPtrSafe: seq[int] = @[];
                    retTy: IRType = nil): IRExpr =
  ## Phase 15 Cluster C (C1, ADR-0009 D6). A call through a proc-valued
  ## variable. A-normalised like `isCall`. RFC-0005 S8bh: `varTys`,
  ## `alias`, `addrArgs` and `touch` carry the call's `var`/`addr` effects
  ## (see `ccVarTys`); RFC-0005 S8bu: `locs` where its arguments came from
  ## (`ccVarLocs`); RFC-0005 S8cd: `retTy` its declared result (`ccRetTy`).
  IRExpr(kind: iekClosureCall, ccCallee: callee, ccArgs: args,
         ccVarTys: varTys, ccAlias: alias, ccAddrArgs: addrArgs,
         ccTouch: touch, ccVarLocs: locs, ccVarPtrSafe: varPtrSafe,
         ccRetTy: retTy)

proc nativeKeyAnchor() {.noinline, nimcall.} = discard
  ## RFC-0016 HRV-07i (5): a fixed routine of this binary, the origin a
  ## routine's code offset is read from.

proc nativeRoutineKey*(stackKey: string; p: pointer): string =
  ## RFC-0016 HRV-07i (5). A routine's frame key with its native part: the
  ## stack trace key `stackKey` (may be ""), `\x1f`, and `code@` the offset
  ## of the routine's code `p` from `nativeKeyAnchor` in the running binary.
  ## The program under test is linked into the binary the walk runs in, so
  ## two routines have one offset exactly where the linker gave them one
  ## address (MSVC's `/OPT:ICF`, gold's and lld's `--icf=all`), which is what
  ## `==` compares natively; the offset, unlike the address, is the same
  ## from run to run of one binary (a position-independent load moves both).
  stackKey & "\x1fcode@" &
    $(cast[int](p) -% cast[int](cast[pointer](nativeKeyAnchor)))

proc withLambdaFrameKey*(e: IRExpr; key: string): IRExpr =
  ## RFC-0016 HRV-07h. `e` (an `iekLambda`) with its frame key set.
  result = e
  result.lambdaFrameKey = key

proc withLambdaEffects*(e: IRExpr; aliasPairs: seq[tuple[keep, gone: int]];
                        aliasBodies: seq[IRStmt]; ptrLocal: seq[bool];
                        outer: seq[string]): IRExpr =
  ## RFC-0005 S8bh. `e` (an `iekLambda`) with its effect summary set.
  result = e
  result.lambdaAliasPairs = aliasPairs
  result.lambdaAliasBodies = aliasBodies
  result.lambdaPtrLocal = ptrLocal
  result.lambdaOuter = outer

proc mkSeqLit*(elems: seq[IRExpr], elemTy: IRType,
               declinedPlaceholder: bool = false): IRExpr =
  ## Phase 15 C4. A concrete seq literal `@[a, b, c]` (incl. empty `@[]`).
  ## `declinedPlaceholder` (Round-6 N15) is set true ONLY by
  ## `declineUnsupportedFieldRead`'s fake empty-seq stand-in — see
  ## `seqLitDeclinedPlaceholder`'s doc comment above.
  IRExpr(kind: iekSeqLit, seqLitElems: elems, seqLitElemTy: elemTy,
         seqLitDeclinedPlaceholder: declinedPlaceholder)

proc mkHofCall*(op: string, sq: IRExpr, closure: IRExpr,
                retElemTy: IRType, init: IRExpr = nil): IRExpr =
  ## Phase 15 C4. A std/sequtils higher-order call (`filter`/`map`/`fold`).
  IRExpr(kind: iekHofCall, hofOp: op, hofSeq: sq, hofClosure: closure,
         hofInit: init, hofRetElemTy: retElemTy)

proc mkNil*(pointee: IRType): IRExpr =
  ## Phase 15 R5 (Cluster R). The `nil` ref/ptr literal in a comparison. `pointee`
  ## is the full `itRef`/`itPtr` type of the ref/ptr `nil` is compared against
  ## (resolved at parse time from the OTHER operand) so the walker can mint the
  ## per-sort `nilConst`.
  IRExpr(kind: iekNil, nilPointee: pointee)

proc mkZeroValue*(zero: Admit[TypeOpModel]; ty: IRType): IRExpr =
  ## RFC-0005 S8u. Nim's zero value of `ty` (`default(T)`), for an
  ## uninitialised local whose type has no literal zero in the IR (a `Table`,
  ## a `HashSet`). Lowers to the walker's `defaultZero`.
  ## RFC-0016 ADM-IR: `zero` is the type x memory-op axis's proof for the
  ## `fieldDefault` operation, and its row says the kind's zero is this node
  ## (`zmZeroValue`). A declined proof, or one for another operation or
  ## model, is the parser's bug: it declines before it builds.
  doAssert zero.admitted and zero.payload.op == moFieldDefault and
           zero.payload.zero == zmZeroValue,
    "mkZeroValue: needs an admitted typeop:fieldDefault row whose zero is " &
    "a zero-value node, got " & render(zero.cell)
  IRExpr(kind: iekZeroValue, zvTy: ty)

proc withZeroCap*(e: IRExpr; cap: int64): IRExpr =
  ## RFC-0016 W-19h. `e`, an `iekZeroValue`, with the slot count `cap`
  ## (`zvCap`); any other node unchanged.
  if e != nil and e.kind == iekZeroValue and cap != 0:
    IRExpr(kind: iekZeroValue, zvTy: e.zvTy, zvCap: cap)
  else: e

proc withZeroCapVar*(e: IRExpr; name: string): IRExpr =
  ## RFC-0016 PRC-05m. `e`, an `iekZeroValue` of an unknown slot count, with
  ## the variable holding its computed size (`zvCapVar`).
  if e != nil and e.kind == iekZeroValue and name.len > 0:
    IRExpr(kind: iekZeroValue, zvTy: e.zvTy, zvCap: e.zvCap, zvCapVar: name)
  else: e

func tableSlotsFor*(count: int64): int64 =
  ## RFC-0016 W-19h. `tables.slotsNeeded(count)`: the slot count of
  ## `initTable(count)` and its kin, `nextPowerOfTwo(count div 2 + count +
  ## 4)` (`hashcommon.nim`, 2.2.10). The default (`defaultInitialSize`, 32)
  ## is 64.
  let want = count div 2 + count + 4
  result = 1
  while result < want: result = result shl 1

proc mkSeqNew*(arg: IRExpr; elemTy: IRType; zeroed, ofCap: bool): IRExpr =
  ## RFC-0005 S8bc / S8bi. A seq of length `arg` (0 for `newSeqOfCap`,
  ## `ofCap`), `arg` already guarded by the parser (`parseNewSeqLen`);
  ## elements `default(elemTy)` when `zeroed`, else a fresh value
  ## (`newSeqUninit`).
  IRExpr(kind: iekSeqNew, snArg: arg, snElemTy: elemTy, snZeroed: zeroed,
         snOfCap: ofCap)

proc mkField*(obj: IRExpr, fieldIx: int, fieldName: string = ""): IRExpr =
  IRExpr(kind: iekField, obj: obj, fieldIx: fieldIx, fieldName: fieldName)

proc mkIndex*(arr, idx: IRExpr): IRExpr =
  IRExpr(kind: iekIndex, arr: arr, idx: idx)

proc mkArrayLit*(elems: seq[IRExpr], elemTy: IRType): IRExpr =
  IRExpr(kind: iekArrayLit, lelems: elems, lelemTy: elemTy)

proc mkTupleLit*(elems: seq[IRExpr], tupleTy: IRType): IRExpr =
  ## RFC-chapulin-hardening P1. `tupleTy` must be an `itTuple` IRType (as
  ## returned by `classifyType` on the tuple-constructor expression node)
  ## whose `fields.len == elems.len`.
  doAssert tupleTy.kind == itTuple, "mkTupleLit: not an itTuple: " & $tupleTy.kind
  doAssert tupleTy.fields.len == elems.len,
    "mkTupleLit: arity mismatch — type has " & $tupleTy.fields.len &
    " fields, got " & $elems.len & " elements"
  IRExpr(kind: iekTupleLit, telems: elems, ttupleTy: tupleTy)

proc mkVariantLit*(ty: IRType, tagOrd: int, tagName: string,
                    armFields: seq[IRExpr],
                    plainFields: seq[IRExpr],
                    zeroFilled = false; discExpr: IRExpr = nil;
                    tagSet: seq[int] = @[]): IRExpr =
  ## Round-6 A1 (ADR-0029). `ty` must be the full `itVariant` IRType (as
  ## returned by `classifyType` on the object-constructor node). `tagOrd`
  ## is the literal discriminant's ordinal — the caller has already matched
  ## it against one non-else `VariantArm.tagOrdinal` in `ty.vArms`, or
  ## (RFC-0005 S8u) found none, and then the `else` arm is the active one.
  ## `armFields`/`plainFields`
  ## are the ACTIVE arm's and the shared plain fields' constructor exprs,
  ## in `VariantArm.fieldNames`/`ty.vPlainFieldNames` order respectively.
  doAssert ty.kind == itVariant,
    "mkVariantLit: not an itVariant: " & $ty.kind
  doAssert plainFields.len == ty.vPlainFieldNames.len,
    "mkVariantLit: plain-field arity mismatch — type has " &
    $ty.vPlainFieldNames.len & " plain fields, got " & $plainFields.len
  IRExpr(kind: iekVariantLit, vlVariantTy: ty, vlTagOrd: tagOrd,
         vlTagName: tagName, vlArmFields: armFields,
         vlPlainFields: plainFields, vlZeroFilled: zeroFilled,
         vlDiscExpr: discExpr, vlTagSet: tagSet)

proc mkMultiVariantLit*(ty: IRType, axisTags: seq[int],
                        axisFields: seq[seq[IRExpr]],
                        plainFields: seq[IRExpr];
                        zeroFilled = false;
                        axisDiscs: seq[IRExpr] = @[]): IRExpr =
  ## RFC-0005 S8p. `ty` is the full `itMultiVariant` IRType; `axisTags[i]`
  ## is the literal discriminator of `ty.mvAxes[i]` and `axisFields[i]` the
  ## field exprs of the arm it selects, in its `fieldNames` order. RFC-0005
  ## S8u: an ordinal no explicit arm names selects the axis's `else` arm.
  doAssert ty.kind == itMultiVariant,
    "mkMultiVariantLit: not an itMultiVariant: " & $ty.kind
  doAssert axisTags.len == ty.mvAxes.len and axisFields.len == ty.mvAxes.len,
    "mkMultiVariantLit: axis arity mismatch"
  doAssert plainFields.len == ty.mvPlainFieldNames.len,
    "mkMultiVariantLit: plain-field arity mismatch"
  IRExpr(kind: iekMultiVariantLit, mvlTy: ty, mvlAxisTags: axisTags,
         mvlAxisFields: axisFields, mvlPlainFields: plainFields,
         mvlZeroFilled: zeroFilled, mvlAxisDiscs: axisDiscs)

proc mkVariantFieldSet*(recv: IRExpr, fieldName: string, tags: seq[int],
                         val: IRExpr; variantTy: IRType = nil): IRExpr =
  ## RFC-0005 S8s. `recv` with field `fieldName` replaced by `val` (see
  ## `iekVariantFieldSet`).
  IRExpr(kind: iekVariantFieldSet, vfsRecv: recv, vfsFieldName: fieldName,
         vfsTags: tags, vfsVal: val, vfsVariantTy: variantTy)

proc mkSeqLen*(obj: IRExpr, loc: string = ""): IRExpr =
  IRExpr(kind: iekSeqLen, lenObj: obj, lenLoc: loc)

proc mkSeqSlice*(base, lo, hi: IRExpr; view = false): IRExpr =
  ## v67: seq-slice VALUE (array-lambda view — see `iekSeqSlice`). `hi` is
  ## INCLUSIVE; the parser pre-adjusts `..<` to `hi - 1`.
  ## RFC-0005 S8bu: `view`, a `toOpenArray` view (`ssView`).
  IRExpr(kind: iekSeqSlice, ssBase: base, ssLo: lo, ssHi: hi, ssView: view)

proc mkSeqSplice*(base, at, part: IRExpr): IRExpr =
  ## RFC-0005 S8bu. `base` with `part` written over it from position `at`
  ## (see `iekSeqSplice`).
  IRExpr(kind: iekSeqSplice, spBase: base, spAt: at, spPart: part)

proc mkSeqConcat*(left, right: IRExpr; append = false): IRExpr =
  ## RFC-0016 INT-80. The seq `left & right` (see `iekSeqConcat`).
  ## `append`: an add of `right` to `left`, written back to it (`scAppend`).
  IRExpr(kind: iekSeqConcat, scLeft: left, scRight: right, scAppend: append)

proc mkStrLit*(s: string): IRExpr =
  IRExpr(kind: iekStrLit, sval: s)

proc zeroIRExprForType*(ty: IRType): IRExpr =
  ## Cluster H Step C (ADR-0022). The sound ZERO-value IR for a heap pointee
  ## FIELD's type, used by the universal `isNew` zero-write
  ## (`runtime_heap.nim`'s `isNew` walker arm) so every field of a freshly
  ## allocated object reads its Nim zero rather than an unconstrained free
  ## heap cell (a fresh field-split heap array is a FREE Z3 const — an
  ## Invariant-3 false-SAT hole without this). Mirrors `zeroValueForType`
  ## (`dsl_parser.nim`, the PARSE-TIME sibling for omitted `nnkObjConstr`
  ## fields) but additionally handles the two shapes only a heap FIELD can
  ## have: a recursive REF field (`itRef`/`itPtr` → `mkNil(ty)` — sound, the
  ## nil-const self-heals via `allocRefSort`, `runtime.nim`'s `iekNil` arm)
  ## and a by-value NESTED-OBJECT field (`itTuple` → recurse field-by-field;
  ## bounded because Nim forbids cyclic VALUE nesting). Returns `nil` for a
  ## type with no clean zero encoding this cycle (`itSeq`/`itTable`/`itSet`/
  ## `itArray`/`itVariant`/`itMultiVariant`/`itDistinct`/`itUninterp`) — the
  ## CALLER degrades that one field (SND-1 taint), never guesses.
  case ty.kind
  of itInt: mkIntLit(0)
  of itBool: mkBoolLit(false)
  of itFloat32: mkFloatLit(0.0, 32)
  of itFloat64: mkFloatLit(0.0, 64)
  of itString: mkStrLit("")
  of itRef, itPtr: mkNil(ty)
  of itTuple:
    var zeros: seq[IRExpr]
    for f in ty.fields:
      let z = zeroIRExprForType(f)
      if z == nil: return nil
      zeros.add z
    mkTupleLit(zeros, ty)
  else: nil    ## seq/table/set/array/variant/distinct/uninterp — no clean
               ## zero this cycle; caller degrades (SND-1), never guesses.

const StrOpKinds* = {
  iekStrLen, iekStrAt, iekStrSubstr, iekStrFind, iekStrRfind, iekStrCount, iekStrContains,
  iekStrStartsWith, iekStrEndsWith, iekStrReplaceAll,
  iekStrSplit, iekStrJoin, iekStrMatch, iekStrFindRe, iekStrReplaceRe,
  iekStrCaptureRe,
  iekStrConcat,
  iekIntToStr, iekStrToInt, iekRadixFmt, iekStrUnsupported,
  iekStrToLower, iekStrToUpper, iekRuneToStr, iekStrStrip,
  iekStrInOptionRegion,
  iekStrSetAt, iekStrChars, iekStrFromChars,   ## RFC-0005 S8ca
  iekStrOwned}   ## RFC-0016 INT-112
  ## Phase 15 Cluster S: the uniform-payload string-op expression kinds.

proc mkStrOp*(kind: IRExprKind, op: string, args: seq[IRExpr] = @[],
              retTy: IRType = IRType(kind: itString)): IRExpr =
  ## Phase 15 Cluster S (S1). Build a string-op IR node. `kind` must be one of
  ## `StrOpKinds`; `op` is the surface op name (diagnostics); `args` the
  ## operands. `retTy` (fix-slice item 5) defaults to the `itString`
  ## sentinel — correct for every caller except `iekStrUnsupported`'s
  ## name-keyed fallback, which passes the call expression's actual
  ## classified type explicitly (see `strRetTy`'s own doc comment).
  doAssert kind in StrOpKinds, "mkStrOp: " & $kind & " is not a string-op kind"
  result = IRExpr(kind: kind)
  result.strOp = op
  result.strArgs = args
  result.strRetTy = retTy

proc mkContains*(container, key: IRExpr): IRExpr =
  IRExpr(kind: iekContains, container: container, key: key)

proc mkGetCurrentExn*(): IRExpr =
  ## Phase 15 E8: `getCurrentException()` magic intrinsic node.
  IRExpr(kind: iekGetCurrentExn)

proc mkInFlightExnOf*(typeId: string; slot = ""; exact = false): IRExpr =
  ## RFC-0016 PRC-38b: `getCurrentException() of T` (`typeId` = T's id).
  ## PRC-38c: `slot` names the handler binding `e` of `e of T`.
  IRExpr(kind: iekInFlightExnOf, exnOfTy: typeId, exnOfSlot: slot,
         exnOfExact: exact)

proc mkGetCurrentExnCell*(refTy: IRType): IRExpr =
  ## RFC-0016 PRC-38h: the raised object the in-flight raise carries (nil
  ## when it carries none). `refTy`: the full `itRef` type it is read as.
  IRExpr(kind: iekGetCurrentExnCell, exnCellTy: refTy)

proc mkGetCurrentExnMsg*(): IRExpr =
  ## Phase 15 E8: `getCurrentExceptionMsg()` magic intrinsic node.
  IRExpr(kind: iekGetCurrentExnMsg)

proc mkSeqAdd*(recv, val: IRExpr): IRExpr =
  IRExpr(kind: iekSeqAdd, mutRecv: recv, mutArg: val)
proc mkSeqDel*(seqx, idx: IRExpr; shift = false): IRExpr =
  IRExpr(kind: iekSeqDel, delSeq: seqx, delIdx: idx, delShift: shift)
proc mkSeqInsert*(seqx, val, idx: IRExpr; grow = false): IRExpr =
  IRExpr(kind: iekSeqInsert, insSeq: seqx, insVal: val, insIdx: idx,
         insGrow: grow)
proc mkSeqPop*(seqx: IRExpr): IRExpr =
  IRExpr(kind: iekSeqPop, popSeq: seqx)
proc mkTableSet*(recv, key, val: IRExpr): IRExpr =
  IRExpr(kind: iekTableSet, tabRecv: recv, tabKey: key, tabVal: val)
proc mkTableDel*(recv, key: IRExpr): IRExpr =
  IRExpr(kind: iekTableDel, mutRecv: recv, mutArg: key)
proc mkTabRemovedSince*(cur, base: IRExpr): IRExpr =
  ## RFC-0005 S8bx (item 4).
  IRExpr(kind: iekTabRemovedSince, trCur: cur, trBase: base)
proc mkTabMovedSince*(cur, base: IRExpr): IRExpr =
  ## RFC-0016 PRC-05m. Whether the table `cur` may have been rehashed since it
  ## was the value `base` (`trMoved`): Nim's `enlarge` moved its entries and
  ## freed the store a slot view points into.
  IRExpr(kind: iekTabRemovedSince, trCur: cur, trBase: base, trMoved: true)
proc mkTabSlotHeld*(cur, base: IRExpr): IRExpr =
  ## RFC-0016 PRC-05n. Whether the slot a view into the table `cur` holds
  ## (fixed when it was `base`) still holds an entry after a removal
  ## (`trHeld`): Nim's `del` empties the slot, then its backshift
  ## (`delImplIdx`) may move any present entry into it.
  IRExpr(kind: iekTabRemovedSince, trCur: cur, trBase: base, trHeld: true)
proc mkSetIncl*(recv, elem: IRExpr): IRExpr =
  IRExpr(kind: iekSetIncl, mutRecv: recv, mutArg: elem)
proc mkSetExcl*(recv, elem: IRExpr): IRExpr =
  IRExpr(kind: iekSetExcl, mutRecv: recv, mutArg: elem)

proc mkAssign*(name: string, value: IRExpr;
               move: AssignMove = amUnknown): IRStmt =
  ## A range target's check is `value`'s own range conversion (RFC-0016
  ## K9e: the assignment carries no target type).
  IRStmt(kind: isAssign, aname: name, avalue: value, aMove: move)

proc mkWhile*(cond: IRExpr, body: IRStmt, hasAssumedBound = false,
              counted = false): IRStmt =
  IRStmt(kind: isWhile, wcond: cond, wbody: body,
         wHasAssumedBound: hasAssumedBound, wCounted: counted)

proc mkBreak*(label = ""): IRStmt = IRStmt(kind: isBreak, brkLabel: label)
proc mkContinue*(): IRStmt = IRStmt(kind: isContinue)

proc mkBlock*(stmts: seq[IRStmt]): IRStmt =
  IRStmt(kind: isBlock, stmts: stmts)

proc mkArithBlock*(stamp: ArithStamp; stmts: seq[IRStmt];
                   facts = RoutineArithFacts()): IRStmt =
  ## RFC-0016 W1-d2c. A routine body walked under `stamp`'s arithmetic;
  ## ADM-IR / D2: the stamp is made by `arith_regime.stampFor` alone.
  IRStmt(kind: isBlock, stmts: stmts, blkArith: stamp, blkFacts: facts)

proc mkRoutineBlock*(facts: RoutineArithFacts; stmts: seq[IRStmt]): IRStmt =
  ## RFC-0016 D1. A routine body walked under the stamp `facts` decide: the
  ## stamp is derived here, so the generated code states the facts ONCE per
  ## body (`mkArithBlock(stampFor(f), s, f)` built the constructor twice, and
  ## nothing could make the two disagree but the emitter).
  mkArithBlock(stampFor(facts), stmts, facts)

proc withCheckScope*(b: IRStmt; on: set[CheckOption]): IRStmt =
  ## RFC-0016 PRC-07, int6. `b`, a routine body block, walked under the checks
  ## `on`: the effective set of `rangeChecks`, `boundChecks`, `fieldChecks`,
  ## `objChecks` it is compiled with. A check of the four not in `on` is off
  ## there, whatever the build says.
  b.blkScoped = true
  b.blkOn = on
  b

proc mkLabelledBlock*(label: string; stmts: seq[IRStmt]): IRStmt =
  ## RFC-0005 S8m. A break target: `break label` resumes after it.
  IRStmt(kind: isBlock, stmts: stmts, blkLabel: label)

proc mkIf*(branches: seq[IRBranch], elseBody: IRStmt = nil,
           join = false, value = false, elseEdge = -1): IRStmt =
  IRStmt(kind: isIf, branches: branches, elseBody: elseBody, ifJoin: join,
         ifValue: value, elseEdge: elseEdge)

proc mkLet*(name: string, ty: IRType, value: IRExpr,
           isIntOffsetLocal = false, isVarCopy = false,
           dupFormal = false): IRStmt =
  IRStmt(kind: isLet, lname: name, lty: ty, lvalue: value,
         lIsIntOffsetLocal: isIntOffsetLocal, lIsVarCopy: isVarCopy,
         lDupFormal: dupFormal)

# IRType constructors — used by the parser/typebridge and by tests.
proc tBool*(): IRType =
  IRType(kind: itBool)

proc tInt*(width: int = 64, signed: bool = true, isChar: bool = false): IRType =
  IRType(kind: itInt, width: width, signed: signed, isChar: isChar)

proc tUInt*(width: int): IRType =
  IRType(kind: itInt, width: width, signed: false)

proc withRange*(ty: IRType, lo, hi: int64): IRType =
  ## Issue #162. Refine an `itInt` with the declared bounds of the range
  ## subtype it came from. A fresh `IRType` rather than a mutation: `IRType`
  ## is a `ref` and base types are shared freely across the IR, so refining
  ## one in place would silently narrow every unrelated use of it.
  doAssert ty.kind == itInt, "withRange: not an itInt: " & $ty.kind
  IRType(kind: itInt, width: ty.width, signed: ty.signed,
         hasRange: true, rangeLo: lo, rangeHi: hi, enumName: ty.enumName,
         enumOrds: ty.enumOrds, typeKey: ty.typeKey)

func floatOfBits*(b: uint64): float64 = cast[float64](b)
  ## RFC-0016 INT-77: a float literal carried through emitted code by its bits

proc withFloatRange*(ty: IRType, lo, hi: float64): IRType =
  ## RFC-0016 INT-77. Refine an `itFloat32`/`itFloat64` with the bounds of
  ## the float `range` it came from; a fresh `IRType`, as `withRange`.
  doAssert ty.kind in {itFloat32, itFloat64},
    "withFloatRange: not a float: " & $ty.kind
  if ty.kind == itFloat32:
    IRType(kind: itFloat32, floatRange: true, floatLo: lo, floatHi: hi,
           typeKey: ty.typeKey)
  else:
    IRType(kind: itFloat64, floatRange: true, floatLo: lo, floatHi: hi,
           typeKey: ty.typeKey)

proc withEnumName*(ty: IRType, name: string): IRType =
  ## Issue #163 (rev item 1). Stamp the lifted `itInt`'s ORIGIN enum name —
  ## see `IRType.enumName`'s own field doc for why witness reconstruction
  ## needs it. A fresh `IRType` for the same reason `withRange` is: `IRType`
  ## is a shared `ref`, so mutating one in place would leak the name onto
  ## every other use of the same base type. Carries every existing `itInt`
  ## field forward (unlike `withRange`, which is always called FIRST in the
  ## enum arm and so has nothing of its own to preserve beyond width/signed)
  ## so `ranged(...).withEnumName(...)` chains without dropping the range
  ## just attached.
  doAssert ty.kind == itInt, "withEnumName: not an itInt: " & $ty.kind
  IRType(kind: itInt, width: ty.width, signed: ty.signed,
         hasRange: ty.hasRange, rangeLo: ty.rangeLo, rangeHi: ty.rangeHi,
         enumName: name, enumOrds: ty.enumOrds, typeKey: ty.typeKey)

proc withEnumOrds*(ty: IRType, ords: seq[int64]): IRType =
  ## RFC-0016 INT-84. Stamp a holey enum's declared ordinals (ascending)
  ## onto its lifted `itInt`; see `IRType.enumOrds`. A fresh `IRType`, as
  ## `withEnumName`, carrying every other `itInt` field forward.
  doAssert ty.kind == itInt, "withEnumOrds: not an itInt: " & $ty.kind
  IRType(kind: itInt, width: ty.width, signed: ty.signed,
         hasRange: ty.hasRange, rangeLo: ty.rangeLo, rangeHi: ty.rangeHi,
         enumName: ty.enumName, enumRange: ty.enumRange, enumOrds: ords,
         typeKey: ty.typeKey)

proc withEnumRange*(ty: IRType, lo, hi: int64): IRType =
  ## RFC-0005 S8bv. The enum subrange `range[lo..hi]` of the lifted enum
  ## `ty` (`enumRange`): the enum's width, signedness, name and key, with
  ## the subrange's bounds.
  doAssert ty.kind == itInt and ty.enumName.len > 0,
    "withEnumRange: not a lifted enum"
  IRType(kind: itInt, width: ty.width, signed: ty.signed,
         hasRange: true, rangeLo: lo, rangeHi: hi, enumName: ty.enumName,
         enumRange: true, enumOrds: ty.enumOrds, typeKey: ty.typeKey)

proc tTuple*(fields: seq[IRType], fieldNames: seq[string] = @[],
             objectName: string = "", nominalId: string = "",
             isPlaceholder: bool = false, nameIsRefAlias: bool = false,
             inheritChain: seq[string] = @[],
             ownedFieldNames: seq[string] = @[],
             ownedFieldIds: seq[string] = @[],
             cFieldOffsets: seq[int] = @[],
             recStdEq: bool = false): IRType =
  ## `fieldNames.len` must equal `fields.len` or be empty (positional).
  ## RFC-0005 S8bh: `inheritChain`/`ownedFieldNames`/`ownedFieldIds` -- see
  ## the `IRType` field docs; empty for a type declared without `of`.
  ## `isPlaceholder` (Cluster H Step C): true ONLY for a recursion-truncated
  ## named-ref placeholder (`namedRefPlaceholder` and the inline-ref-field
  ## placeholder, `dsl_typebridge.nim`) — see the `IRType.isPlaceholder`
  ## field doc. `nameIsRefAlias` (Cluster H Step C): true iff `objectName`
  ## itself names a `ref`/`ptr` alias — see the `IRType.nameIsRefAlias` field
  ## doc. Both default false for every ordinary tuple/object construction.
  doAssert fieldNames.len == 0 or fieldNames.len == fields.len
  let names = if fieldNames.len > 0: fieldNames
              else: newSeq[string](fields.len)   ## all-""
  IRType(kind: itTuple, fields: fields, fieldNames: names, objectName: objectName,
         nominalId: nominalId, isPlaceholder: isPlaceholder,
         nameIsRefAlias: nameIsRefAlias, inheritChain: inheritChain,
         ownedFieldNames: ownedFieldNames, ownedFieldIds: ownedFieldIds,
         cFieldOffsets: cFieldOffsets, recStdEq: recStdEq)

proc inheritTagCode*(nominalId: string): int64 =
  ## RFC-0005 S8bh (item 3). The run-type tag a hierarchy object stores for
  ## the type `nominalId` (FNV-1a over the id, folded to 62 bits, never 0:
  ## 0 is the "no deeper type" sentinel). The parser emits the codes a
  ## down-conversion checks and the walker's allocation stores them; both
  ## call this one proc, at compile time and at run time alike, so it
  ## avoids `hashes.hash`, whose string hash differs between the VM and
  ## native code.
  var h = 0xcbf29ce484222325'u64
  for c in nominalId:
    h = h xor uint64(ord(c))
    h = h * 0x100000001b3'u64
  result = int64(h and 0x3FFF_FFFF_FFFF_FFFF'u64)
  if result == 0: result = 1

const
  valueTagPrefix* = "@lvl"
    ## RFC-0016 PRC-HEAPC (W-45b). The hidden fields a value object of an
    ## inheritance hierarchy carries when a program tests `of` against a
    ## proper descendant (`@lvl<j>`, as a ref's tag cells are named). They
    ## hold the run-type tag the native object header holds, which every
    ## value copy copies.
  valueTagCap* = 3
    ## The hierarchy depth the hidden tag covers (levels `1 .. valueTagCap`).

proc isHiddenField*(name: string): bool =
  ## RFC-0016 PRC-HEAPC. `name` is a hidden tag field, not a user field.
  name.len > 1 and name[0] == '@'

proc valueTagLevel*(name: string): int =
  ## RFC-0016 PRC-HEAPC. The level `j` of the hidden field `@lvl<j>`, or 0.
  if name.len <= valueTagPrefix.len or
     name[0 ..< valueTagPrefix.len] != valueTagPrefix: return 0
  result = 0
  for c in name[valueTagPrefix.len .. ^1]:
    if c notin {'0' .. '9'}: return 0
    result = result * 10 + (ord(c) - ord('0'))

proc userFieldNames*(t: IRType): seq[string] =
  ## RFC-0016 PRC-HEAPC. The field names of the object type `t` a user wrote:
  ## `fieldNames` without the hidden tag fields. Every reader that renders,
  ## compares or iterates fields as the program sees them reads this.
  if t == nil or t.kind != itTuple: return
  for n in t.fieldNames:
    if not isHiddenField(n): result.add n

proc hasValueTag*(t: IRType): bool =
  ## RFC-0016 PRC-HEAPC. `t` carries the hidden tag fields.
  if t == nil or t.kind != itTuple: return false
  for n in t.fieldNames:
    if isHiddenField(n): return true

proc valueTagCode*(t: IRType; level: int): int64 =
  ## RFC-0016 PRC-HEAPC. The tag a freshly constructed `t` holds at `level`:
  ## its chain's code at that depth, 0 below its own depth.
  if t == nil or t.kind != itTuple: return 0
  let c = t.inheritChain
  if level >= 1 and level < c.len: inheritTagCode(c[level]) else: 0

proc withoutValueTag*(t: IRType): IRType =
  ## RFC-0016 PRC-HEAPC. `t` without its hidden tag fields (a ref's pointee
  ## keeps its tags as heap cells, never as fields).
  if not hasValueTag(t): return t
  result = IRType(kind: itTuple)
  result[] = t[]
  var fs: seq[IRType]
  var ns: seq[string]
  var os: seq[int]
  for i, n in t.fieldNames:
    if isHiddenField(n): continue
    fs.add t.fields[i]
    ns.add n
    if i < t.cFieldOffsets.len: os.add t.cFieldOffsets[i]
  result.fields = fs
  result.fieldNames = ns
  result.cFieldOffsets = os

proc tArray*(elemTy: IRType, size: int, lo: int64 = 0): IRType =
  IRType(kind: itArray, elemTy: elemTy, size: size, lo: lo)

proc tString*(): IRType =
  IRType(kind: itString)

const cstringObjectName* = "__cstring"
  ## RFC-0016 INT-87. The `objectName` of the tuple a `cstring` is held as
  ## (`tCString`); no Nim identifier starts with `_`, so no user object
  ## shares it.

const cstringIndexOp* = "[]cstring"
  ## RFC-0016 INT-87. The `strOp` of `c[i]` on a `cstring` (`iekStrAt` over
  ## its bytes and the NUL): Nim emits no bound check, so an index outside
  ## `0 .. len` is undefined (`depositUndefinedOob`), never an `IndexDefect`.

proc tCString*(): IRType =
  ## RFC-0016 INT-87. A `cstring`, held BY VALUE: `(nonNil: bool, bytes:
  ## string)`, the bytes up to the first NUL. The tuple's zero, `(false, "")`,
  ## is Nim's zero `cstring`, nil. `allocateSym` adds the well-formedness
  ## facts (nil holds no bytes; no byte is NUL).
  ##
  ## Why by value and not as a `ptr` cell (INT-83's `pointer` shape): every
  ## read stays in the string theory, and aliasing is observable only through
  ## a write, which the by-value form cannot express and so declines by name.
  ## Two `cstring`s at one buffer read the same bytes either way. What the
  ## pair cannot hold is a write through one alias seen by the other: a
  ## write through a `cstring` (`c[i] = x`) declines, its address
  ## (`cast[pointer](c)`, `<`/`<=`/`cmp`, which compare addresses) declines,
  ## `cstring(s)` of a string the SUT holds declines, and a content read
  ## where the SUT may write memory a caller's buffer could be (a `var` or
  ## pointer-holding parameter, a global) declines (`cstrAliasHazard`,
  ## `dsl_parser.nim`). A ptr cell would relate two `cstring`s, but not a
  ## `cstring` and the `var string` it was made from, so it would decline
  ## the same writes at the cost of the heap machinery on every read.
  tTuple(@[IRType(kind: itBool), IRType(kind: itString)], @["nonNil", "bytes"],
         objectName = cstringObjectName)

proc isCStringTy*(t: IRType): bool =
  ## RFC-0016 INT-87. `t` is a `cstring` (`tCString`).
  t != nil and t.kind == itTuple and t.objectName == cstringObjectName

proc irHoldsCString*(t: IRType; depth = 0): bool =
  ## RFC-0016 INT-87. A value of `t` holds a `cstring` somewhere by value.
  if t == nil or depth > 16: return false
  if isCStringTy(t): return true
  case t.kind
  of itTuple:
    for f in t.fields:
      if irHoldsCString(f, depth + 1): return true
  of itArray: return irHoldsCString(t.elemTy, depth + 1)
  of itSeq: return irHoldsCString(t.seqElemTy, depth + 1)
  of itDistinct: return irHoldsCString(t.distinctBase, depth + 1)
  else: discard
  false

proc tUninterp*(name: string; refKey = ""): IRType =
  ## Phase 15 Z3b: the IR type of an uninterpreted reference (`svUninterpRef`).
  ## `refKey`: `uninterpRefKey` (RFC-0016 K9c follow-up).
  IRType(kind: itUninterp, uninterpName: name, uninterpRefKey: refKey)

proc tFloat32*(): IRType = IRType(kind: itFloat32)   ## Phase 15 F1
proc tFloat64*(): IRType = IRType(kind: itFloat64)   ## Phase 15 F1

proc tDistinct*(name: string, base: IRType,
                stdEq: bool = false): IRType =
  ## Phase 15 G4 (ADR-0008 D4): a `distinct T` type modelled as a fresh
  ## uninterpreted Z3 sort named `name`, carrying its base `IRType`.
  ## `stdEq` (RFC-0016 HRV-81f): the probed borrowed `==`/`hash` of a set
  ## element (`distinctStdEq`).
  IRType(kind: itDistinct, distinctName: name, distinctBase: base,
         distinctStdEq: stdEq)

proc tRef*(pointeeTy: IRType; addrHash = false): IRType =
  ## Phase 15 R1a (ADR-0010): a `ref T` type carrying its pointee `T`.
  ## RFC-0016 HRV-81i: `addrHash`, a set element's probed identity
  ## `==`/`hash` (`refAddrHash`).
  IRType(kind: itRef, refPointeeTy: withoutValueTag(pointeeTy),
         refAddrHash: addrHash)

proc tPtr*(pointeeTy: IRType): IRType =
  ## Phase 15 R1a (ADR-0010): a `ptr T` type carrying its pointee `T`.
  IRType(kind: itPtr, ptrPointeeTy: withoutValueTag(pointeeTy))

proc tSeq*(elemTy: IRType): IRType =
  IRType(kind: itSeq, seqElemTy: elemTy)

proc tDeque*(elemTy: IRType): IRType =
  ## RFC-0016 PRC-42c. `deques.Deque[T]`: a seq of the elements front to back.
  IRType(kind: itSeq, seqElemTy: elemTy, seqDeque: true)

proc tUnsupportedFieldSeq*(elemTy: IRType, reason: string,
                            kind: SymexErrorKind = seNestedSeqUnsupported): IRType =
  ## Round-6 Bug #2 (scoped decline) — see the doc block beside
  ## `isUnsupportedFieldPlaceholder` for the full mechanism. `reason` is a
  ## `dsl_typebridge.fieldDeclineMsg`-formatted string (parse-time-captured
  ## location + note); non-empty, always (an empty `reason` would silently
  ## look like an ordinary seq to `isUnsupportedFieldPlaceholder`). `kind`
  ## (N47-followup, walker v110) defaults to `seNestedSeqUnsupported` — every
  ## PRE-EXISTING caller (the declared-field-type-gap origin) keeps its exact
  ## classification unchanged; an OPERATION-level degrade origin (e.g.
  ## `iekSeqAdd`, runtime.nim) passes its own kind explicitly. See
  ## `seqUnsupportedFieldKind`'s doc (above) for why the two origins need
  ## different classifications.
  doAssert reason.len > 0, "tUnsupportedFieldSeq: reason must be non-empty"
  IRType(kind: itSeq, seqElemTy: elemTy, seqUnsupportedFieldReason: reason,
         seqUnsupportedFieldKind: kind)

proc tabFlavorOrPlain*(t: IRType): TabFlavor =
  ## RFC-0016 PRC-42b. The flavor of a table type; `tfPlain` for any other.
  if t != nil and t.kind == itTable: t.tabFlavor else: tfPlain

proc tTable*(keyTy, valTy: IRType; flavor = tfPlain): IRType =
  IRType(kind: itTable, tabKeyTy: keyTy, tabValTy: valTy, tabFlavor: flavor)

proc tOrderedSet*(elemTy: IRType): IRType =
  ## RFC-0016 114ac''. `sets.OrderedSet[T]`: Nim's `OrderedTable` layout
  ## without values (`setimpl.nim`: the same probe, the same `first`/`next`
  ## chain), held as the ordered map of its elements to `true`, so its
  ## insertion order is the OrderedTable's (PRC-42h). `incl` of a present
  ## element keeps its position, as `[]=` of a present key does; `excl`
  ## rebuilds the chain without it, as OrderedTable `del` does.
  IRType(kind: itTable, tabKeyTy: elemTy, tabValTy: tBool(),
         tabFlavor: tfOrdered, tabOrdSet: true)

proc isOrdSetTy*(ty: IRType): bool =
  ## RFC-0016 114ac''. `ty` is an `OrderedSet` (`tOrderedSet`).
  ty != nil and ty.kind == itTable and ty.tabOrdSet

proc tSet*(elemTy: IRType): IRType =
  IRType(kind: itSet, setElemTy: elemTy)

proc tBitSet*(elemTy: IRType): IRType =
  ## RFC-0005 S8bq. Nim's builtin `set[elemTy]`.
  IRType(kind: itBitSet, bsElemTy: elemTy)

const sharedTouch* = "s:shared"
  ## RFC-0005 S8cq. In `ccTouch`: a by-value actual whose memory the formal may
  ## share, so a body reaching anything outside its formals may write it.

const boundsCheckSynthWord* = "ixck"
  ## RFC-0005 S8bq. The `freshSynth` word of the `isIndex` statement a seq
  ## element ASSIGNMENT emits for its bounds check (Nim checks the index
  ## before evaluating the value): its bound value is never read, so it is
  ## not an element read (`newSeqUninit`'s unwritten-element taint skips
  ## it). Its name is `"__sym_" & boundsCheckSynthWord & "_" & n`.

const maxRadixLen* = 16400
  ## RFC-0016 HRV-73c. The largest literal `len` of `toHex`/`toBin`/`toOct`
  ## modelled: the pad past the operand's digits (`len - full`, `full` >= 16)
  ## is a constant string of at most `maxRadixLen - 16` bytes. A longer
  ## literal `len` declines by name (`<name>_len_above_bound`). RFC-0016
  ## HRV-73f: 4112 -> 16400, measured in raw Z3 (5.1.0): a 16384-byte
  ## constant pad decides a length, a byte, a pad-byte refutation and a
  ## literal equality in 0.1 to 8 s; at 65536 bytes the refutations take
  ## 16 to 17 s, past the budget.

const maxRadixSymLen* = 272
  ## RFC-0016 HRV-73c. The largest symbolic `len` of a radix format modelled:
  ## its pad is `substr(run, 0, max(len - full, 0))` over a constant run of
  ## `maxRadixSymLen - 16` bytes, a pure term of `len` (no fresh string tied
  ## by path facts, INT-144). Measured (c): a 4096-byte run made `n1d` and
  ## `p2` of `tsymex_0016_hrv73c_radix` run past 900 s, a fresh pad with
  ## length and regex facts stalled `p2` too, and a 256-byte run decides
  ## every pin in seconds. A symbolic `len` above this declines on its path
  ## (`feUnsupportedOp`).

const toHexBytesOp* = "toHex:bytes"
  ## RFC-0016 HRV-73d. The `iekRadixFmt` strOp of `toHex(s: string)` (a byte
  ## string's hex digits, one string operand), beside the radix formats'
  ## `"<name>:<base>:<digits>:<sig>"`.

const maxModelledInitialSize* = 1'i64 shl 20
  ## RFC-0005 S8at. The largest `initialSize` an `initTable`/`initHashSet`
  ## call is modelled at (`dsl_parser.parseInitContainer`). RFC-0005 S8bc /
  ## batch 5: the largest length every seq constructor is
  ## (`parseNewSeqLen`). Batch 7: moved here from `dsl_parser` so that
  ## `runtime.maxWitnessSeqLen`, which S8bl defined as this bound, is it.

const maxBitSetDomain* = 1 shl 16
  ## RFC-0005 S8bq. Nim's own limit on a set's base type: at most 2^16
  ## values.

const maxBitSetIterDomain* = 256
  ## RFC-0005 S8bv. The largest base-type domain `for x in s` over a builtin
  ## set is unrolled over (one guarded step per value of `T`): `char`,
  ## `int8`, `uint8`, `bool` and any enum or range of at most 256 values. A
  ## larger domain (`set[int16]`) declines, scoped to its path.

proc bitSetDomain*(elemTy: IRType): tuple[ok: bool, lo: int64, size: int] =
  ## RFC-0005 S8bq. The values of a `set[elemTy]` base type: `lo` and the
  ## count, bit `i` of the set standing for value `lo + i`. A `bool`
  ## (`false`, `true`), a range or enum (its declared bounds), else an 8-
  ## or 16-bit int's whole width (`char` is `uint8`). Not `ok` for any other
  ## type, or one with more than `maxBitSetDomain` values.
  if elemTy == nil: return (false, 0'i64, 0)
  case elemTy.kind
  of itBool: (true, 0'i64, 2)
  of itInt:
    if elemTy.hasRange:
      if elemTy.rangeHi < elemTy.rangeLo or
         elemTy.rangeHi - elemTy.rangeLo >= int64(maxBitSetDomain):
        return (false, 0'i64, 0)
      (true, elemTy.rangeLo, int(elemTy.rangeHi - elemTy.rangeLo + 1))
    elif elemTy.width in [8, 16]:
      let n = 1 shl elemTy.width
      (true, (if elemTy.signed: -int64(n div 2) else: 0'i64), n)
    else: (false, 0'i64, 0)
  else: (false, 0'i64, 0)

proc mkBitSet*(op: BitSetOp; args: seq[IRExpr]; setTy: IRType): IRExpr =
  ## RFC-0005 S8bq. An operation on builtin `set[T]` values (`BitSetOp`).
  IRExpr(kind: iekBitSet, bsOp: op, bsArgs: args, bsSetTy: setTy)

proc mkPtrCast*(arg: IRExpr; ty: IRType): IRExpr =
  ## RFC-0016 INT-83. `arg` (an address) reinterpreted as `ty`, where one of
  ## the two is Nim's `pointer` (`isPointerTy`).
  IRExpr(kind: iekPtrCast, pcArg: arg, pcTy: ty)

proc satAdd64*(a, b: int64): int64 =
  ## D2 (round-6 review remediation, N9 companion). Saturating add: caps at
  ## `high(int64)` instead of wrapping. Shared by `allocCostOf` (below) and
  ## any caller that folds a sequence of costs without risking overflow.
  if a >= high(int64) - b: high(int64) else: a + b

proc satMul64*(a, b: int64): int64 =
  ## D2 companion to `satAdd64`: saturating multiply. `a`/`b` are always
  ## non-negative counts (array sizes / allocation costs) in this module's
  ## callers, so the simple `high div b` guard is sufficient (no negative-
  ## operand sign case to handle).
  if a == 0 or b == 0: 0'i64
  elif a > high(int64) div b: high(int64)
  else: a * b

func isTableContainerValTy*(valTy: IRType): bool
  ## RFC-0005 S8at fwd-decl (defined with `isTableValTy`).

func isTreeSeqElemTy*(elemTy: IRType): bool
  ## RFC-0005 S8bc fwd-decl (defined below `isBackedSeqElemTy`'s decl).

proc allocCostOf*(t: IRType): int64 =
  ## D2 (round-6 review remediation, N9 companion). Predicts, WITHOUT
  ## allocating anything, the number of leaf Z3 constant/array allocations
  ## `allocateSym` (`runtime.nim`) would perform for a value of type `t`.
  ## Mirrors `allocateSym`'s own recursive dispatch kind-for-kind — this is
  ## the fix for the gap N9's flat `arm.fieldTypes.len` count missed: N9
  ## bounded the NUMBER of fields but not what each field itself costs to
  ## allocate, so a composite field type (nested array/tuple/variant) could
  ## amplify allocation work far past what the flat field count suggested
  ## (a single `array[1_000_000, int]` field counts as `1` under N9's flat
  ## scheme but costs 1,000,000 real Z3 allocations).
  ##   - itArray:  `size` COPIES of the element cost (mirrors allocateSym's
  ##     `for i in 0 ..< ty.size` loop) — the dominant amplifier this slice
  ##     targets.
  ##   - itTuple:  the SUM of each field's cost (one recursive `allocateSym`
  ##     call per field).
  ##   - itVariant: disc cost + all plain-field costs + EVERY declared arm's
  ##     field costs summed — allocateSym's `itVariant` arm allocates fields
  ##     for ALL arms unconditionally, not just the constructed tag (see
  ##     `isVariantConstructSym`'s own doc comment for why construction has
  ##     no "active arm" to narrow to).
  ##   - itMultiVariant: same shape, per axis (disc + that axis's arms'
  ##     fields), plus the shared plain fields once.
  ##   - itSeq: O(1) — `allocateSeqDataRaw` is a SINGLE `mkArrayVar` call
  ##     regardless of element type; it never loops per element. Cost is the
  ##     length var + the data array var, a flat `2`.
  ##   - itTable / itSet: O(1) for the same reason (a fixed small number of
  ##     backing Z3 array/int consts, never a per-entry loop) — `3`/`2`.
  ##   - itDistinct: `1` (the fresh distinct-sort const) PLUS the recursive
  ##     cost of the ejected base (`allocDistinctSym` allocates both).
  ##   - every other scalar leaf (int/bool/float/string/uninterp/ref/ptr):
  ##     `1` (a single fresh Z3 const; `itRef`/`itPtr` allocate one address
  ##     const at THIS level — the pointee is materialised lazily on deref,
  ##     never at allocation time, so it does not recurse here).
  ## Saturates at `high(int64)` (via `satAdd64`/`satMul64`) instead of
  ## overflowing on a pathological shape (e.g. `array[1_000_000, T]` nested
  ## under more composites) — a saturated "huge" cost still trips whatever
  ## budget check consumes it, the honest/safe outcome (never wraps to a
  ## small/negative number that would silently clear a budget it should
  ## have exceeded).
  case t.kind
  of itInt, itBool, itFloat32, itFloat64, itString, itUninterp, itRef, itPtr:
    1'i64
  of itDistinct:
    satAdd64(1'i64, allocCostOf(t.distinctBase))
  of itTuple:
    var total = 0'i64
    for f in t.fields:
      total = satAdd64(total, allocCostOf(f))
    total
  of itArray:
    satMul64(int64(t.size), allocCostOf(t.elemTy))
  of itSeq:
    # RFC-0005 S8bc: a tree element's leaves are data arrays too (and a
    # prototype of the element is allocated for their sorts).
    if isTreeSeqElemTy(t.seqElemTy): satAdd64(2'i64, allocCostOf(t.seqElemTy))
    else: 2'i64
  of itTable:
    # RFC-0005 S8at: a container value's leaves are data arrays too.
    if isTableContainerValTy(t.tabValTy): satAdd64(2'i64, allocCostOf(t.tabValTy))
    else: 3'i64
  of itSet:
    2'i64
  of itBitSet:
    1'i64   ## RFC-0005 S8bq: one bit-vector const
  of itVariant:
    var total = allocCostOf(t.vDiscTy)
    for pf in t.vPlainFieldTypes:
      total = satAdd64(total, allocCostOf(pf))
    for arm in t.vArms:
      for ft in arm.fieldTypes:
        total = satAdd64(total, allocCostOf(ft))
    total
  of itMultiVariant:
    var total = 0'i64
    for pf in t.mvPlainFieldTypes:
      total = satAdd64(total, allocCostOf(pf))
    for ax in t.mvAxes:
      total = satAdd64(total, allocCostOf(ax.discTy))
      for arm in ax.arms:
        for ft in arm.fieldTypes:
          total = satAdd64(total, allocCostOf(ft))
    total

# ---------------------------------------------------------------------------
# Round-6 Bug #2 (scoped decline, ADR/RFC fork-resolution 2026-08-15) —
# per-field UNSUPPORTED PLACEHOLDER.
#
# `classifyObjectRecordFields` (dsl_typebridge.nim) marks a declared
# object/variant field whose type is structurally unsupported for allocation
# backing (today: `seq[T]` where `T` is not in `allocateSeqDataRaw`'s backed
# element set, `runtime.nim`) with `seqUnsupportedFieldReason` set — the
# `itSeq` KIND and `seqElemTy` are otherwise UNCHANGED (deliberately NOT an
# `itUninterp` swap: this field still needs a real `seq[T]`-shaped witness
# reader — see `emitTyAndReader`'s `itSeq` arm — and must still pass
# `isRenderableWitnessTy` so it never re-triggers CR-2c's WHOLE-PARAMETER
# demotion, which would reintroduce a whole-run poison by a different
# route). This extends R8's `unsupportedFieldPlaceholder` precedent from
# "omitted constructor field" to "declared field type" scope.
# `allocateSym`'s `itSeq` arm recognizes the flag and allocates a FRESH,
# length-FORCED-TO-ZERO placeholder (never raises, never calls
# `allocateSeqDataRaw`) instead of the CR-2b/CR-2c `__unsupported:`/
# `__unsupported_witness:` `itUninterp` placeholders' whole-run raise —
# those are reached at top-level PARAMETER-allocation time (before ANY body
# is walked, so a whole-run degrade is the only sound option); this one is
# reached allocating one FIELD of a possibly-otherwise-clean object, so
# eagerly raising would reintroduce exactly Bug #2 (an untouched arm's field
# poisoning the whole type). `dsl_parser.nim`'s `nnkDotExpr` field-read arms
# use `isUnsupportedFieldPlaceholder` to detect a READ of this placeholder
# and deposit an SND-1 taint on that read's own statement (classified,
# path-scoped) instead of building a real field accessor; `retBindEq`
# (runtime.nim) uses the mirrored `SymVal.isUnsupportedFieldPlaceholder` flag
# to SKIP the eq constraint on such a field (no-constraint = sound
# over-approximation — the read-taint owns honesty).
proc isUnsupportedFieldPlaceholder*(ty: IRType): bool =
  ty.kind == itSeq and ty.seqUnsupportedFieldReason.len > 0

func seqCellTy*(elemTy: IRType): IRType =
  ## RFC-0005 S8ba. The sort a seq's backing array holds for `elemTy`: a
  ## `distinct T` element is stored as its base (followed down a nested
  ## chain) and re-boxed where a read has the distinct static type
  ## (`isIndex`, `isSeqPop`). A `D(x)` conversion is the parser's identity
  ## (RFC-0005 S8p), so a base value is already what a distinct-typed local
  ## holds; every use ejects to the base (`ejectBase`). Before S8ba a
  ## `seq[Meters]` local was an unbacked placeholder and every read of it
  ## declined.
  result = elemTy
  while result != nil and result.kind == itDistinct:
    result = result.distinctBase

func heapTreeTy*(ty: IRType): bool
func heapCompoundTy*(ty: IRType): bool
func heapParts*(ty: IRType): seq[tuple[label: string; ty: IRType]]
  ## RFC-0005 S8bc fwd-decls (defined below `isBackedSetElemTy`).

func isBackedSeqElemTy*(elemTy: IRType): bool
  ## RFC-0005 S8bc fwd-decl.

func seqBackedTy*(ty: IRType): bool =
  ## RFC-0005 S8bc. A seq type `allocateSym` backs with real data arrays (not
  ## the inert placeholder of an unbacked element type).
  ty.kind == itSeq and ty.seqUnsupportedFieldReason.len == 0 and
    isBackedSeqElemTy(ty.seqElemTy)

func isBackedTableTy*(keyTy, valTy: IRType): bool
  ## RFC-0016 HRV-85d fwd-decl.

func ordTabSeqCellTy*(ty: IRType): bool =
  ## RFC-0016 HRV-85d. A backed `OrderedTable` held as a seq element: a
  ## plain Table's leaves (data, present, len and a container value's more)
  ## and two more, the insertion-order stamp array and the counter (PRC-42h's
  ## `tabOrdStamp` / `tabOrdNext`, `heapLeafSuffixes`). A counter of -1 is
  ## an element stored with an unknown order. Only a seq element: anywhere
  ## else an `OrderedTable` is no cell value (`heapCompoundTy` is `tfPlain`).
  ty != nil and ty.kind == itTable and ty.tabFlavor == tfOrdered and
    isBackedTableTy(ty.tabKeyTy, ty.tabValTy)

func isTreeSeqElemTy*(elemTy: IRType): bool =
  ## RFC-0005 S8bc (item 3). A seq element held LEAF-SPLIT: a by-value
  ## tuple, object, array or `distinct` whose parts are all cell values
  ## (`heapTreeTy` and `heapCompoundTy`, the heap's own cell model). The
  ## seq holds one `Int -> leaf` array per leaf of the element
  ## (`heapLeafSuffixes`), the first in `seqDataRaw` and the rest in
  ## `seqDataMore`, as a `Table`'s container value is held (`tvTree`,
  ## S8at). A read selects every leaf at the index and rebuilds the value
  ## (`svWithLeaves`); a store writes every leaf. A by-value case object
  ## (`itVariant` / `itMultiVariant`) is a tree too.
  ##
  ## RFC-0005 batch 4: decided on the element's CELL type (`seqCellTy`,
  ## S8ba). A `distinct` element is held as its base, so a `distinct` over
  ## a scalar is S8ba's one data array of the base (not a one-leaf tree),
  ## and a `distinct` over a tree is its base's leaves; either way a read
  ## at the distinct static type re-boxes. Two representations of one
  ## `seq[Meters]` would otherwise meet in one merge or store.
  ##
  ## RFC-0016 PRC-23 / PRC-34: a backed seq element (`seq[seq[T]]`) is held
  ## leaf-split too, as a seq part of a tree element already was: one
  ## `Int -> data` array and one `Int -> len` array (`heapLeafSuffixes`),
  ## so a nested seq is a value (a store into the outer seq copies the inner
  ## arrays, and a copy of the outer seq does not see a later store).
  let cell = seqCellTy(elemTy)
  (heapTreeTy(cell) and heapCompoundTy(cell)) or
    (cell != nil and cell.kind == itSeq and seqBackedTy(cell)) or
    # RFC-0016 HRV-85b: a plain backed `Table` element, held as its leaves
    # (`heapLeafSuffixes`: data, present, len and a container value's more).
    (cell != nil and cell.kind == itTable and heapCompoundTy(cell)) or
    # RFC-0016 HRV-85c: and a backed `HashSet` element (data and len).
    (cell != nil and cell.kind == itSet and heapCompoundTy(cell)) or
    # RFC-0016 HRV-85d: and a backed `OrderedTable` element, whose insertion
    # order rides two more leaves (`ordTabSeqCellTy`).
    ordTabSeqCellTy(cell)

func isBackedSeqElemTy*(elemTy: IRType): bool =
  ## Mirrors EXACTLY the element kinds `allocateSeqDataRaw` (`runtime.nim`)
  ## can back with a real Z3 array-of-`V` representation — its `case
  ## elemTy.kind` arms for `itRef`/`itPtr` (uninterpreted `Ref_T` element
  ## sort), `itBool`, `itFloat32`, `itFloat64`, `itString`, and `itInt` (any
  ## fixed width). Every OTHER element kind (itTuple, itSeq, itTable, itSet,
  ## itVariant, itMultiVariant, itDistinct, itUninterp, …) falls to
  ## `allocateSeqDataRaw`'s `else` arm, which raises
  ## `SymexNestedSeqUnsupportedError` — this is the SAME "never duplicate the
  ## match" discipline `isRenderableSeqElemTy` documents for the witness-
  ## reader fragment, but for the (broader, allocation-time) backing
  ## fragment; the two predicates are intentionally DIFFERENT (a `seq[bool]`/
  ## `seq[string]` is backed here but not witness-renderable there — do not
  ## conflate them). Used by `classifyObjectRecordFields`
  ## (dsl_typebridge.nim) to detect a field needing the scoped-decline
  ## placeholder above. RFC-0005 S8ba: a distinct element is backed when
  ## its base is (`seqCellTy`). RFC-0005 S8bc: and a tree element
  ## (`isTreeSeqElemTy`), leaf-split. Was a scoped decline
  ## (`seNestedSeqUnsupported`) in every position.
  let elemTy = seqCellTy(elemTy)
  elemTy.kind in {itBool, itFloat32, itFloat64, itString, itRef, itPtr} or
  elemTy.kind == itInt or isTreeSeqElemTy(elemTy)

# ---------------------------------------------------------------------------
# RFC-chapulin-hardening CR-2c (Cluster 2 — Crash-totality) shared
# renderability predicates.
#
# `emitTyAndReader` (`symex.nim`) is a POST-SOLVE witness-reader codegen
# macro that only knows how to build a Nim reader expression for a fixed
# sub-fragment of `itSeq`/`itTable`/`itSet` element/key/value shapes; every
# other shape used to `error()` at macro-expansion time (a compile abort,
# strictly worse than `sxUnknown` under §0 Invariant 3). `classifyType`
# (`dsl_typebridge.nim`) now consults these SAME predicates at classify
# time to decide whether to build a real `itSeq`/`itTable`/`itSet` or fall
# back to an `itUninterp("__unsupported_witness:" & s)` placeholder (which
# `allocateSym` turns into a classified whole-run `sxUnknown` at
# parameter-allocation time, before the witness reader is ever reached).
# ONE shared helper per container kind — never duplicate the match between
# the classify site and the codegen site, or the two can silently drift
# apart (over- or under-triggering the degrade).
type
  SeqWitnessReader* = enum
    ## RFC-0005 S8bx (item 2). The reader `emitTyAndReader`'s `itSeq` arm
    ## builds for a seq type, chosen by `seqWitnessReader` -- the ONE
    ## classifier the arm dispatches on and `isRenderableWitnessTy` judges,
    ## so the reader and the predicate cannot drift apart. (They did: the
    ## predicate called a placeholder seq renderable whatever its element,
    ## while the reader recursed into the element and could hit its guard.)
    swrPlaceholder  ## the unbacked scoped-decline placeholder: an empty literal
    swrInt64        ## `readSeqInt`
    swrScalarAs     ## a `char` or enum element: `readSeqAs[T]`
    swrFixedInt     ## any other fixed-width int: `readSeqInt8` .. `readSeqUInt64`
    swrBool         ## `readSeqBool` (RFC-0005 S8ar)
    swrString       ## `readSeqString` (RFC-0005 S8ar)
    swrFloat64      ## `readSeqFloat64` (Phase 15 F9b)
    swrFloat32      ## `readSeqFloat32` (Phase 15 F9b)
    swrTree         ## a by-value tree element: `readSeqAs[T]` (RFC-0005 S8bc)
    swrRef          ## a `ref` element: each element a position (R3, S8f/S8h)
    swrDistinct     ## a `distinct` element: the base seq, converted back (RFC-0005 S8bd)
    swrNone         ## no reader

proc seqWitnessReader*(ty: IRType): SeqWitnessReader =
  ## RFC-0005 S8bx (item 2). The reader of the seq type `ty` (was
  ## `isRenderableSeqElemTy`, a second copy of the arm's element dispatch).
  ## RFC-chapulin-hardening M1: every fixed-width int; RFC-0005 S8ar: `bool`
  ## and `string`; S8bc: a `char` or enum element, and a tree element;
  ## S8bd: a `distinct` element (any chain of them) whose cell (`seqCellTy`)
  ## is a renderable int or float, not an enum: S8ba backs such a seq, and
  ## the reader reads the cells as the base seq and converts each element
  ## back through the chain.
  if isUnsupportedFieldPlaceholder(ty): return swrPlaceholder
  let e = ty.seqElemTy
  case e.kind
  of itInt:
    if e.width notin {8, 16, 32, 64}: swrNone
    elif e.signed and e.width == 64 and not e.isChar and e.enumName.len == 0:
      swrInt64
    elif e.isChar or e.enumName.len > 0: swrScalarAs
    else: swrFixedInt
  of itBool: swrBool
  of itString: swrString
  of itFloat64: swrFloat64
  of itFloat32: swrFloat32
  of itRef: swrRef
  of itDistinct:
    let cell = seqCellTy(e)
    if cell == nil: swrNone
    elif cell.kind == itInt:
      if cell.enumName.len == 0 and cell.width in {8, 16, 32, 64}: swrDistinct
      else: swrNone
    elif cell.kind in {itFloat32, itFloat64}: swrDistinct
    else: swrNone
  else:
    # RFC-0016 PRC-23: a seq element (`seq[seq[T]]`) too. It is extracted
    # as a tree element is (`extractTreeValue`'s `itSeq` arm: each inner
    # length is the model's, read through `seqElemAt`'s clamp at 0) and read
    # back by `readSeqAs`'s seq arm (`readCellSeq`).
    # HRV-85b-fix: a plain backed `Table` element reads as a tree element does
    # (`readSeqAs`' `Table` arm, the heap's cell layout through
    # `readCellTable`); the parameter, or the field of one, renders.
    if isTreeSeqElemTy(e): swrTree
    else: swrNone

func isContainerIntLeaf*(t: IRType): bool =
  ## RFC-0005 S8z. A `Table` value / `HashSet` element type the container
  ## models back: any fixed-width integer -- `int8`..`int64`,
  ## `uint8`..`uint64`, `char`, `byte`, an enum, a `range` -- stored in the
  ## 64-bit cell sign- or zero-extended by its own signedness and read back
  ## at its own width, and `bool` (cell 0 / 1). Was `int` / `int64` only.
  t != nil and (t.kind == itInt and t.width in {8, 16, 32, 64} or
                t.kind == itBool)

func isTableKeyTy*(keyTy: IRType): bool =
  ## RFC-0005 S8ar. A `Table` key type the model backs: `string` (a Z3
  ## string key) or an `isContainerIntLeaf` (its 64-bit cell, a `HashSet`
  ## member's encoding). Was `string` only.
  ## RFC-0005 S8at: a `float32` or `float64` key, held as its IEEE bit
  ## pattern with `-0.0` folded onto `0.0` and a NaN never found
  ## (`floatKeyCell` / `tabKeyNaN`, runtime.nim).
  keyTy != nil and (keyTy.kind in {itString, itFloat32, itFloat64} or
                    isContainerIntLeaf(keyTy))

func isSetRecordElemTy*(t: IRType): bool
  ## RFC-0016 HRV-81i fwd-decl (defined with the set predicates below).

func isTableContainerValTy*(valTy: IRType): bool =
  ## RFC-0005 S8at. A `Table` value that is itself a container the model
  ## backs: a seq of a backed element type, a backed `HashSet`, a backed
  ## `Table`. The table holds it leaf-split, one data array per leaf of the
  ## value (`heapLeafSuffixes`, the layout a heap cell of the type has):
  ## a seq's element array and length, a set's members and size, a table's
  ## own arrays. Declined before S8at (`seUnsupportedTableValType`).
  valTy != nil and (
    (valTy.kind == itSeq and valTy.seqUnsupportedFieldReason.len == 0 and
     isBackedSeqElemTy(valTy.seqElemTy)) or
    (valTy.kind == itSet and (isContainerIntLeaf(valTy.setElemTy) or
       valTy.setElemTy.kind in {itFloat32, itFloat64} or   ## HRV-81d
       isSetRecordElemTy(valTy.setElemTy))) or   ## HRV-81i
    (valTy.kind == itTable and valTy.tabFlavor == tfPlain and
     isBackedTableTy(valTy.tabKeyTy, valTy.tabValTy)) or
    # RFC-0005 S8bz (item 2): a by-value tuple, object, array or case object,
    # one data array per leaf, as a seq holds it (`isTreeSeqElemTy`).
    (valTy.kind in {itTuple, itArray, itVariant, itMultiVariant} and
     heapTreeTy(valTy)))

func isTableValTy*(valTy: IRType): bool =
  ## RFC-0005 S8ar. A `Table` value type the model backs: an
  ## `isContainerIntLeaf` (its 64-bit cell), a `string`, a `float32` or a
  ## `float64` (a term of its own sort). Was the integer cell only. A value
  ## that is itself a container, an aggregate or a ref is a scoped decline
  ## (`seUnsupportedTableValType`): the data array holds one term per key,
  ## and none of those is one term.
  ## RFC-0005 S8at: and a container value (`isTableContainerValTy`).
  ## RFC-0016 PRC-HEAPB (W-44): and a `ref T`, one heap address (the seq of
  ## refs' element sort, `Ref_T`); a free table of refs has no witness reader
  ## (`isRenderableTableTy`).
  valTy != nil and (isContainerIntLeaf(valTy) or
                    valTy.kind in {itString, itFloat32, itFloat64, itRef} or
                    isTableContainerValTy(valTy))

func isBackedTableTy*(keyTy, valTy: IRType): bool =
  ## RFC-0005 S8z. The `Table[K, V]` shapes `allocateSym` backs. RFC-0005
  ## S8ar: an `isTableKeyTy` key and an `isTableValTy` value (was `string`
  ## keys and an integer value). Every other key or value type is a scoped
  ## decline (`seUnsupportedTableKeyType` / `seUnsupportedTableValType`).
  isTableKeyTy(keyTy) and isTableValTy(valTy)

func distinctGround*(ty: IRType): IRType =
  ## RFC-0005 S8ar. The base a `distinct` (chain) ejects to.
  result = ty
  while result != nil and result.kind == itDistinct: result = result.distinctBase

func isSetRecordLeafTy*(t: IRType): bool =
  ## RFC-0016 HRV-81e. A leaf of a record `HashSet` element: a scalar one
  ## 64-bit cell holds (`isContainerIntLeaf`, or a float's `floatKeyCell`).
  ## A holey enum (declared ordinals with gaps) is not one: a fresh member
  ## the witness fills could name a gap.
  if t != nil and t.kind == itInt and t.enumOrds.len > 0 and t.hasRange and
     int64(t.enumOrds.len) != t.rangeHi - t.rangeLo + 1:
    return false
  isContainerIntLeaf(t) or (t != nil and t.kind in {itFloat32, itFloat64})

func isSetShapeRec(t: IRType): bool =
  ## RFC-0016 HRV-81f. `t`, a `distinct` chain ejected, is a scalar leaf or
  ## a tuple or plain object of such: no inheritance (no hidden tag field),
  ## no recursion placeholder, at least one field, nested to any depth.
  let g = distinctGround(t)
  if g == nil: return false
  if g.kind != itTuple: return isSetRecordLeafTy(g)
  if g.isPlaceholder or g.fields.len == 0 or g.inheritChain.len > 0:
    return false
  for i, f in g.fields:
    if isHiddenField(g.fieldNames[i]) or not isSetShapeRec(f): return false
  true

func isSetAggKind*(t: IRType): bool =
  ## RFC-0016 HRV-81f. A `HashSet` element held at a leaf-split key
  ## (`setRecordKey`): a tuple, an object or a `distinct`.
  t != nil and t.kind in {itTuple, itDistinct}

func isSetRecordShapeTy*(t: IRType): bool =
  ## RFC-0016 HRV-81e. A tuple or plain object of scalar leaves, or (HRV-81f)
  ## of such records, or a `distinct` over a leaf or a record. Its `HashSet`
  ## member is one key, the concatenation of its leaves' cells
  ## (`setRecordKey`, `setLeafTys`).
  isSetAggKind(t) and isSetShapeRec(t)

func setLeafTys*(t: IRType): seq[IRType] =
  ## RFC-0016 HRV-81f. The scalar leaves of a record element in key order
  ## (a `distinct` ejected, a nested record flattened).
  let g = distinctGround(t)
  if g != nil and g.kind == itTuple:
    for f in g.fields: result.add setLeafTys(f)
  else:
    result.add g

func setElemStdEq*(t: IRType): bool =
  ## RFC-0016 HRV-81e/81f. The probed structural `==`/`hash` flag.
  t != nil and ((t.kind == itTuple and t.recStdEq) or
                (t.kind == itDistinct and t.distinctStdEq))

func isSetRecordElemTy*(t: IRType): bool =
  ## RFC-0016 HRV-81e. A record `HashSet` element the model backs: its shape
  ## (`isSetRecordShapeTy`) and a structural `==`/`hash` (`setElemStdEq`). A
  ## record whose `==` or `hash` is a user's, or was not probed, declines
  ## (`seUnsupportedSetCharInterop`).
  isSetRecordShapeTy(t) and setElemStdEq(t)

func setElemDeclineWhy*(elemTy: IRType): string =
  ## RFC-0016 HRV-81e. Why a `HashSet` element type is not backed, for the
  ## `seUnsupportedSetCharInterop` decline's message.
  if isSetRecordShapeTy(elemTy):
    "its `==` or `hash` is not shown to be the stdlib's structural one " &
      "(a user's `==`/`hash` on the type or a field's type, or no probe " &
      "in the caller's scope reached it)"
  elif elemTy != nil and elemTy.kind in {itTuple, itDistinct}:
    "a tuple, object or distinct element is backed only when every leaf is an " &
      "integer, bool, char, enum or float"
  elif elemTy != nil and elemTy.kind == itRef:   # RFC-0016 HRV-81i
    "a ref element is backed only in a set the program builds, when its `==` " &
      "is the built-in one (the same object) and its `hash` reads only the " &
      "address"
  else:
    "only an integer, bool, char, enum, float or string element, or a " &
      "tuple or object of the scalar ones, is backed"

func setKeyWidth*(elemTy: IRType): int =
  ## RFC-0016 HRV-81e. The bit width of a set member's key: 64 per leaf of a
  ## record element, 64 for a scalar's cell.
  if isSetAggKind(elemTy): 64 * setLeafTys(elemTy).len else: 64

func isBackedSetElemTy*(elemTy: IRType): bool =
  ## RFC-0005 S8z. The `HashSet[T]` element types `allocateSym` backs.
  ## RFC-0016 PRC-12: and a `string`, held as a string-keyed table holds its
  ## present array (`Array String Bool`, `registerSetBase`).
  ## RFC-0016 HRV-81d: and a `float32` / `float64`, held in a float `Table`
  ## key's cell (`floatKeyCell`: `-0.0` folded onto `0.0`, as `hash(x + 0.0)`
  ## and `==` make them one member; a NaN is never found, `tabKeyNaN`).
  ## RFC-0016 HRV-81e: and a tuple or object of scalar leaves whose `==` and
  ## `hash` are the stdlib's (`isSetRecordElemTy`), held at the
  ## concatenation of its leaves' cells.
  isContainerIntLeaf(elemTy) or
    (elemTy != nil and elemTy.kind in {itString, itFloat32, itFloat64}) or
    isSetRecordElemTy(elemTy)

func isSeqSetElemTy*(elemTy: IRType): bool =
  ## RFC-0016 HRV-81h. A `seq` `HashSet` element of an integer, `bool` or
  ## `string` element: system's `==` on it is equal lengths and Z3 equality
  ## of every element, so a member is held at one Z3 sequence term
  ## (`seqSetKey`) and the member array is `(Array (Seq E) Bool)`. Backed
  ## for a set the program builds (an empty one, `incl`, `excl`, `in`,
  ## `len`, `==`) of members whose length has a structural bound; a free
  ## set declines (no extractor renders a seq member), as does a member of
  ## an input's unbounded length.
  elemTy != nil and seqBackedTy(elemTy) and elemTy.seqElemTy != nil and
    elemTy.seqElemTy.kind in {itInt, itBool, itString}

func isRefSetElemTy*(elemTy: IRType): bool =
  ## RFC-0016 HRV-81i. A `ref` `HashSet` element whose `==` is system's
  ## (the address) and whose `hash` reads the address alone (`refAddrHash`,
  ## shown by the probe): two members are one exactly when they are one
  ## object, so a member is held at its heap address (the `Ref_T` term) and
  ## the member array is `(Array Ref_T Bool)`. Backed for a set the program
  ## builds; a free one declines (no extractor renders a set of objects).
  elemTy != nil and elemTy.kind == itRef and elemTy.refAddrHash

func isBuiltSetElemTy*(elemTy: IRType): bool =
  ## RFC-0016 HRV-81h. An element type of a set the program builds: a
  ## backed one (`isBackedSetElemTy`) or a seq (`isSeqSetElemTy`).
  ## RFC-0016 HRV-81i: or a ref of an identity `hash` (`isRefSetElemTy`).
  isBackedSetElemTy(elemTy) or isSeqSetElemTy(elemTy) or isRefSetElemTy(elemTy)

# ---------------------------------------------------------------------------
# RFC-0005 S8ar / S8ap / S8at: the heap's cell model, moved here from
# `runtime_heap.nim` by RFC-0005 S8bc so `isBackedSeqElemTy` (a tree seq
# element) and the heap share one predicate. Pure functions of the IRType.

func heapUnitTy*(ty: IRType): bool =
  ## RFC-0005 S8ar. A value a heap cell can hold: a scalar one Z3 term
  ## carries (`liftHeapValue`'s kinds), or a leaf-split compound value.
  ty != nil and (ty.kind in {itInt, itBool, itFloat32, itFloat64, itString,
                             itRef, itPtr} or heapCompoundTy(ty))

func heapTreeTy*(ty: IRType): bool =
  ## RFC-0005 S8ar. A by-value aggregate held as the leaves of its parts: a
  ## tuple or object (`itTuple`), an array, a `distinct` (its base's
  ## leaves; a distinct value IS its base value, every read ejects).
  ## RFC-0005 S8at: a by-value case object (`heapParts`).
  heapCompoundTy(ty) and
    ty.kind in {itTuple, itArray, itDistinct, itVariant, itMultiVariant}

func heapCompoundTy*(ty: IRType): bool =
  ## RFC-0005 S8ap. A heap value held leaf-split: a seq whose elements
  ## `allocateSeqDataRaw` backs, a `Table[string, V]` and a `HashSet[T]`
  ## `allocateSym` backs. A placeholder seq (an unbacked element type) is not
  ## -- its value is inert by construction and keeps the pre-S8ap decline.
  ##
  ## RFC-0005 S8ar: also a by-value tuple / object, array and `distinct`
  ## whose parts are all `heapUnitTy` (`heapTreeTy`). They were
  ## `seUnsupportedCompoundSortLeaf` (a tuple is not one Z3 term) and a
  ## `distinct` field was havocked. Still not a cell value, each stated:
  ## an empty object (no leaf to hold its cell), and any part that is
  ## itself not a cell value.
  ##
  ## RFC-0005 S8at: a by-value case object (`itVariant`/`itMultiVariant`)
  ## is a tree too: its discriminator, its plain fields, and every arm's
  ## fields, each a part (`heapParts`). The value is the walker's
  ## `svVariant`, which holds a slot for every arm; the discriminator says
  ## which arm a read may see (`isVariantField`'s FieldDefect fork runs on
  ## the selected value, as on any value variant). S8ar declined it (its
  ## fields depend on the discriminator).
  ##
  ## RFC-0005 S8bc: a seq of a tree element (`isTreeSeqElemTy`) too, one
  ## data array per leaf of the element; and the placeholder seq at a
  ## recursive value object's depth bound (`seRecursiveValueDepth`), held as
  ## its inert data array and its length, so the object at the last
  ## modelled level is a cell value. That placeholder's value carries its
  ## flag (a prototype rebuilds it), so a read of it declines at the read.
  ## Any other placeholder seq is still no cell value.
  if ty == nil: return false
  case ty.kind
  of itSeq:
    seqBackedTy(ty) or
      (ty.seqUnsupportedFieldReason.len > 0 and
       ty.seqUnsupportedFieldKind == seRecursiveValueDepth)
  of itTable:
    # RFC-0016 HRV-85h: and a backed `OrderedTable`, its insertion order
    # riding the two more leaves a seq element's does (`ordTabSeqCellTy`).
    (ty.tabFlavor == tfPlain and isBackedTableTy(ty.tabKeyTy, ty.tabValTy)) or
      ordTabSeqCellTy(ty)
  of itSet: isBackedSetElemTy(ty.setElemTy)
  of itTuple:
    if ty.isPlaceholder or ty.fields.len == 0: return false
    for f in ty.fields:
      if not heapUnitTy(f): return false
    true
  of itArray: ty.size > 0 and heapUnitTy(ty.elemTy)
  of itVariant, itMultiVariant:
    # RFC-0005 S8at. An axis view (`mvAxisView`) is the REF layout's
    # (ADR-0013), never a by-value cell.
    if ty.kind == itVariant and ty.vIsAxisView: return false
    for part in heapParts(ty):
      if not heapUnitTy(part.ty): return false
    true
  of itDistinct:
    # RFC-0005 S8at: a composite base too. S8ar admitted a scalar base only,
    # since a composite base had no distinct sort (`ensureDistinctSort`
    # derived inject/eject over one Z3 term of the base); it now has one
    # without them, so a distinct over a compound cell value is held as its
    # base's leaves (`heapLeafSuffixes`) and re-boxed on a read.
    let g = distinctGround(ty)
    g != nil and (g.kind in {itInt, itBool, itFloat32, itFloat64, itString} or
                  heapCompoundTy(g))
  else: false

func fieldSplitPointee*(ty: IRType): bool =
  ## RFC-0005 S8ar (the parser's `wholeObjectPointee`, moved here by RFC-0005
  ## S8bs so the walker shares it). A pointee that is an object or named
  ## tuple with fields: `p[]` reads and `p[] = v` writes it field by field,
  ## each field in its own heap (`fieldHeapKey`), the heaps `p.f` reads and
  ## writes. A placeholder (a recursive field's pointee) has no field list,
  ## and an anonymous tuple no field names: those are held whole.
  if ty == nil or ty.kind != itTuple or ty.isPlaceholder or ty.fields.len == 0:
    return false
  for fname in ty.fieldNames:
    if fname.len == 0: return false
  true

func heapPartLabel*(ty: IRType; i: int): string =
  ## RFC-0005 S8ar. The name of part `i` of a `heapTreeTy` tuple or array:
  ## a field's name, `Field<i>` for an anonymous tuple's (`fieldPairs`'
  ## spelling, which the witness reader walks), the position of an array
  ## element.
  if ty.kind == itTuple:
    (if ty.fieldNames[i].len > 0: ty.fieldNames[i] else: "Field" & $i)
  else: $i

func heapParts*(ty: IRType): seq[tuple[label: string; ty: IRType]] =
  ## RFC-0005 S8ar. The parts of a `heapTreeTy` value, in leaf order.
  ## RFC-0005 S8at: a case object's are its discriminator, its plain fields
  ## and each arm's fields, an arm field labelled `@<arm>_<field>` (`<arm>`
  ## the arm's position in `vArms`: `of a, b: f` is two arms, each with its
  ## own slot, as the walker's `svVariant` holds them). A multi-variant's
  ## are its plain fields, then per axis its discriminator and arm fields
  ## (`@<axis>_<arm>_<field>`).
  case ty.kind
  of itTuple:
    for i, f in ty.fields: result.add (heapPartLabel(ty, i), f)
  of itArray:
    for i in 0 ..< ty.size: result.add (heapPartLabel(ty, i), ty.elemTy)
  of itVariant:
    result.add (ty.vDiscName, ty.vDiscTy)
    for i, f in ty.vPlainFieldTypes: result.add (ty.vPlainFieldNames[i], f)
    for ai, arm in ty.vArms:
      for j, f in arm.fieldTypes:
        result.add ("@" & $ai & "_" & arm.fieldNames[j], f)
  of itMultiVariant:
    for i, f in ty.mvPlainFieldTypes: result.add (ty.mvPlainFieldNames[i], f)
    for xi, ax in ty.mvAxes:
      result.add (ax.discName, ax.discTy)
      for ai, arm in ax.arms:
        for j, f in arm.fieldTypes:
          result.add ("@" & $xi & "_" & $ai & "_" & arm.fieldNames[j], f)
  else: discard


func isCharAmbiguous(t: IRType): bool =
  ## RFC-0005 S8z gave this predicate's RATIONALE: `char`, `byte` and
  ## `uint8` classify to the SAME `IRType`, and `emitTyAndReader` rendered
  ## every 8-bit unsigned value `uint8` regardless -- a `HashSet[char]`
  ## witness would render `HashSet[uint8]`, which Nim does not implicitly
  ## convert back to `HashSet[char]`. RFC-0005 S8am closed the actual gap
  ## `IRType.isChar` carries exactly the provenance the renderer needed
  ## (`primTyAndReader` now picks `char`/`readChar` when it is set), so
  ## nothing is ambiguous anymore -- this predicate is kept ONLY as the
  ## still-true structural fact its name describes (used nowhere else as a
  ## witness gate; retained for the doc trail and in case a future
  ## genuinely-ambiguous shape needs the same name).
  t.kind == itInt and t.width == 8 and not t.signed and t.enumName.len == 0

proc isRenderableWitnessTy*(ty: IRType): bool
  ## RFC-0005 S8bc fwd-decl.

proc isRenderableTableTy*(keyTy, valTy: IRType): bool =
  ## Mirrors exactly the shape `emitTyAndReader`'s `itTable` arm can render:
  ## every backed shape (RFC-0005 S8z; was `Table[string, int64]`).
  ## RFC-0005 S8am: an 8-bit unsigned value (`char`/`byte`/`uint8`) is no
  ## longer excluded -- `isChar` (consulted by `emitTyAndReader`, via
  ## `primTyAndReader`) resolves what used to be ambiguous (see
  ## `isCharAmbiguous`'s own doc).
  ## RFC-0005 S8at: a container value renders through `witnessTabVal`'s
  ## seq / HashSet / Table readers: a seq of ints, floats, bools or
  ## strings (not of refs, which the heap snapshot renders), any backed
  ## HashSet, and a renderable Table.
  if not isBackedTableTy(keyTy, valTy): return false
  case valTy.kind
  of itSeq:
    not valTy.seqDeque and
    (valTy.seqElemTy.kind in {itInt, itFloat32, itFloat64, itBool, itString} or
      # RFC-0005 S8bc: a seq of a tree element (`readSeqAs`).
      (isTreeSeqElemTy(valTy.seqElemTy) and isRenderableWitnessTy(valTy)))
  of itTable: valTy.tabFlavor == tfPlain and
    isRenderableTableTy(valTy.tabKeyTy, valTy.tabValTy)
  # RFC-0016 PRC-HEAPB (W-44): the pointees of the addresses a table holds
  # are the heap's, which a table witness does not render.
  of itRef: false
  # RFC-0005 S8bz (item 2): an aggregate value, part by part.
  of itTuple, itArray, itVariant, itMultiVariant: isRenderableWitnessTy(valTy)
  else: true

proc isRenderableFlavoredParamTy*(ty: IRType): bool =
  ## RFC-0016 PRC-42d. A top-level `OrderedTable[K, V]` parameter whose
  ## entries render as a `Table`'s do (`readOrderedTableAs`). Not for a
  ## nested position (a table inside an object's field is read by
  ## `readCellField`, which has no such arm). RFC-0016 PRC-42e: a `CountTable`
  ## too (`readCountTableAs`).
  if ty.kind == itSeq and ty.seqDeque:
    # RFC-0016 PRC-42f: a `Deque[T]` of a scalar element is the deque of its
    # seq witness (`toDeque`); top level only.
    return ty.seqElemTy.kind in {itInt, itFloat32, itFloat64, itBool, itString} and
      isRenderableWitnessTy(tSeq(ty.seqElemTy))
  ## RFC-0016 114ac'': an `OrderedSet` too (`readOrderedSetAs`).
  ty.kind == itTable and ty.tabFlavor in {tfOrdered, tfCount} and
    isRenderableTableTy(ty.tabKeyTy, ty.tabValTy)

proc isRenderableSetElemTy*(elemTy: IRType): bool =
  ## Mirrors exactly the shape `emitTyAndReader`'s `itSet` arm can render:
  ## every backed element type (RFC-0005 S8z; was `HashSet[int64]`).
  ## RFC-0005 S8am: see `isRenderableTableTy`'s own note -- the 8-bit
  ## unsigned exclusion is gone. RFC-0016 PRC-12: a `string` element is
  ## modelled but not yet rendered (a witness holding one declines).
  ## RFC-0016 HRV-81d: a float element renders from its cell's IEEE bits
  ## (`witnessIntAs`). RFC-0016 HRV-81e: a backed record element renders
  ## from its leaves' cells (`readSetRecAs`).
  isContainerIntLeaf(elemTy) or
    (elemTy != nil and elemTy.kind in {itFloat32, itFloat64}) or
    isSetRecordElemTy(elemTy)

proc isRecursionPlaceholder*(ty: IRType): bool =
  ## Cluster H Step C (ADR-0022 Round-2). True iff `ty` is a
  ## recursion-truncated named-ref POINTEE PLACEHOLDER
  ## (`namedRefPlaceholder` / the inline-ref-field placeholder,
  ## `dsl_typebridge.nim`) — built to break a self-referential field's
  ## compile-time recursion, and carrying NO real field list. This is the
  ## explicit PROVENANCE check (`IRType.isPlaceholder`), replacing the old
  ## `pointee.kind == itTuple and pointee.fields.len == 0` heuristic that was
  ## duplicated at two witness-rendering sites (`symex.nim`'s
  ## `emitTyAndReader`, this module's `isRenderableWitnessTy`). That
  ## heuristic was AMBIGUOUS: a legitimately zero-field named ref type
  ## (`type Token = ref object`, no fields) also has `fields.len == 0` at its
  ## TOP-LEVEL full pointee, so a proven-non-nil `p: Token` would have
  ## mis-rendered as `nil` (an unsound witness). The explicit flag fires ONLY
  ## for a genuine recursion placeholder, never for a real (possibly
  ## zero-field) object pointee.
  ty.kind == itTuple and ty.isPlaceholder

func treeHasRefPart*(ty: IRType): bool =
  ## RFC-0005 S8bc. `ty` holds a `ref` or `ptr` at some depth (a part, an
  ## element, a table value).
  if ty == nil: return false
  case ty.kind
  of itRef, itPtr: true
  of itDistinct: treeHasRefPart(ty.distinctBase)
  of itSeq: treeHasRefPart(ty.seqElemTy)
  of itArray: treeHasRefPart(ty.elemTy)
  of itTable: treeHasRefPart(ty.tabKeyTy) or treeHasRefPart(ty.tabValTy)
  of itSet: treeHasRefPart(ty.setElemTy)
  of itTuple:
    for f in ty.fields:
      if treeHasRefPart(f): return true
    false
  of itVariant, itMultiVariant:
    for part in heapParts(ty):
      if treeHasRefPart(part.ty): return true
    false
  else: false

func treeRefPartInContainer*(ty: IRType): bool =
  ## RFC-0005 S8bl (item 4). `ty` holds a `ref` or `ptr` inside a `Table` or
  ## `HashSet` at some depth: a position a witness cannot name (the cell
  ## readers read no ref out of a table value or a set member). A ref part
  ## reached through parts, array or seq elements and distincts only is a
  ## position (`collectTreeRefPositions`).
  if ty == nil: return false
  case ty.kind
  of itDistinct: treeRefPartInContainer(ty.distinctBase)
  of itSeq: treeRefPartInContainer(ty.seqElemTy)
  of itArray: treeRefPartInContainer(ty.elemTy)
  of itTable: treeHasRefPart(ty.tabKeyTy) or treeHasRefPart(ty.tabValTy)
  of itSet: treeHasRefPart(ty.setElemTy)
  of itTuple:
    for f in ty.fields:
      if treeRefPartInContainer(f): return true
    false
  of itVariant, itMultiVariant:
    for part in heapParts(ty):
      if treeRefPartInContainer(part.ty): return true
    false
  else: false

proc isRenderableWitnessTy*(ty: IRType): bool =
  ## RFC-chapulin-hardening CR-2c (Cluster 2 — Crash-totality), nested-aggregate
  ## completeness. RECURSIVE renderability predicate over the WHOLE witness
  ## type-tree, mirroring EXACTLY the type-tree `emitTyAndReader` (`symex.nim`)
  ## walks — so the predicate and the reader can never drift. Returns true iff
  ## every leaf `emitTyAndReader` would reach is renderable (i.e. it would build
  ## a compiling witness reader without hitting one of its three
  ## `itSeq`/`itTable`/`itSet` `error()` sites).
  ##
  ## The leaf checks reuse `isRenderableSeqElemTy`/`isRenderableTableTy`/
  ## `isRenderableSetElemTy` — ONE recursive source of truth — so a nested
  ## `seq[Widget]`/`Table[string,string]`/`HashSet[string]` inside a tuple /
  ## object / array / variant / distinct / ref pointee degrades the WHOLE
  ## top-level parameter to `sxUnknown` at parameter-allocation time rather than
  ## aborting compilation at witness codegen.
  ##
  ## Each arm below corresponds to the same-kind arm of `emitTyAndReader`:
  case ty.kind
  of itBool, itInt, itString, itFloat32, itFloat64:
    true                                      ## primitive leaf readers
  of itUninterp:
    # `emitTyAndReader`'s `itUninterp` arm handles `__closure` /
    # `__unsupported:*` / `__unsupported_witness:*` placeholders (and defers a
    # raw opaque-ref to cluster E). NONE of these are the CR-2c seq/Table/Set
    # `error()` sites, so an `itUninterp` never contributes an unrenderable
    # witness leaf in THIS sense — leave its existing handling untouched.
    true
  of itDistinct:
    isRenderableWitnessTy(ty.distinctBase)    ## renders base then wraps
  of itTuple:
    # `emitTyAndReader`'s `itTuple` arm: a heuristically-"likely variant"
    # object (`fields.len > 2`, `fieldNames[0] == "kind"`) renders as
    # `default(Object)` WITHOUT recursing into its fields — so it is trivially
    # renderable regardless of field types. Mirror that exactly (do not
    # over-demote it). Otherwise it recurses into every field.
    let isLikelyVariant = ty.objectName.len > 0 and ty.fields.len > 2 and
                          ty.fieldNames.len > 0 and ty.fieldNames[0] == "kind"
    if isLikelyVariant:
      true
    else:
      var ok = true
      for fty in ty.fields:
        if not isRenderableWitnessTy(fty): ok = false; break
        # RFC-0016 K2c: a field of `UncheckedArray[T]` (a flexible array
        # member) is a value Nim does not let a tuple or `let` hold, so a
        # witness tuple with one stops the compile. The parameter declines.
        if fty.kind == itUninterp and fty.uninterpName.len >= 29 and
           fty.uninterpName[0 ..< 29] == "__unsupported:UncheckedArray[":
          ok = false; break
      ok
  of itArray:
    isRenderableWitnessTy(ty.elemTy)          ## recurses into elem type + values
  of itSeq:
    # Round-6 Bug #2: a scoped-decline placeholder seq is ALWAYS renderable
    # regardless of its (unbacked) element kind — `emitTyAndReader`'s `itSeq`
    # arm special-cases `seqUnsupportedFieldReason` to render a type-correct
    # EMPTY literal instead of reading (nonexistent) witness content, so it
    # never reaches the renderable-element-kind check below. Checked FIRST:
    # if this were routed through the ordinary `isRenderableSeqElemTy` check,
    # an unbacked element kind (the very reason this placeholder exists)
    # would demote the WHOLE parameter to `__unsupported_witness:` — a
    # different route back to Bug #2's whole-run poisoning.
    # RFC-0005 S8bx (item 2): judged on the reader `emitTyAndReader`'s
    # `itSeq` arm dispatches on (`seqWitnessReader`). A placeholder reads no
    # content, and its element TYPE is always rendered (a reader no witness
    # reaches is never emitted), so it is renderable whatever its element.
    # RFC-0016 PRC-42c: a `Deque` has private fields (a ring buffer), so its
    # witness is not rendered: a Deque parameter declines.
    if ty.seqDeque: return false
    case seqWitnessReader(ty)
    of swrPlaceholder: true
    # A `ref` element is a position, and the reader builds its pointee's
    # type: a `seq[ref P]` is renderable iff `P` is.
    of swrRef: isRenderableWitnessTy(ty.seqElemTy.refPointeeTy)
    of swrInt64, swrScalarAs, swrFixedInt, swrBool, swrString, swrFloat64,
       swrFloat32, swrDistinct: true
    of swrTree:
      # RFC-0005 S8bc (item 3): a tree element, read through `readSeqAs`
      # (`readCellField`), its type rendered by recursion. A ref or ptr
      # part is not: no position is collected for it inside a seq element.
      # RFC-0005 S8bl (item 4): a ref part reached through parts and
      # elements is a position (`collectTreeRefPositions`); one inside a
      # Table or HashSet is not.
      isRenderableWitnessTy(ty.seqElemTy) and
        not treeRefPartInContainer(ty.seqElemTy)
    of swrNone: false
  of itTable:
    # RFC-0016 PRC-42f: an OrderedTable / CountTable too (nested in a field:
    # `readOrderedTableAs`, `readCountTableAs`, and the cell arms of
    # `readCellField`).
    # RFC-0016 114ac'': an OrderedSet's witness is rendered at the top level
    # only (`isRenderableFlavoredParamTy`, `readOrderedSetAs`); nested in a
    # field no reader builds one.
    ty.tabFlavor in {tfPlain, tfOrdered, tfCount} and not ty.tabOrdSet and
      isRenderableTableTy(ty.tabKeyTy, ty.tabValTy)   ## leaf-only (no recursion)
  of itSet:
    isRenderableSetElemTy(ty.setElemTy)             ## leaf-only (no recursion)
  of itBitSet:
    bitSetDomain(ty.bsElemTy).ok                     ## RFC-0005 S8bq
  of itVariant:
    # `emitTyAndReader`'s `itVariant` arm recurses into: the discriminator,
    # every plain (shared) field, and every arm's fields (including the else
    # arm). All must be renderable.
    var ok = isRenderableWitnessTy(ty.vDiscTy)
    if ok:
      for fty in ty.vPlainFieldTypes:
        if not isRenderableWitnessTy(fty): ok = false; break
    if ok:
      for arm in ty.vArms:
        for fty in arm.fieldTypes:
          if not isRenderableWitnessTy(fty): ok = false; break
        if not ok: break
    ok
  of itMultiVariant:
    # `emitTyAndReader`'s `itMultiVariant` arm recurses into: every plain
    # field, every axis's discriminator, and every arm's fields across all axes.
    var ok = true
    for fty in ty.mvPlainFieldTypes:
      if not isRenderableWitnessTy(fty): ok = false; break
    if ok:
      for ax in ty.mvAxes:
        if not isRenderableWitnessTy(ax.discTy): ok = false; break
        for arm in ax.arms:
          for fty in arm.fieldTypes:
            if not isRenderableWitnessTy(fty): ok = false; break
          if not ok: break
        if not ok: break
    ok
  of itRef, itPtr:
    # `emitTyAndReader`'s `itRef`/`itPtr` arm: a recursive-ref FIELD placeholder
    # (empty-fielded named `itTuple` pointee) renders as `nil` WITHOUT recursing
    # — trivially renderable. Otherwise it recurses `emitTyAndReader(pointee)`.
    let pointee = if ty.kind == itRef: ty.refPointeeTy else: ty.ptrPointeeTy
    if isRecursionPlaceholder(pointee):
      true
    elif (pointee.kind == itTuple and pointee.objectName.len > 0) or
         pointee.kind in {itVariant, itMultiVariant}:
      # RFC-0005 S8ar: a named object or case object pointee is spelled by
      # its name (`refWitnessTypeNode`) and filled generically over the Nim
      # type (`resolveRef` / `readCellField`), so a container field it holds
      # is read or keeps its zero -- `witnessFidelity` says which -- and
      # never reaches a reader `error()`. It demoted the whole parameter.
      true
    else:
      isRenderableWitnessTy(pointee)

proc tVariant*(objectName, discName: string, discTy: IRType,
               arms: seq[VariantArm],
               plainFieldNames: seq[string] = @[],
               plainFieldTypes: seq[IRType] = @[],
               discTags: seq[tuple[name: string, ord: int]] = @[],
               nominalId = "";
               inheritChain: seq[string] = @[];
               ownedFieldNames: seq[string] = @[];
               ownedFieldIds: seq[string] = @[];
               layoutPragma = "";
               noCopyMem = false): IRType =
  ## Phase 11 + Phase 14 (A2). Tagged sum type — Nim variant object.
  ##
  ## `plainFieldNames`/`plainFieldTypes` carry the always-present
  ## prefix from `nnkRecCase`-bearing objects' plain `nnkIdentDefs`
  ## members — allocated ONCE and shared across all arms.
  ##
  ## `discOrdinals` is the disc enum's full ordinal domain. Required
  ## when any arm has `isElse=true` so the walker can derive the
  ## legal disc range. Empty for exhaustive-`of` variants without
  ## `else:` (the per-arm equality disjunction is then sufficient).
  IRType(kind: itVariant, vObjectName: objectName,
         vDiscName: discName, vDiscTy: discTy, vArms: arms,
         vDiscTags: discTags, vNominalId: nominalId,
         vPlainFieldNames: plainFieldNames,
         vPlainFieldTypes: plainFieldTypes,
         vInheritChain: inheritChain,                ## RFC-0005 S8bn
         vOwnedFieldNames: ownedFieldNames, vOwnedFieldIds: ownedFieldIds,
         vLayoutPragma: layoutPragma,                ## RFC-0016 PRC-07 B
         vNoCopyMem: noCopyMem)

proc hierChain*(t: IRType): seq[string] =
  ## RFC-0005 S8bn (item 8). The inheritance chain of an object type, a
  ## plain one (`inheritChain`) or a case object (`vInheritChain`); empty
  ## for anything else.
  if t == nil: return
  case t.kind
  of itTuple: t.inheritChain
  of itVariant: t.vInheritChain
  else: @[]

proc mkMultiVariant*(objectName: string,
                     axes: seq[VariantAxis],
                     plainFieldNames: seq[string] = @[],
                     plainFieldTypes: seq[IRType] = @[];
                     nominalId = "";
                     layoutPragma = "";
                     noCopyMem = false): IRType =
  ## Phase 14 (ADR-0003 D1). Constructor for multi-recCase variants.
  ## Asserts `axes.len >= 2` — single-recCase objects MUST use
  ## `tVariant` instead. The two IR kinds are intentionally disjoint
  ## (see itMultiVariant doc).
  doAssert axes.len >= 2,
    "mkMultiVariant requires axes.len >= 2; single-axis objects " &
    "must use tVariant. Got axes.len = " & $axes.len
  IRType(kind: itMultiVariant, mvObjectName: objectName,
         mvAxes: axes,
         mvPlainFieldNames: plainFieldNames,
         mvPlainFieldTypes: plainFieldTypes,
         mvNominalId: nominalId,   # RFC-0005 S8l
         mvLayoutPragma: layoutPragma,   # RFC-0016 PRC-NESTVAR-f
         mvNoCopyMem: noCopyMem)

proc isNested*(ax: VariantAxis): bool {.inline.} =
  ## RFC-0016 PRC-NESTVAR. The axis lives inside a branch of another.
  ax.parentTags.len > 0

proc hasNestedAxis*(t: IRType): bool =
  ## RFC-0016 PRC-NESTVAR. `t` is a multi-variant with a nested `case` part.
  if t == nil or t.kind != itMultiVariant: return false
  for ax in t.mvAxes:
    if ax.isNested: return true
  false

proc tagSelects*(ax: VariantAxis; tags: seq[int]; ord: int): bool =
  ## RFC-0016 PRC-NESTVAR. The discriminator value `ord` of axis `ax` is one
  ## of the arm tags `tags`: a listed ordinal, or any ordinal no explicit
  ## arm names when `tags` holds the `else` sentinel (-1).
  if ord in tags: return true
  if -1 in tags:
    for arm in ax.arms:
      if not arm.isElse and arm.tagOrdinal == ord: return false
    return true
  false

proc `==`*(a, b: IRType): bool =
  if a.isNil or b.isNil: return a.isNil and b.isNil
  if a.kind != b.kind: return false
  case a.kind
  of itBool, itString: true
  of itUninterp:
    a.uninterpName == b.uninterpName and a.uninterpRefKey == b.uninterpRefKey
  of itFloat32, itFloat64: true   ## Phase 15 F1: kind already matched; no payload
  of itDistinct:   ## Phase 15 G4: nominal name + structural base.
    a.distinctName == b.distinctName and a.distinctBase == b.distinctBase
  of itRef:  a.refPointeeTy == b.refPointeeTy   ## Phase 15 R1a
  of itPtr:  a.ptrPointeeTy == b.ptrPointeeTy   ## Phase 15 R1a
  of itInt:  a.width == b.width and a.signed == b.signed
  of itTuple:
    # N22 (round-6 review, Low): this arm also skips `nominalId` and
    # `nameIsRefAlias` — undocumented until now, unlike the `isPlaceholder`
    # skip's own explicit field-doc rationale ("`IRType.==` stays STRUCTURAL
    # and does NOT compare this field", above). Same rationale, extended:
    # neither field is a STRUCTURAL/shape property. `nominalId` is
    # symbol-identity provenance consumed ONLY by `refPointeeTypeId`
    # (runtime_heap.nim) to key the heap `Ref_T` SORT — and it exists
    # PRECISELY so that two structurally-DIFFERENT renderings of the same
    # named type (a full pointee vs. its empty-fielded recursion
    # placeholder) can still share one sort; folding it into `==` would
    # pull that identity concern back into structural equality and make two
    # otherwise-identical shapes (same `fields`/`fieldNames`/`objectName`)
    # compare unequal merely because they came from different symbol
    # instantiations. `nameIsRefAlias` is likewise a WITNESS-RENDERING
    # concern only (`emitTyAndReader`'s `new`-wrapping decision for a named
    # ref-alias object, Cluster H Step C) — not a property of the tuple's
    # own field shape. Comparing structurally-identical `IRType`s equal
    # regardless of either field matches this proc's own documented
    # contract for `isPlaceholder` and is relied upon the same way
    # (dedup/cache-key-adjacent structural comparisons that must not be
    # perturbed by non-structural provenance metadata).
    if a.fields.len != b.fields.len: return false
    if a.objectName != b.objectName: return false
    for i, f in a.fields:
      if f != b.fields[i]: return false
      if a.fieldNames[i] != b.fieldNames[i]: return false
    true
  of itArray: a.size == b.size and a.elemTy == b.elemTy
  of itSeq:   a.seqElemTy == b.seqElemTy and a.seqDeque == b.seqDeque
  of itTable: a.tabKeyTy == b.tabKeyTy and a.tabValTy == b.tabValTy and
    a.tabFlavor == b.tabFlavor and a.tabOrdSet == b.tabOrdSet
  of itSet:   a.setElemTy == b.setElemTy
  of itBitSet: a.bsElemTy == b.bsElemTy and                ## RFC-0005 S8bq
    bitSetDomain(a.bsElemTy) == bitSetDomain(b.bsElemTy)
  of itVariant:
    if a.vObjectName != b.vObjectName: return false
    if a.vDiscName != b.vDiscName: return false
    if a.vNoCopyMem != b.vNoCopyMem: return false
    if a.vDiscTy != b.vDiscTy: return false
    if a.vPlainFieldNames != b.vPlainFieldNames: return false
    if a.vPlainFieldTypes.len != b.vPlainFieldTypes.len: return false
    for j, ft in a.vPlainFieldTypes:
      if ft != b.vPlainFieldTypes[j]: return false
    if a.vArms.len != b.vArms.len: return false
    for i, arm in a.vArms:
      if arm.tagOrdinal != b.vArms[i].tagOrdinal: return false
      if arm.tagName    != b.vArms[i].tagName:    return false
      if arm.fieldNames != b.vArms[i].fieldNames: return false
      if arm.fieldTypes.len != b.vArms[i].fieldTypes.len: return false
      for j, ft in arm.fieldTypes:
        if ft != b.vArms[i].fieldTypes[j]: return false
      if arm.isElse != b.vArms[i].isElse: return false
      if arm.branchIx != b.vArms[i].branchIx: return false
    if a.vDiscTags != b.vDiscTags: return false
    true
  of itMultiVariant:
    if a.mvObjectName      != b.mvObjectName:      return false
    if a.mvNoCopyMem       != b.mvNoCopyMem:       return false
    if a.mvPlainFieldNames != b.mvPlainFieldNames: return false
    if a.mvPlainFieldTypes.len != b.mvPlainFieldTypes.len: return false
    for j, ft in a.mvPlainFieldTypes:
      if ft != b.mvPlainFieldTypes[j]: return false
    if a.mvAxes.len != b.mvAxes.len: return false
    for i, ax in a.mvAxes:
      let bx = b.mvAxes[i]
      if ax.discName     != bx.discName:     return false
      if ax.discTy       != bx.discTy:       return false
      if ax.discTags != bx.discTags: return false
      if ax.parentAxis != bx.parentAxis or ax.parentTags != bx.parentTags:
        return false   # RFC-0016 PRC-NESTVAR
      if ax.arms.len     != bx.arms.len:     return false
      for k, arm in ax.arms:
        let barm = bx.arms[k]
        if arm.tagOrdinal != barm.tagOrdinal: return false
        if arm.tagName    != barm.tagName:    return false
        if arm.branchIx   != barm.branchIx:   return false
        if arm.fieldNames != barm.fieldNames: return false
        if arm.fieldTypes.len != barm.fieldTypes.len: return false
        for j, ft in arm.fieldTypes:
          if ft != barm.fieldTypes[j]: return false
        if arm.isElse != barm.isElse: return false
    true

proc `$`*(t: IRType): string =
  if t.isNil: return "nil"
  case t.kind
  of itBool: "bool"
  of itUninterp: "uninterp[" & t.uninterpName & "]"
  of itFloat32, itFloat64:   ## RFC-0016 INT-77: a float range's bounds
    (if t.kind == itFloat32: "float32" else: "float64") &
      (if t.floatRange: "[" & $t.floatLo & ".." & $t.floatHi & "]" else: "")
  of itDistinct: "distinct " & t.distinctName & "(" & $t.distinctBase & ")"  ## G4
  of itRef: "ref " & $t.refPointeeTy    ## Phase 15 R1a
  of itPtr: "ptr " & $t.ptrPointeeTy    ## Phase 15 R1a
  of itInt:
    let prefix = if t.signed: "i" else: "u"
    prefix & $t.width &
      (if t.hasRange: "[" & $t.rangeLo & ".." & $t.rangeHi & "]" else: "")
  of itTuple:
    var s = if t.objectName.len > 0: t.objectName & "{" else: "("
    for i, f in t.fields:
      if i > 0: s.add ", "
      if t.fieldNames[i].len > 0: s.add t.fieldNames[i] & ":"
      s.add $f
    s & (if t.objectName.len > 0: "}" else: ")")
  of itArray:
    "array[" & $t.size & ", " & $t.elemTy & "]"
  of itString:
    "string"
  of itSeq:
    (if t.seqDeque: "Deque[" else: "seq[") & $t.seqElemTy & "]"
  of itTable:
    case t.tabFlavor
    of tfPlain:   "Table[" & $t.tabKeyTy & ", " & $t.tabValTy & "]"
    of tfOrdered:
      if t.tabOrdSet: "OrderedSet[" & $t.tabKeyTy & "]"
      else: "OrderedTable[" & $t.tabKeyTy & ", " & $t.tabValTy & "]"
    of tfCount:   "CountTable[" & $t.tabKeyTy & "]"
  of itSet:
    "HashSet[" & $t.setElemTy & "]"
  of itBitSet:
    "set[" & $t.bsElemTy & "]"
  of itVariant:
    var plainStr = ""
    for i, fn in t.vPlainFieldNames:
      plainStr.add fn & ": " & $t.vPlainFieldTypes[i] & "; "
    var armsStr = ""
    for i, arm in t.vArms:
      if i > 0: armsStr.add " | "
      armsStr.add arm.tagName & "("
      for j, fn in arm.fieldNames:
        if j > 0: armsStr.add ", "
        armsStr.add fn & ": " & $arm.fieldTypes[j]
      armsStr.add ")"
    t.vObjectName & "{" & plainStr & t.vDiscName & ": " & $t.vDiscTy &
      " ⇒ " & armsStr & "}"
  of itMultiVariant:
    var plainStr = ""
    for i, fn in t.mvPlainFieldNames:
      plainStr.add fn & ": " & $t.mvPlainFieldTypes[i] & "; "
    var axesStr = ""
    for i, ax in t.mvAxes:
      if i > 0: axesStr.add " × "
      var armsStr = ""
      for j, arm in ax.arms:
        if j > 0: armsStr.add " | "
        armsStr.add (if arm.isElse: "else" else: arm.tagName)
      axesStr.add ax.discName & ": " & $ax.discTy &
        (if ax.parentTags.len > 0:
           " under " & t.mvAxes[ax.parentAxis].discName & "∈" & $ax.parentTags
         else: "") & " ⇒ {" & armsStr & "}"
    t.mvObjectName & "{" & plainStr & axesStr & "}"

proc plainEnglishTypeKind*(k: IRTypeKind): string =
  ## Round-6 N12 (message-formatting boundary). Several classified-decline
  ## message builders interpolate a BARE `IRTypeKind` (`$elemTy.kind`,
  ## `$ty.tabKeyTy.kind`, etc.) rather than the structural `$IRType` above —
  ## Nim's default enum `$` renders the IDENTIFIER itself ("itTuple",
  ## "itSeq", ...), leaking internal IR vocabulary verbatim into a
  ## `SymexErrorInfo.msg` that reaches the user through `SymexResult.errors`
  ## (there is no other user-facing rendering boundary in this codebase —
  ## `.msg` IS the user-facing string). This is the SINGLE translation point
  ## every such emitting site should route through instead of interpolating
  ## `$k` directly — plain language for a user who never sees `dsl_typebridge
  ## .classifyType`'s internal type-tag names, not a machine identifier.
  ## Internal audit/log strings that never reach a `SymexResult` (comments,
  ## `checkpoint()` debug output, etc.) may keep using `$k` freely — this
  ## helper is for message TEXT specifically, not every stringification of
  ## an `IRTypeKind` in the codebase.
  case k
  of itInt: "integer"
  of itBool: "bool"
  of itString: "string"
  of itTuple: "tuple type"
  of itArray: "array type"
  of itSeq: "seq type"
  of itTable: "table type"
  of itSet: "set type"
  of itBitSet: "builtin set type"
  of itVariant: "variant type"
  of itMultiVariant: "multi-axis variant type"
  of itUninterp: "unmodeled type"
  of itFloat32: "float32"
  of itFloat64: "float64"
  of itRef: "ref type"
  of itPtr: "ptr type"
  of itDistinct: "distinct type"

type
  FieldAllocIssue* = object
    ## N39 (round-6 fix round 5). Carries the SAME classified
    ## `SymexErrorKind` + message `allocateSym` (`runtime.nim`) would have
    ## RAISED for an unclassifiable field type, computed WITHOUT calling it
    ## -- see `unallocatableFieldIssue` below.
    kind*: SymexErrorKind
    msg*: string

proc unsupportedWitnessMsg*(shape: string): string =
  ## RFC-0005 S8ar. The one statement of the witness-shape decline, shared
  ## by `allocateSym` and `unallocatableFieldIssue` (N40's parity). The
  ## pre-S8ar text listed `Table[string, int64]` and `HashSet[int64]` as the
  ## whole container fragment, three slices out of date. (S8am's `isChar`
  ## made an 8-bit unsigned element, key or value renderable.)
  "unsupported witness shape `" & shape & "`: a witness renders " &
    "scalars, strings, tuples, arrays, objects, refs and the seqs, Tables " &
    "and HashSets the model backs, but not a container whose element, key " &
    "or value is a type the model does not back"

proc tableKeyDeclineMsg*(keyTy: IRType): string =
  ## RFC-0005 S8ar. The one statement of the key-type decline.
  "Table key type not modeled: " & $keyTy & " — only a string or a " &
    "fixed-width integer, char, enum, range, bool or float key is supported " &
    "(seUnsupportedTableKeyType)"

proc tableValDeclineMsg*(valTy: IRType): string =
  ## RFC-0005 S8ar. The one statement of the value-type decline: the data
  ## array holds one term per key.
  "Table value type not modeled: " & $valTy & " — only a fixed-width " &
    "integer, char, enum, range, bool, string or float value, or a seq, " &
    "HashSet or Table of those, is supported (seUnsupportedTableValType)"

proc unallocatableFieldIssue*(t: IRType): Option[FieldAllocIssue] =
  ## N39 (round-6 fix round 5 — closing a mis-scoped safety certification in
  ## the raw-raise-in-lower CLASS), extended by N40 (round-6 fix round 6,
  ## allocateSym totality). Predicts, WITHOUT allocating anything, whether
  ## `allocateSym` (`runtime.nim`) would have DECLINED for a value of type
  ## `t` -- the `itUninterp` `__ownership:`/`__unsupported:`/
  ## `__unsupported_witness:` cases and the `itTable` (both key- and
  ## value-type mismatch) / `itSet` unsupported-shape cases. Mirrors
  ## `allocateSym`'s own recursive dispatch kind-for-kind, exactly like
  ## `allocCostOf` above (same "update both together" discipline) --
  ## recurses through every COMPOSITE kind `allocateSym` recurses through
  ## (`itDistinct`'s base, `itTuple`'s fields, `itArray`'s element,
  ## `itVariant`/`itMultiVariant`'s disc + plain fields + every arm's
  ## fields), so a field type nested arbitrarily deep under any of these
  ## (e.g. `array[3, Table[string, string]]`) is still caught, not just a
  ## bare top-level unsupported field.
  ##
  ## N40 fixed a FALSE NEGATIVE this predicate carried since N39: a
  ## non-string-key Table (`Table[int, string]` -- ordinary, unrestricted
  ## Nim syntax, reachable via `classifyType` like any other field type) was
  ## NOT flagged here even though `allocateSym`'s `itTable` arm could not
  ## back it (previously an untagged `ValueError` crash there; N40 converts
  ## that arm to the classified `seUnsupportedTableKeyType` in-band degrade
  ## -- see its own doc comment). Every OTHER arm below was re-verified
  ## against `allocateSym`'s actual dispatch this slice and confirmed to
  ## already mirror it correctly.
  ##
  ## Deliberately does NOT flag: the `itMultiVariant` axis-disc-kind
  ## `ValueError` raise (a Defect-class walker-bug sentinel -- the axis
  ## discriminator is always a BV/Int representation by construction, never
  ## a user-reachable shape -- out of the raw-raise-in-lower CLASS's own
  ## scope per N36's audit header, "Defect-class invariant raises ... are
  ## NOT in scope"); or `itSeq` (already self-guarded inside `allocateSym`'s
  ## own `itSeq` arm via `isBackedSeqElemTy`, PLUS `scopedDeclineFieldTy`'s
  ## Bug #2 scoped decline upstream at classify time) -- flagging either
  ## here would be a false positive, not a real `allocateSym` decline.
  result = none(FieldAllocIssue)
  case t.kind
  of itUninterp:
    let n = t.uninterpName
    if n.len >= 12 and n[0 ..< 12] == "__ownership:":
      result = some(FieldAllocIssue(kind: heUnsupportedOwnership,
        msg: "ownership wrapper `" & n[12 .. ^1] &
             "` is out of scope for the ref cluster (Breadth-LOW-L4)"))
    elif n.len >= 22 and n[0 ..< 22] == "__unsupported_witness:":
      # N40: message widened to match `allocateSym`'s own text verbatim (was
      # missing this suffix since N39 -- a drift this slice's "update both
      # together" pass caught and closed; the `FieldAllocIssue` doc comment's
      # own contract already claimed "the SAME ... message", which this
      # restores).
      result = some(FieldAllocIssue(kind: feUnsupportedWitnessType,
        msg: unsupportedWitnessMsg(n[22 .. ^1])))
    elif n.len >= 14 and n[0 ..< 14] == "__unsupported:":
      # N40: same message-drift fix as the witness-type arm above.
      result = some(FieldAllocIssue(kind: feUnsupportedParamType,
        msg: "unsupported parameter type `" & n[14 .. ^1] &
             "`; the supported fragment is {bool, int, int{8,16,32,64}, " &
             "uint, uint{8,16,32,64}, range[..], Natural, Positive, float, " &
             "float{32,64}, string, char, byte}"))
  of itTable:
    # N40: the false-negative this slice closes -- see this proc's own doc
    # comment above.
    if not isTableKeyTy(t.tabKeyTy):
      result = some(FieldAllocIssue(kind: seUnsupportedTableKeyType,
        msg: tableKeyDeclineMsg(t.tabKeyTy)))
    elif not isBackedTableTy(t.tabKeyTy, t.tabValTy):
      result = some(FieldAllocIssue(kind: seUnsupportedTableValType,
        msg: tableValDeclineMsg(t.tabValTy)))
  of itSet:
    if not isBackedSetElemTy(t.setElemTy):
      result = some(FieldAllocIssue(kind: seUnsupportedSetCharInterop,
        msg: "HashSet element type not modeled: " & $t.setElemTy &
             ": " & setElemDeclineWhy(t.setElemTy) &   # RFC-0016 HRV-81e
             " (seUnsupportedSetCharInterop)"))
  of itDistinct:
    result = unallocatableFieldIssue(t.distinctBase)
  of itTuple:
    for f in t.fields:
      result = unallocatableFieldIssue(f)
      if result.isSome: return result
  of itArray:
    result = unallocatableFieldIssue(t.elemTy)
  of itVariant:
    result = unallocatableFieldIssue(t.vDiscTy)
    if result.isSome: return result
    for pf in t.vPlainFieldTypes:
      result = unallocatableFieldIssue(pf)
      if result.isSome: return result
    for arm in t.vArms:
      for ft in arm.fieldTypes:
        result = unallocatableFieldIssue(ft)
        if result.isSome: return result
  of itMultiVariant:
    for pf in t.mvPlainFieldTypes:
      result = unallocatableFieldIssue(pf)
      if result.isSome: return result
    for ax in t.mvAxes:
      result = unallocatableFieldIssue(ax.discTy)
      if result.isSome: return result
      for arm in ax.arms:
        for ft in arm.fieldTypes:
          result = unallocatableFieldIssue(ft)
          if result.isSome: return result
  else:
    discard

proc mkReturn*(): IRStmt =
  IRStmt(kind: isReturn, retExpr: nil)

proc mkReturnVal*(e: IRExpr): IRStmt =
  IRStmt(kind: isReturn, retExpr: e)

func viewTrackedName*(goneName: string): string =
  ## RFC-0016 PRC-05n step 4d. The `mpairs` loop's flag, beside its gone
  ## state `goneName`: a callee given the view by a `var` formal tracked its
  ## slot, and handed the state back (`viewStateBack`).
  goneName & "#trk"

proc mkCall*(callee, retName: string, args: seq[IRExpr], retTy: IRType,
            retIntOffsetPositions: seq[int] = @[],
            guardRoots: seq[string] = @[];
            varLocs: seq[VarLoc] = @[];
            varPtrSafe: seq[int] = @[];
            viewAliases: seq[tuple[viewArg, tabArg: int; keyName, tabField, viewName: string;
                                   byAddr: bool; goneName, lenName: string]] =
              @[];
            viewTraces: seq[ViewTraceIR] = @[];
            formalPass: seq[tuple[arg: int; byAddr: bool]] = @[]): IRStmt =
  IRStmt(kind: isCall, callee: callee, cargs: args,
         retName: retName, retTy: retTy, opaque: false,
         retIntOffsetPositions: retIntOffsetPositions,
         cGuardRoots: guardRoots, cVarLocs: varLocs,
         cVarPtrSafe: varPtrSafe, cViewAliases: viewAliases,
         cViewTraces: viewTraces, cFormalPass: formalPass)

proc mkOpaqueCall*(callee, retName: string, args: seq[IRExpr], retTy: IRType,
                   scan: OpaqueScan,
                   inert = false, havoc: seq[string] = @[],
                   heapTys: seq[IRType] = @[], heapAll = false,
                   raises: seq[string] = @[], why = ""): IRStmt =
  ## RFC-0005 S8as: `havoc` is an inert call's effect summary
  ## (`IRStmt.opaqueHavoc`). RFC-0005 S8ax: `heapTys`, `heapAll` and
  ## `raises` are the rest of it (`IRStmt.opaqueHeapTys` ...).
  ## RFC-0016 ADM-IR (section 8.1): `scan` is the defect scan's answer, the
  ## proof the definedness and magic axes hand over: `opaqueDefects` (S8be)
  ## and `opaqueUndefined` (K10b) are read from it, and it is built only
  ## through an admitted row (`noteUndefined`, `noteMagicDefect`).
  IRStmt(kind: isCall, callee: callee, cargs: args,
         retName: retName, retTy: retTy, opaque: true, opaqueInert: inert,
         opaqueHavoc: havoc, opaqueHeapTys: heapTys, opaqueHeapAll: heapAll,
         opaqueRaises: raises, opaqueDefects: scan.defectNames, opaqueWhy: why,
         opaqueUndefined: scan.undefinedKinds,
         opaqueUndefinedFixed: scan.fixedUndefinedKinds,   # RFC-0016 W3-z R7
         opaqueUndefinedVia: scan.viaKeys)

proc noEntryApply*(): EntryApply = discard
  ## RFC-0016 PRC-15c. No global to set.

proc entryGlobalParamName*(irName: string): string =
  ## RFC-0016 PRC-15c. The witness position a `ref`/`ptr` global's entry value
  ## is rendered under (a parameter's name, for the heap snapshot): the IR
  ## name with every character that is no letter or digit escaped as `_xx`
  ## (so `.` and `:` of `__gl:<module>.<x>` never read as a path step).
  result = "nelliEntry_"
  for c in irName:
    if c in {'a'..'z', 'A'..'Z', '0'..'9'}: result.add c
    else:
      result.add '_'
      result.add "0123456789abcdef"[ord(c) shr 4]
      result.add "0123456789abcdef"[ord(c) and 15]

proc mkIRGlobal*(name: string, ty: IRType, isVar: bool,
                 init: IRExpr, nonNil = false;
                 routineIds = false): IRGlobal =
  ## RFC-0005 S8as. See `IRGlobal`.
  IRGlobal(name: name, ty: ty, isVar: isVar, init: init, nonNil: nonNil,
           routineIds: routineIds)

const
  routeAnyStore* = "!routeAnyStore"
    ## RFC-0005 S8cs. A row of `SymexProgram.globals`, never a variable: some store
    ## the walk does not see exists. A pointer of unknown origin may address what
    ## it writes, a global the program does not name included.
  routeReadClosed* = "+"
    ## RFC-0016 HRV-24g. A route list entry's prefix: `+name|` says every code
    ## that may read the global `name` is walked (`IRGlobal.readClosed`).
  routeAnyValue* = "!routeAnyValue"
    ## RFC-0005 S8cs. A row, as `routeAnyStore`: the store may reach what no
    ## global's row can stand for (a heap cell, a local whose address was taken,
    ## the copy a hook makes), so a read of any variable declines.

proc withGlobalCarried*(gs: seq[IRGlobal]; names: seq[string]): seq[IRGlobal] =
  ## RFC-0016 K9d-gN5a. `gs` with `IRGlobal.carried` set on each of `names`
  ## (the IR names `entryGlobals` lists), decided at macro time where the
  ## witness's fidelity is known.
  result = gs
  for g in result.mitems:
    if g.name in names: g.carried = true

proc withGlobalRoutes*(gs: seq[IRGlobal]; routes: seq[string]): seq[IRGlobal] =
  ## RFC-0005 S8cs. `gs` with `symexGlobalRoutes`' list laid over it. Each entry
  ## is `name|why`; the name `*` is every writable global, the name `!` every
  ## variable. RFC-0016 HRV-24g: an entry `+name|` (`routeReadClosed`) is a
  ## read-closed global (`IRGlobal.readClosed`), not a route.
  ## A run-time guard's `*` or `!` (code no scan listed may run) clears them all.
  result = gs
  var stores, closed: seq[string]
  var open = false
  for r in routes:
    if r.len > 0 and r[0] == routeReadClosed[0]:
      closed.add r[routeReadClosed.len ..< r.find('|')]
    else:
      stores.add r
      if r.len > 1 and r[0] in {'*', '!'} and r[1] == '|': open = true
  if not open:
    for g in result.mitems:
      if g.isVar and g.name in closed: g.readClosed = true
  for r in stores:
    let bar = r.find('|')
    let name = r[0 ..< bar]
    let why = r[bar + 1 .. ^1]
    for g in result.mitems:
      if g.isVar and g.hiddenRoute.len == 0 and (name == "*" or name == g.name):
        g.hiddenRoute = why
    if name == "!":
      result.add IRGlobal(name: routeAnyValue, ty: tInt(), hiddenRoute: why)
  if stores.len > 0:
    var r = stores[0]    # a copy: the VM aliases a let (S8ab)
    result.add IRGlobal(name: routeAnyStore, ty: tInt(),
                        hiddenRoute: r[r.find('|') + 1 .. ^1])

func irTypeRefFree*(t: IRType): bool =
  ## RFC-0005 S8as. A value of `t` reaches no heap cell: scalars, strings,
  ## and arrays, seqs, sets, tuples and objects built only from them. A
  ## location of such a type is changed only by assigning it, so rebinding
  ## its name to a fresh value models any write to it.
  if t == nil: return false
  case t.kind
  of itInt, itBool, itFloat32, itFloat64, itString: true
  of itBitSet: true   ## RFC-0016 HRV-85g (990): a builtin set is one bit-vector
  of itArray: irTypeRefFree(t.elemTy)
  of itSeq: irTypeRefFree(t.seqElemTy)
  of itSet: irTypeRefFree(t.setElemTy)
  of itDistinct: irTypeRefFree(t.distinctBase)
  of itTuple:
    if t.isPlaceholder: return false
    for f in t.fields:
      if not irTypeRefFree(f): return false
    true
  of itVariant:
    # RFC-0005 S8bz (item 3): a case object of such fields too.
    for f in t.vPlainFieldTypes:
      if not irTypeRefFree(f): return false
    for arm in t.vArms:
      for f in arm.fieldTypes:
        if not irTypeRefFree(f): return false
    true
  of itMultiVariant:
    for f in t.mvPlainFieldTypes:
      if not irTypeRefFree(f): return false
    for ax in t.mvAxes:
      for arm in ax.arms:
        for f in arm.fieldTypes:
          if not irTypeRefFree(f): return false
    true
  else: false

func noinitPlain*(t: IRType): bool =
  ## RFC-0005 S8bz (item 7). A `{.noinit.}` local of `t` is modelled as
  ## unwritten: scalars, and arrays and tuples or objects of them. A managed
  ## part (a string, a seq) is left holding garbage Nim destroys at its first
  ## assignment and dereferences at its first read, which no value of the
  ## type stands for, so it stays a decline.
  if t == nil: return false
  case t.kind
  of itInt, itBool, itFloat32, itFloat64: true
  of itArray: noinitPlain(t.elemTy)
  of itDistinct: noinitPlain(t.distinctBase)
  of itTuple:
    if t.isPlaceholder: return false
    for f in t.fields:
      if not noinitPlain(f): return false
    true
  else: false

const viewMovedPrefix* = "__viewMoved#"
  ## RFC-0016 PRC-05m. Set in a callee's env on the path where a key added to
  ## the Table of a `slot` entry (`syncAddrCells`) rehashed it, or may have
  ## (an unknown slot count): Nim's `enlarge` moved the entries and freed the
  ## store the formal still points into, so a read of the formal by name
  ## (`lower`, `iekVar`) or a write through it is undefined and declines.

const noinitReadPrefix* = "__noinit:"
  ## RFC-0005 S8bz (item 7). The initial value of the `{.noinit.}` local `c`
  ## is the read of the name `__noinit:c`, typed (`iekVar.vGlobalTy`): no
  ## statement binds it, and each evaluation is a fresh value.

proc mkVarCopy*(name: string): IRExpr =
  ## RFC-0005 S8bz (item 3). A read of a variable that only carries its value
  ## on (`iekVar.vCopy`).
  IRExpr(kind: iekVar, vname: name, vCopy: true)

proc mkVariantFieldStmt*(retName: string, recv: IRExpr, fieldName: string,
                         fieldTy: IRType, matchingTags: seq[int];
                         loc: string = ""; write: bool = false;
                         variantTy: IRType = nil): IRStmt =
  IRStmt(kind: isVariantField, vfRetName: retName, vfRecv: recv,
         vfFieldName: fieldName, vfFieldTy: fieldTy,
         vfMatchingTags: matchingTags, vfLoc: loc, vfWrite: write,
         vfVariantTy: variantTy)

func branchGroups*(arms: seq[VariantArm]): seq[seq[int]] =
  ## RFC-0005 S8f. The explicit (`of`) tag ordinals of one variant axis,
  ## grouped by source branch in branch order: `of kA, kC: … of kB: …`
  ## gives `@[@[0, 2], @[1]]`. The `else:` arm is left out -- an ordinal in
  ## no group is the else branch's. See `VariantArm.branchIx`.
  var ixs: seq[int]
  for arm in arms:
    if arm.isElse: continue
    let g = ixs.find(arm.branchIx)
    if g < 0:
      ixs.add arm.branchIx
      result.add @[arm.tagOrdinal]
    else:
      result[g].add arm.tagOrdinal

proc mkVariantReassign*(objName: string, newTag: int,
                        tagName: string;
                        branches: seq[seq[int]];
                        mode = dwmChecked;
                        variantTy: IRType = nil): IRStmt =
  IRStmt(kind: isVariantReassign, vrObjName: objName,
         vrNewTag: newTag, vrTagName: tagName, vrBranches: branches,
         vrMode: mode, vrVariantTy: variantTy)

proc mkVariantReassignSymbolic*(objName, discName: string,
                                rhs: IRExpr;
                                branches: seq[seq[int]];
                                mode = dwmChecked;
                                variantTy: IRType = nil): IRStmt =
  ## Phase 14 cycle A4a (ADR-0003 D4). Symbolic-RHS variant disc
  ## reassignment: `discName == ""` selects the only axis on a
  ## single-axis itVariant; non-empty names a specific axis on an
  ## itMultiVariant.
  IRStmt(kind: isVariantReassignSymbolic,
         vrsObjName: objName, vrsDiscName: discName, vrsRhs: rhs,
         vrsBranches: branches,
         vrsMode: mode, vrsVariantTy: variantTy)

proc mkVariantConstructSym*(resultVar: string, variantTy: IRType,
                            discExpr: IRExpr, tagSet: seq[int],
                            plainFields: seq[IRExpr], loc: string): IRStmt =
  ## Round-6 A3 (ADR-0029). Symbolic-discriminant variant CONSTRUCTION,
  ## A-normalised: the parser hoists `resultVar` fresh and emits this
  ## statement into the preamble, returning `mkVar(resultVar)` in its place.
  doAssert variantTy.kind == itVariant,
    "mkVariantConstructSym: not an itVariant: " & $variantTy.kind
  doAssert plainFields.len == variantTy.vPlainFieldNames.len,
    "mkVariantConstructSym: plain-field arity mismatch — type has " &
    $variantTy.vPlainFieldNames.len & " plain fields, got " & $plainFields.len
  IRStmt(kind: isVariantConstructSym, vcsResultVar: resultVar,
         vcsVariantTy: variantTy, vcsDiscExpr: discExpr, vcsTagSet: tagSet,
         vcsPlainFields: plainFields, vcsLoc: loc)

proc mkIndexStmt*(retName: string, arr, idx: IRExpr, elemTy: IRType,
                   loc: string = ""; lo: int64 = 0;
                   checkOnly = false; unchecked = false): IRStmt =
  IRStmt(kind: isIndex, ixRetName: retName, ixArr: arr,
         ixIdx: idx, ixElemTy: elemTy, ixLoc: loc, ixLo: lo,
         ixCheckOnly: checkOnly, ixUnchecked: unchecked)

proc mkIndexAssignStmt*(recvName: string, idx, val: IRExpr,
                         loc: string = ""; lo: int64 = 0;
                         unchecked = false;
                         entryLen: string = "";
                         elemHook = ehUnknown): IRStmt =
  ## N14: `xs[idx] = val` on a seq-typed local/param `recvName`.
  ## RFC-0005 S8z: or an array one (`lo` its first index).
  IRStmt(kind: isIndexAssign, iaRecvName: recvName, iaIdx: idx,
         iaVal: val, iaLoc: loc, iaLo: lo, iaUnchecked: unchecked,
         iaEntryLen: entryLen, iaElemHook: elemHook)

proc mkSeqPopStmt*(recvName, retName: string, loc: string = "",
                   elemTy: IRType = nil): IRStmt =
  ## N14: `retName := recvName.pop()`.
  IRStmt(kind: isSeqPop, spRecvName: recvName, spRetName: retName, spLoc: loc,
         spElemTy: elemTy)

proc mkTabKeysStmt*(retName: string, recv: IRExpr, keyTy: IRType,
                    loc: string = ""): IRStmt =
  ## RFC-0005 S8bc (item 6). `retName := the key sequence of recv`.
  IRStmt(kind: isTabKeys, tkRetName: retName, tkRecv: recv, tkKeyTy: keyTy,
         tkLoc: loc)

proc mkSetLenStmt*(retName: string, base, newLen: IRExpr, ty: IRType,
                   loc: string = ""; fresh = false;
                   uninit = false): IRStmt =
  ## RFC-0005 S8bl (item 1). `retName := setLen(base, newLen)`.
  IRStmt(kind: isSetLen, slRetName: retName, slBase: base, slLen: newLen,
         slTy: ty, slLoc: loc, slFresh: fresh, slUninit: uninit)

proc mkAssert*(cond: IRExpr): IRStmt =
  IRStmt(kind: isAssert, acond: cond)

proc mkAssume*(cond: IRExpr): IRStmt =
  ## Phase 16 SND-2 (ADR-0019): `symexAssume(cond)` — filter/prune, not
  ## assert. Mirrors `mkAssert` structurally (same `acond` field) but
  ## constructs the distinct `isAssume` IR kind.
  IRStmt(kind: isAssume, acond: cond)

proc mkBranch*(cond: IRExpr, body: IRStmt, edgeSlot = -1): IRBranch =
  IRBranch(cond: cond, body: body, edgeSlot: edgeSlot)

proc mkTargetLabel*(name: string): IRStmt =
  IRStmt(kind: isTargetLabel, tname: name)

proc mkRaise*(typeId: string, msg: IRExpr, cell: IRExpr = nil): IRStmt =
  ## Phase 15 E1. `raise newException(T, msg)` — `typeId` is the qualified
  ## exception type, `msg` the (already-parsed) message expression (may be nil).
  IRStmt(kind: isRaise, raiseTypeId: typeId, raiseMsg: msg,
         raiseIsReraise: false, raiseCell: cell)

proc mkReraise*(): IRStmt =
  ## Phase 15 E1. Bare `raise` (re-raise the in-flight exception).
  IRStmt(kind: isRaise, raiseTypeId: "", raiseMsg: nil, raiseIsReraise: true)

proc mkRaiseBound*(slot: string): IRStmt =
  ## RFC-0016 HRV-21b. `raise e` of a handler's `as e`: the exception the arm
  ## holding `slot` caught, by value (a nested handler's in-flight exception,
  ## or a `finally`'s, is another one).
  IRStmt(kind: isRaise, raiseTypeId: "", raiseMsg: nil, raiseIsReraise: false,
         raiseSlot: slot)

proc mkCrash*(typeId: string): IRStmt =
  ## RFC-0016 HRV-07g. A SIGSEGV the program reaches here: a call through a
  ## nil proc value ends the process natively (Nim 2.2.10, c and cpp, rc 139,
  ## by default, under `--panics:on`, `--nilChecks:on` and `-d:danger`), as a
  ## nil dereference does. The walk takes it as the nil-dereference crash
  ## (`crashRaise`, a `NilAccessDefect` finding no handler catches).
  IRStmt(kind: isRaise, raiseTypeId: typeId, raiseMsg: nil,
         raiseIsReraise: false, raiseCrash: true)

proc mkTry*(body: IRStmt, handlers: seq[ExceptHandler],
            finallyBlock: IRStmt = nil): IRStmt =
  ## Phase 15 E1. `try: body  except …: …  [finally: …]`. `finallyBlock` nil
  ## when absent.
  IRStmt(kind: isTry, tryBody: body, tryHandlers: handlers,
         tryFinally: finallyBlock)

proc mkDeref*(retName: string, p: IRExpr, elemTy: IRType): IRStmt =
  ## Phase 15 R1a (ADR-0010). A-normalised `let retName = p[]` for a `ref T`.
  IRStmt(kind: isDeref, dRetName: retName, dPtr: p, dElemTy: elemTy,
         dPtrFamily: false)

proc mkFieldDeref*(retName: string, p: IRExpr, fieldTy: IRType,
                   objTy: IRType, field: string,
                   ptrFamily = false): IRStmt =
  ## Phase 15 R6 (ADR-0010). A-normalised `let retName = p.field` — a FIELD read
  ## through a `ref object`/`ptr object`. The field-split heap array is keyed by
  ## `refPointeeTypeId(objTy) & "__" & field` (value sort = `fieldTy`); the
  ## `Ref_T` sort keys on the OBJECT `objTy` (so every field of the same ref
  ## shares one address).
  IRStmt(kind: isDeref, dRetName: retName, dPtr: p, dElemTy: fieldTy,
         dPtrFamily: ptrFamily, dField: field, dObjTy: objTy)

proc mkPtrDeref*(retName: string, p: IRExpr, elemTy: IRType,
                 cell = false): IRStmt =
  ## Phase 15 R1a (ADR-0010). A-normalised `let retName = p[]` for a `ptr T`
  ## (the pointer-family deref; pointer arithmetic is classified in R8).
  ## RFC-0005 S8an: `cell` marks an `addr` cell's read-back (`dCell`).
  IRStmt(kind: isDeref, dRetName: retName, dPtr: p, dElemTy: elemTy,
         dPtrFamily: true, dCell: cell)

proc mkNewT*(retName: string, refTy: IRType, addrOf = "";
             addrIdx: IRExpr = nil; addrField = ""; uninit = false;
             frame = false; frameOff = -1;
             addrVarTy: IRType = nil): IRStmt =
  ## Phase 15 R1a (ADR-0010). `let retName = new(T)` allocation binding a fresh
  ## ref. `refTy` is the allocated `itRef`/`itPtr` type.
  ## RFC-0005 S8ax: `addrOf` names a local whose address cell this is.
  ## RFC-0005 S8be: `addrIdx`, an element of it (`isNew.nAddrIdx`).
  ## RFC-0005 S8bo: `addrField`, an arm field of it (`isNew.nAddrField`).
  ## RFC-0016 PRC-07: `uninit`, a constructor's unzeroed allocation
  ## (`isNew.nUninit`).
  ## RFC-0016 INT-93: `frame`, `frameOff`, an address into a local's own
  ## frame slot at that offset (`isNew.nFrame`, `isNew.nFrameOff`).
  IRStmt(kind: isNew, nRetName: retName, nRefTy: refTy, nAddrOf: addrOf,
         nAddrIdx: addrIdx, nAddrField: addrField, nUninit: uninit,
         nFrame: frame, nFrameOff: frameOff, nAddrVarTy: addrVarTy)

proc mkDerefWrite*(p: IRExpr, value: IRExpr, elemTy: IRType,
                   ptrFamily = false, cell = false, inPlace = false): IRStmt =
  ## Phase 15 R3 (ADR-0010). `p[] = value` — a heap WRITE through a `ref T`/
  ## `ptr T` deref. Structural at R3 (walker no-ops it); the real `store` lands
  ## R4.
  ## RFC-0005 S8an: `cell` marks an `addr` cell's store (`dwCell`).
  ## RFC-0005 S8ca: `inPlace` an element's write-back (`dwInPlace`).
  IRStmt(kind: isDerefWrite, dwPtr: p, dwValue: value, dwElemTy: elemTy,
         dwPtrFamily: ptrFamily, dwCell: cell, dwInPlace: inPlace)

proc mkFieldDerefWrite*(p: IRExpr, value: IRExpr, fieldTy: IRType,
                        objTy: IRType, field: string,
                        ptrFamily = false; init = false;
                        inPlace = false): IRStmt =
  ## Phase 15 R6 (ADR-0010). `p.field = value` — a FIELD WRITE through a
  ## `ref object`/`ptr object`. Stores `value` into the per-(type,field) heap
  ## array `refPointeeTypeId(objTy) & "__" & field` at `p`'s address (only that
  ## field's array changes; an aliased read of the same field sees the write).
  ## RFC-0005 S8ca: `inPlace` an element's write-back (`dwInPlace`).
  IRStmt(kind: isDerefWrite, dwPtr: p, dwValue: value, dwElemTy: fieldTy,
         dwPtrFamily: ptrFamily, dwField: field, dwObjTy: objTy, dwInit: init,
         dwInPlace: inPlace)

proc mkUnsupported*(kind: SymexErrorKind; reason: string;
                    marker: int; halt = false;
                    hidden: seq[string] = @[]): IRStmt =
  ## RFC-0005 S1b. An `isUnsupported` node now carries the classified `kind`
  ## the walker records when a path reaches it (§2.2). Reuse the kind the
  ## site already classifies under -- a Class-A site passes its parse-time
  ## error's kind -- and `feUnsupportedStmtKind` for a statement-position
  ## Class-B decline. RFC-0005 §3.2's standing rule applies: the kind you
  ## pass asserts your site shares that kind's substitution class.
  ## RFC-0005 S8: `marker` is the site's anchor (`unMarker`). The parser
  ## never calls this directly -- `declineAtSite`/`declineMarker`
  ## (`dsl_parser.nim`) mint the id; hand-built IR passes its own.
  ## RFC-0016 INT-76: `halt` ends the reaching path (`unHalt`).
  ## RFC-0016 HRV-22: `hidden` names the `symexTarget` labels inside the
  ## statement the marker replaces (`unHidden`).
  IRStmt(kind: isUnsupported, unKind: kind, reason: reason, unMarker: marker,
         unHalt: halt, unHidden: hidden)

# ---- RFC-0005 S1b: unregistered-callee keys (§2.5 point 3) ------------------
# The parser declines three kinds of callee by NOT registering a `ProcSig`
# (an over-cap generic instantiation, `geInstantiationCapped`; a bodyless
# non-borrow proc over a `distinct` type, `geDistinctBarrier`; an unresolvable
# `getImpl`, `feUnsupportedOp`) and still emits the `mkCall`, so the walker's
# missing-callee arm degrades the reaching path. The arm used to have no kind
# in hand (it lived only in `prog.parseErrors`). The callee KEY is the anchor:
# the parser mints the unregistered key through `unregisteredCalleeKey`,
# which encodes the decline's kind, and the walker reads it back with
# `unregisteredCalleeKind` -- one kind mention at the parse site, recorded at
# the walk site. The key is never registered, so it can never shadow a real
# `ProcSig`.

const unregisteredCalleePrefix* = "__unregistered:"

proc unregisteredCalleeKey*(kind: SymexErrorKind; key: string): string =
  ## The `mkCall` callee key for a declined, never-registered callee.
  unregisteredCalleePrefix & $kind & ":" & key

proc unregisteredCalleeKind*(callee: string;
                             kind: var SymexErrorKind): bool =
  ## Reads back the decline kind `unregisteredCalleeKey` encoded. `false` for
  ## any other key (a missing callee with no parse-time decline behind it).
  ## (Plain slicing, no `strutils`: this module imports it only further down.)
  const pl = unregisteredCalleePrefix.len
  if callee.len <= pl or callee[0 ..< pl] != unregisteredCalleePrefix:
    return false
  var colon = pl
  while colon < callee.len and callee[colon] != ':': inc colon
  if colon == pl or colon >= callee.len: return false
  let name = callee[pl ..< colon]
  for k in SymexErrorKind:
    if $k == name:
      kind = k
      return true
  false

proc mkUndefined*(kind: UbKind; site: string): IRStmt =
  ## RFC-0016 PRC-07. A path that reaches this node is undefined at `site`.
  IRStmt(kind: isUndefined, udKind: kind, udSite: site)

proc mkUnsafeCast*(reason: string; marker: int): IRStmt =
  ## Phase 15 R11 (ADR-0010, RFC §R11). Construct an `isUnsafeCast` node for an
  ## unsafe pointer-materialisation RHS (`cast[ptr T]`/`addr`/`unsafeAddr`); the
  ## walker raises a classified `heUnsafeCast` (sevError) for it.
  ## RFC-0005 S8: `marker` anchors the paired parse-time `heUnsafeCast`.
  IRStmt(kind: isUnsafeCast, ucReason: reason, ucMarker: marker)

# ---- Defaults ---------------------------------------------------------------

proc defaultResourceBudget*(): ResourceBudget =
  ## CR-9(b). Defaults for all resource caps. 0 = unlimited where noted.
  ## RFC-0010: the values now live on the type, so this is `ResourceBudget()`
  ## and a partial literal carries them too. Kept as a name for one release.
  ResourceBudget()

proc defaultSymexSettings*(): SymexSettings =
  ## Phase 2 endpoint: `isOptimised` is now the default. Range-typed
  ## parameters auto-promote to Z3Int when the abstraction-soundness
  ## proof holds; everything else falls back to BV[W]. `isExact` is
  ## available as an explicit override for users who want the
  ## abstraction layer's static analysis itself off the trust chain.
  ##
  ## RFC-0010: the values now live on the type, so this is `SymexSettings()`.
  ## Kept as a name for one release rather than deprecated in the same release
  ## that already changes what every partial literal means.
  SymexSettings()

proc withSymexSettings*(f: proc(s: var SymexSettings) {.closure.},
                        base = defaultSymexSettings()): SymexSettings {.deprecated:
    "RFC-0010: a partial `SymexSettings(...)` literal now carries the defaults, " &
    "so the builder is no longer needed -- write the literal instead. Removed at " &
    "the next major.".} =
  ## Phase 15 Z3d. Builder: start from `base` (default settings) and apply the
  ## mutator `f`. `f` is first so the trailing `do` block binds to it:
  ##   let s = withSymexSettings() do (s: var SymexSettings):
  ##     s.maxFrontierSize = 1
  ## Pass an explicit base by name: `withSymexSettings(base = b) do (s): ...`.
  result = base
  f(result)

proc `+`*(a, b: ResourceBudget): ResourceBudget {.deprecated:
    "RFC-0010: partial literals now carry the defaults, so composition through " &
    "a merge is rarely what you want. This operator keys on differs-from-default, " &
    "which makes the default value itself unwritable through it. Removed at the " &
    "next major.".} =
  ## CR-9(b). Merge: each field of `b` that differs from the default
  ## overrides `a`; a field of `b` left at the default keeps `a`'s value.
  result = a
  let d = defaultResourceBudget()
  if b.queryRLimit != d.queryRLimit: result.queryRLimit = b.queryRLimit
  if b.maxSeqLen != d.maxSeqLen: result.maxSeqLen = b.maxSeqLen   ## RFC-0005 S8k
  if b.seqQueryRLimit != d.seqQueryRLimit: result.seqQueryRLimit = b.seqQueryRLimit   ## RFC-0005 S8k
  if b.queryTimeoutMs != d.queryTimeoutMs: result.queryTimeoutMs = b.queryTimeoutMs   ## RFC-0005 S8bu
  if b.walkRLimit != d.walkRLimit: result.walkRLimit = b.walkRLimit   ## RFC-0016 K7
  if b.tailWalkCappedChecks != d.tailWalkCappedChecks:   ## RFC-0016 W3-z R9
    result.tailWalkCappedChecks = b.tailWalkCappedChecks
  if b.maxFrontierSize != d.maxFrontierSize: result.maxFrontierSize = b.maxFrontierSize
  if b.maxCallDepth != d.maxCallDepth: result.maxCallDepth = b.maxCallDepth
  if b.maxRecursionDepth != d.maxRecursionDepth: result.maxRecursionDepth = b.maxRecursionDepth   ## RFC-0005 S8ax
  if b.maxLoopUnwind != d.maxLoopUnwind: result.maxLoopUnwind = b.maxLoopUnwind
  if b.maxHeapDepth != d.maxHeapDepth: result.maxHeapDepth = b.maxHeapDepth
  if b.maxFreshnessAssertions != d.maxFreshnessAssertions:
    result.maxFreshnessAssertions = b.maxFreshnessAssertions
  if b.maxClosureInlineCount != d.maxClosureInlineCount:
    result.maxClosureInlineCount = b.maxClosureInlineCount
  if b.maxInstantiationsPerProc != d.maxInstantiationsPerProc:
    result.maxInstantiationsPerProc = b.maxInstantiationsPerProc
  if b.maxSplitParts != d.maxSplitParts: result.maxSplitParts = b.maxSplitParts
  if b.seqInlineThreshold != d.seqInlineThreshold:   ## Phase 15 C4
    result.seqInlineThreshold = b.seqInlineThreshold
  if b.maxVariantConstructorForks != d.maxVariantConstructorForks:  ## Round-6 A3
    result.maxVariantConstructorForks = b.maxVariantConstructorForks
  if b.maxVariantConstructorFieldAllocs != d.maxVariantConstructorFieldAllocs:  ## N9
    result.maxVariantConstructorFieldAllocs = b.maxVariantConstructorFieldAllocs

proc `+`*(a, b: SymexSettings): SymexSettings {.deprecated:
    "RFC-0010: partial literals now carry the defaults, so composition through " &
    "a merge is rarely what you want. This operator keys on differs-from-default, " &
    "which makes the default value itself unwritable through it. Removed at the " &
    "next major.".} =
  ## Phase 15 Z3d. Merge: each field of `b` that differs from the default
  ## overrides `a`; a field of `b` left at the default keeps `a`'s value.
  ## Lets per-cluster overrides compose.
  result = a
  let d = defaultSymexSettings()
  if b.integerSemantics != d.integerSemantics: result.integerSemantics = b.integerSemantics
  {.push warning[Deprecated]: off.}
  result.budget = a.budget + b.budget   # its own deprecated sibling
  {.pop.}
  if b.acceptUnknownAsCovered != d.acceptUnknownAsCovered:
    result.acceptUnknownAsCovered = b.acceptUnknownAsCovered
  if b.defectExclusions != d.defectExclusions: result.defectExclusions = b.defectExclusions
  if b.inlinePolicy != d.inlinePolicy: result.inlinePolicy = b.inlinePolicy
  if b.replay != d.replay: result.replay = b.replay   ## RFC-0005 S10
  if b.replayTimeoutMs != d.replayTimeoutMs:   ## RFC-0005 S8be
    result.replayTimeoutMs = b.replayTimeoutMs
  if b.replayConcurrency != d.replayConcurrency:   ## RFC-0016 INT-32
    result.replayConcurrency = b.replayConcurrency
  if b.wholeRunDefinedness != d.wholeRunDefinedness:   ## RFC-0016 K10b
    result.wholeRunDefinedness = b.wholeRunDefinedness

proc validateSymexSettings*(s: SymexSettings): seq[string] =
  ## Phase 15 C4 / R16-1. Returns a list of human-readable warnings about
  ## settings that are coherent-but-suspicious (NOT errors — the run proceeds).
  ## Warnings:
  ##   (a) `seqInlineThreshold` is only meaningful under `ipHybrid`
  ##       (ADR-0009); a non-default value paired with
  ##       `ipAlwaysInline`/`ipAlwaysAxiomatize` is silently ignored.
  ##   (d) RFC-0010 B4 round 2: `budget.maxCallDepth == 0` does NOT mean
  ##       unlimited (unlike most `ResourceBudget` fields) — it exhausts the
  ##       call-depth budget on the very first call. A caller who wrote `0`
  ##       expecting the general "0 = unlimited" convention should write an
  ##       explicit large bound instead.
  ##   (e) Same shape as (d), for symmetry: `budget.maxLoopUnwind == 0` is
  ##       the ONE other field the same false convention would mislead —
  ##       it exhausts after zero loop iterations rather than meaning
  ##       unlimited.
  result = @[]
  let d = defaultSymexSettings()
  if s.budget.seqInlineThreshold != d.budget.seqInlineThreshold and
     s.inlinePolicy != ipHybrid:
    result.add "seqInlineThreshold (" & $s.budget.seqInlineThreshold &
      ") is set but inlinePolicy is " & $s.inlinePolicy &
      " (not ipHybrid); the threshold is ignored under this policy."
  # RFC-0010 B4 round 2 (d): maxCallDepth == 0 exhausts immediately rather
  # than meaning unlimited -- a native-stack SIGSEGV was the alternative
  # (see ResourceBudget's umbrella doc comment above), so this field keeps
  # its "0 exhausts" contract permanently, but a caller relying on the
  # general convention needs to be told loudly.
  if s.budget.maxCallDepth == 0:
    result.add "budget.maxCallDepth is 0: unlike most ResourceBudget " &
      "fields, this does NOT mean unlimited -- it exhausts the call-depth " &
      "budget on the very first call (an unlimited cap would let ordinary " &
      "recursion exhaust the native stack). Write an explicit bound sized " &
      "to the SUT's real max call depth instead -- do not assume a " &
      "large-looking round number is automatically safe, since this cap " &
      "bounds NATIVE recursion depth."
  # RFC-0010 B4 round 2 (e): maxLoopUnwind == 0 is the pre-existing sibling
  # exception (never guarded, per this type's umbrella comment) -- warn for
  # the same reason, so both non-unlimited-0 fields are equally visible.
  if s.budget.maxLoopUnwind == 0:
    result.add "budget.maxLoopUnwind is 0: unlike most ResourceBudget " &
      "fields, this does NOT mean unlimited -- it exhausts after zero loop " &
      "iterations (an unlimited cap cannot terminate for an ordinary while " &
      "loop). Write an explicit bound instead, e.g. maxLoopUnwind: 5."

proc tLabel*(name: string): SymexTarget =
  SymexTarget(kind: stkLabel, label: name)

proc tAssertionViolation*(): SymexTarget =
  SymexTarget(kind: stkAssertionViolation)

proc tIndexError*(): SymexTarget =
  SymexTarget(kind: stkIndexError)

proc tFieldDefect*(): SymexTarget =
  ## Phase 11 cycle 5. Symex searches for an input that drives a
  ## variant arm-field access while the discriminator's value is
  ## outside the field's arm set — i.e. an input the SUT would
  ## answer with a `FieldDefect` at runtime.
  SymexTarget(kind: stkFieldDefect)

proc tRaisedExn*(typeFilter: string = ""): SymexTarget =
  ## Phase 15 E2a. Symex searches for an input on which the SUT raises an
  ## exception. `typeFilter` (empty = any) restricts the search to a specific
  ## raised type. STRUCTURAL in E2a (real path-constrained search lands E2b).
  SymexTarget(kind: stkRaisedExn, typeFilter: typeFilter)

proc tNilAccess*(): SymexTarget =
  ## Phase 15 R5 (Cluster R, ADR-0010). Symex searches for an input on which the
  ## SUT dereferences a possibly-nil ref/ptr (`p[]` read or write) while `p` is
  ## nil — the NilAccessDefect. The walker forks every deref of a SYMBOLIC ref
  ## into a nil path (`p == nil`, the defect — `sxRaised("NilAccessDefect")`
  ## conceptually) and a non-nil path (`p != nil`, continues normally). Under
  ## this target the nil path's witness (`p == nil`) surfaces as a finding; under
  ## any other target the nil path terminates silently and only the non-nil
  ## continuation is searched. A freshly `new`-allocated (provably non-nil) ref
  ## is short-circuited — its nil fork is UNSAT by construction and skipped.
  SymexTarget(kind: stkNilAccess)

const allUbKinds* = {low(UbKind) .. high(UbKind)} - {UbKind(ubTailUnverified)}
  ## RFC-0016 K10a-target. `tUndefined`'s default: every kind a walk can HIT.
  ## W3-z R1: not `ubTailUnverified`, which only the whole-run gate sets on a
  ## verdict (`errorkind.nim`: never a halt, never a `tUndefined` hit).

const maxUndefinedFindings* = 8
  ## RFC-0016 K10a-target. The most `UndefinedFinding`s one run solves under a
  ## target that is not `tUndefined`: each costs one solve, and the list is
  ## best-effort (the halt itself is recorded whatever the cap).

proc tUndefined*(kinds: set[UbKind] = allUbKinds): SymexTarget =
  ## RFC-0016 K10a-target (section 9.1 item 5). Symex searches for an input on
  ## which the SUT reaches undefined behaviour of one of `kinds`. `sxSat`
  ## carries the witness; `sxUnsat` means none of the LISTED kinds is
  ## reachable, never "no undefined behaviour". The witness is never run in
  ## the host (`hostRunnable`) and replay does not run it (`replayInScope`).
  ## `ubTailUnverified` is refused: it labels a verdict the whole-run gate
  ## could not complete, so no walk reaches it, and a search for it would be a
  ## trusted `sxUnsat` for the wrong reason (W3-z R1). A static call is a
  ## compile error.
  doAssert UbKind(ubTailUnverified) notin kinds,
    "tUndefined: ubTailUnverified is not a reachable kind (it marks a " &
    "verdict the whole-run gate could not complete); omit it"
  SymexTarget(kind: stkUndefined, ubKinds: kinds)

proc optimisedSymexSettings*(): SymexSettings {.deprecated:
    "RFC-0010: byte-identical to defaultSymexSettings() since isOptimised " &
    "became the default at the Phase-2 endpoint. Use SymexSettings(). Removed " &
    "at the next major.".} =
  ## Convenience: settings with `integerSemantics: isOptimised`.
  ##
  ## RFC-0010 C3a: the parenthetical here used to say the flip was still
  ## pending -- "`defaultSymexSettings()` will flip to optimised at the end of
  ## Phase 2". It flipped. This has been byte-identical to
  ## `defaultSymexSettings()`, and now to `SymexSettings()`, ever since, and
  ## the stale comment was the only thing suggesting otherwise.
  ## `looseSymexSettingsPreset` (below) is the genuine non-default preset.
  result = defaultSymexSettings()
  result.integerSemantics = isOptimised

const looseSymexSettingsPreset* = SymexSettings(integerSemantics: isLoose)
  ## Settings with `integerSemantics: isLoose` (UNSOUND — research/
  ## educational only; see ADR-0001).
  ##
  ## RFC-0010 §5's preset-as-const idiom (`README.md:50-57`): this is a
  ## genuine non-default preset (unlike `optimisedSymexSettings`, it is
  ## NOT byte-identical to `SymexSettings()`), so it cannot just be
  ## replaced by the bare default literal -- but a library-shipped preset
  ## still belongs in a `const`, not a second construction path through a
  ## proc, which is what the now-deprecated `looseSymexSettings()` was.

proc looseSymexSettings*(): SymexSettings {.deprecated:
    "RFC-0010: a proc-returning preset is a second construction path " &
    "beside the literal -- use the const looseSymexSettingsPreset instead. " &
    "Removed at the next major.".} =
  ## Deprecated alias for `looseSymexSettingsPreset`. Kept (not deleted) so
  ## existing callers keep compiling across the 0.8.0 release per RFC-0010's
  ## no-downstream-break policy.
  looseSymexSettingsPreset

# ---- Rendering --------------------------------------------------------------
#
# Canonical S-expression form for the IR. Used by Layer-1 isolation
# tests (per ADR-0002) to assert on the parser's output without going
# through the runtime — the renderer is the test-side oracle.

import std/sequtils
import std/strutils

const globalEnvPrefix* = "__gl:"
  ## RFC-0005 S8an. The IR name of a module-level variable starts with this
  ## (`__gl:<module>.<name>`, minted by `scoped_names.strVal`). A local's
  ## name never does (Nim identifiers cannot contain `:`), so a callee's own
  ## `x` is never confused with the module's `x`, and the walker tells a
  ## global from a local by its name alone: it threads every global binding
  ## through each walked call (`isCall`).

func isGlobalEnvName*(name: string): bool =
  ## RFC-0005 S8an. True when the IR name `name` is a module-level variable.
  name.len > globalEnvPrefix.len and name.startsWith(globalEnvPrefix)

func capCellName*(frame: int; local: string): string =
  ## RFC-0005 S8ax. The env cell of the local `local` of frame `frame` that
  ## a closure captures by reference: a global's name (`__gl:`), so every
  ## call threads it as it threads a global, under no module (`@cap<frame>`
  ## is not a Nim identifier). `displayName` gives back `local`.
  globalEnvPrefix & "@cap" & $frame & "." & local

func capAddrName*(cell: string): string =
  ## RFC-0005 S8ca. Beside the env cell `cell` (`capCellName`) of a
  ## by-reference capture whose variable's address is taken: the pointer to
  ## the variable's address cell, threaded as the env cell is, so a closure
  ## applied in any frame binds the capture to that cell
  ## (`applyClosureGround`).
  cell & "#addr"

func capBoundName*(cell: string): string =
  ## RFC-0005 S8ca. Set on the calling path when a closure body ran with
  ## the capture of `cell` bound to its address cell: the body kept the
  ## two equal, so the frame owning the variable reads the cell's value
  ## (`syncAddrCells`).
  cell & "#bound"

func capVarBound*(cell: string): string =
  ## RFC-0016 HRV-79c. Set on a call's survivors when the callee kept a
  ## `var` formal in the env cell `cell` of the calling frame's capture
  ## (`walkCallArm`); spent by the next reconcile (`reconcileCells`). Not a
  ## `__gl:` name, so no call threads it.
  "__capvar#" & cell

func isModuleGlobalEnvName*(name: string): bool =
  ## RFC-0016 S8ch. A module-level variable's IR name (`isGlobalEnvName`),
  ## not a capture's env cell (`capCellName`, `__gl:@cap`) nor a name derived
  ## from one (`#` is in no Nim identifier: `capAddrName`, `addrCellName`).
  isGlobalEnvName(name) and not name.startsWith(globalEnvPrefix & "@") and
    '#' notin name

func addrCellName*(local: string): string =
  ## RFC-0005 S8ax. The env name of the address cell of the variable
  ## `local` (`addr local`): frame local (no `__gl:` prefix), never a Nim
  ## identifier.
  ## RFC-0016 S8ch: a module-level variable's cell is a global's name
  ## (`<global>#addr`, as `capAddrName` is beside a capture's cell), so every
  ## call threads it as it threads the variable: there is one cell per
  ## global for the whole walk, whichever frame took the address first.
  if isModuleGlobalEnvName(local): local & "#addr"
  else: "__addr." & local

func displayName*(name: string): string =
  ## RFC-0005 S8an. The source spelling of an IR name, for messages: a
  ## global's `__gl:<module>.` prefix is dropped.
  if isGlobalEnvName(name):
    let dot = name.rfind('.')
    if dot >= 0: return name[dot + 1 .. ^1]
  name

func displayNames*(names: seq[string]): seq[string] =
  ## RFC-0005 S8an. `displayName` of each.
  for n in names: result.add displayName(n)

proc render*(e: IRExpr): string =
  if e == nil: return "nil"
  case e.kind
  of iekIntLit:  $e.ival
  of iekFloatLit: $e.fval
  of iekConvIntToFloat: "float(" & render(e.convOperand) & ")"
  of iekConvFloatToInt: "int(" & render(e.convOperand) & ")"
  of iekConvIntWidth:
    if e.ciwHasRange:   # RFC-0005 S8i
      "range[" & $e.ciwLo & ".." & $e.ciwHi & "](" & render(e.ciwOperand) & ")"
    else:
      "widen" & $e.ciwTgtWidth & "(" & render(e.ciwOperand) & ")"
  of iekConvFloatRange:
    "range[" & $e.cfrLo & ".." & $e.cfrHi & "](" & render(e.cfrOperand) & ")"
  of iekConvIntReinterpret:
    "reinterpret" & (if e.cirTgtSigned: "signed" else: "unsigned") &
      $e.cirWidth & "(" & render(e.cirOperand) & ")"
  of iekMathCall:
    var parts: seq[string]
    for a in e.mathArgs: parts.add render(a)
    e.mathOp & "(" & parts.join(", ") & ")"
  of iekBoolLit: $e.bval
  of iekVar:     e.vname
  of iekBinop:   "(" & $e.bop & " " & render(e.lhs) & " " & render(e.rhs) & ")"
  of iekUnop:    "(" & $e.uop & " " & render(e.operand) & ")"
  of iekBorrowOp:  ## Phase 15 G5
    "(borrow:" & (if e.borrowDistinctTy == nil: ""
                  else: e.borrowDistinctTy.distinctName) & " " & $e.borrowOp &
      (if e.borrowUnsigned > 0: "%u" & $e.borrowUnsigned else: "") & " " &
      render(e.borrowLhs) & " " & render(e.borrowRhs) & ")"
  of iekField:
    let suffix = if e.fieldName.len > 0: "." & e.fieldName else: "[" & $e.fieldIx & "]"
    render(e.obj) & suffix
  of iekIndex:   render(e.arr) & "[" & render(e.idx) & "]"
  of iekSeqSlice:
    render(e.ssBase) & "[" & render(e.ssLo) & ".." & render(e.ssHi) & "]"
  of iekSeqSplice:
    "splice(" & render(e.spBase) & ", " & render(e.spAt) & ", " &
      render(e.spPart) & ")"
  of iekSeqConcat:
    "(" & render(e.scLeft) & " & " & render(e.scRight) & ")"
  of iekArrayLit:
    var inner = ""
    for i, c in e.lelems:
      if i > 0: inner.add ","
      inner.add render(c)
    "[" & inner & "]"
  of iekTupleLit:
    var inner = ""
    for i, c in e.telems:
      if i > 0: inner.add ","
      inner.add render(c)
    "(" & inner & ")"
  of iekVariantLit:
    var inner = "@" & e.vlTagName
    if e.vlDiscExpr != nil:   # RFC-0016 HRV-07e
      inner.add "?" & render(e.vlDiscExpr) & "{" & e.vlTagSet.join(",") & "}"
    for c in e.vlArmFields:
      inner.add "," & render(c)
    for c in e.vlPlainFields:
      inner.add "," & render(c)
    "Vr(" & inner & ")"
  of iekMultiVariantLit:
    var inner = ""
    for ai, t in e.mvlAxisTags:
      if ai > 0: inner.add ";"
      if ai < e.mvlAxisDiscs.len and e.mvlAxisDiscs[ai] != nil:
        inner.add "@?" & render(e.mvlAxisDiscs[ai])
      else:
        inner.add "@" & $t
      for c in e.mvlAxisFields[ai]: inner.add "," & render(c)
    for c in e.mvlPlainFields: inner.add "," & render(c)
    "MVr(" & inner & ")"
  of iekVariantFieldSet:
    var tags = ""
    for t in e.vfsTags: tags.add "@" & $t
    "VFs(" & render(e.vfsRecv) & "." & e.vfsFieldName & tags & ":=" &
      render(e.vfsVal) & ")"
  of iekSeqLen:
    render(e.lenObj) & ".len"
  of iekStrLit:
    "\"" & e.sval & "\""
  of iekContains:
    render(e.key) & " in " & render(e.container)
  of iekSeqAdd:    render(e.mutRecv) & ".add(" & render(e.mutArg) & ")"
  of iekSeqDel:
    render(e.delSeq) & (if e.delShift: ".delete(" else: ".del(") &
      render(e.delIdx) & ")"
  of iekSeqInsert: render(e.insSeq) &
                   (if e.insGrow: ".insertGrow(" else: ".insert(") &
                   render(e.insVal) &
                   "," & render(e.insIdx) & ")"
  of iekSeqPop:    render(e.popSeq) & ".pop()"
  of iekTableSet:  render(e.tabRecv) & "[" & render(e.tabKey) & "]:=" &
                   render(e.tabVal)
  of iekTableDel:  render(e.mutRecv) & ".del(" & render(e.mutArg) & ")"
  of iekTabRemovedSince:
    (if e.trHeld: "slotHeld(" elif e.trMoved: "movedSince("
     else: "removedSince(") & render(e.trCur) &
      ", " & render(e.trBase) & ")"
  of iekSetIncl:   render(e.mutRecv) & ".incl(" & render(e.mutArg) & ")"
  of iekSetExcl:   render(e.mutRecv) & ".excl(" & render(e.mutArg) & ")"
  of StrOpKinds:
    var parts: seq[string]
    for a in e.strArgs: parts.add render(a)
    "str." & e.strOp & "(" & parts.join(", ") & ")"
  of iekGetCurrentExn:    "getCurrentException()"
  of iekGetCurrentExnMsg: "getCurrentExceptionMsg()"
  of iekGetCurrentExnCell: "getCurrentExnCell()"
  of iekInFlightExnOf:
    (if e.exnOfSlot.len > 0: "(@" & e.exnOfSlot & (if e.exnOfExact: " is " else: " of ") & e.exnOfTy & ")"
     else: "(getCurrentException() of " & e.exnOfTy & ")")
  of iekLambda:           ## Phase 15 C1
    var ps: seq[string]
    for p in e.lambdaParams: ps.add p.name
    "lambda@" & $e.lambdaSite.siteHash & "/" & $e.lambdaSite.declOrder &
      "(" & ps.join(",") & ")[caps:" & e.lambdaCaptures.join(",") & "]" &
      (if e.lambdaMutCaptures.len > 0:           ## RFC-0005 S9
         "[byref:" & e.lambdaMutCaptures.join(",") & "]"
       else: "")
  of iekClosureCall:      ## Phase 15 C1
    var asr: seq[string]
    for a in e.ccArgs: asr.add render(a)
    e.ccCallee & "@(" & asr.join(",") & ")" &
      (if e.ccAlias.len > 0: "[alias:" & $e.ccAlias & "]"   ## RFC-0005 S8bh
       else: "")
  of iekSeqLit:           ## Phase 15 C4
    var es: seq[string]
    for c in e.seqLitElems: es.add render(c)
    "@[" & es.join(",") & "]"
  of iekHofCall:          ## Phase 15 C4
    let initPart = if e.hofInit != nil: "," & render(e.hofInit) else: ""
    render(e.hofSeq) & "." & e.hofOp & "(" &
      (if e.hofClosure != nil: render(e.hofClosure) else: "") &
      initPart & ")"
  of iekNil:              ## Phase 15 R5
    "nil"
  of iekZeroValue:        ## RFC-0005 S8u
    "default(" & $e.zvTy & ")" &
      (if e.zvCap != 0: "{slots " & $e.zvCap & "}" else: "") &
      (if e.zvCapVar.len > 0: "{size " & e.zvCapVar & "}" else: "")
  of iekSeqNew:           ## RFC-0005 S8bi
    (if e.snOfCap: "newSeqOfCap" elif e.snZeroed: "newSeq"
     else: "newSeqUninit") & "[" & $e.snElemTy & "](" & render(e.snArg) & ")"
  of iekPtrCast:          ## RFC-0016 INT-83
    "cast[" & $e.pcTy & "](" & render(e.pcArg) & ")"
  of iekBitSet:           ## RFC-0005 S8bq
    var es: seq[string]
    for a in e.bsArgs: es.add render(a)
    case e.bsOp
    of bsoLit:
      var parts: seq[string]
      var i = 0
      while i + 1 < es.len:
        parts.add(if es[i] == es[i + 1]: es[i] else: es[i] & ".." & es[i + 1])
        i += 2
      "{" & parts.join(",") & "}"
    of bsoContains: "contains(" & es.join(",") & ")"
    of bsoIncl: "incl(" & es.join(",") & ")"
    of bsoExcl: "excl(" & es.join(",") & ")"
    of bsoUnion: "(" & es.join(" + ") & ")"
    of bsoDiff: "(" & es.join(" - ") & ")"
    of bsoInter: "(" & es.join(" * ") & ")"
    of bsoLe: "(" & es.join(" <= ") & ")"
    of bsoLt: "(" & es.join(" < ") & ")"
    of bsoEq: "(" & es.join(" == ") & ")"
    of bsoCard: "card(" & es.join(",") & ")"

proc render*(s: IRStmt): string =
  if s == nil: return "nil"
  case s.kind
  of isBlock:
    (if s.blkLabel.len > 0: s.blkLabel & ":" else: "") &
      (if s.blkArith.claims: s.blkArith.keyText else: "") &
      (if s.blkScoped: "@on" & $s.blkOn else: "") &
      "{" & s.stmts.mapIt(render(it)).join(";") & "}"
  of isIf:
    var arms = ""
    for br in s.branches:
      arms.add "[" & render(br.cond) & "=>" & render(br.body) & "]"
    if s.elseBody != nil:
      arms.add "[else=>" & render(s.elseBody) & "]"
    (if s.ifJoin: "ifj(" elif s.ifValue: "ifv(" else: "if(") & arms & ")"   ## RFC-0005 S8w
  of isLet:
    (if s.lIsVarCopy: "var(" else: "let(") & s.lname & ":" & $s.lty & "=" &
      render(s.lvalue) & ")"
  of isAssign:
    s.aname & ":=" & render(s.avalue)
  of isWhile:
    "while(" & render(s.wcond) & "){" & render(s.wbody) & "}"
  of isBreak:    (if s.brkLabel.len > 0: "break " & s.brkLabel else: "break")
  of isContinue: "continue"
  of isReturn:
    if s.retExpr == nil: "return"
    else: "return(" & render(s.retExpr) & ")"
  of isAssert:       "assert(" & render(s.acond) & ")"
  of isAssume:       "assume(" & render(s.acond) & ")"
  of isCall:
    var argstr = ""
    for i, a in s.cargs:
      if i > 0: argstr.add ","
      argstr.add render(a)
    let lhs = if s.retName.len > 0: s.retName & ":=" else: ""
    "call(" & lhs & s.callee & "(" & argstr & "))"
  of isIndex:
    # RFC-0005 S8z: a nonzero first index renders (`@lo`).
    "index(" & s.ixRetName & ":=" & render(s.ixArr) & "[" & render(s.ixIdx) &
      (if s.ixLo != 0: "@" & $s.ixLo else: "") & "])"
  of isIndexAssign:
    "indexAssign(" & s.iaRecvName & "[" & render(s.iaIdx) &
      (if s.iaLo != 0: "@" & $s.iaLo else: "") & "]:=" &
      render(s.iaVal) & ")"
  of isSeqPop:
    "seqPop(" & s.spRetName & ":=" & s.spRecvName & ".pop())"
  of isTabKeys:
    "tabKeys(" & s.tkRetName & ":=" & render(s.tkRecv) & ")"
  of isSetLen:
    "setLen(" & s.slRetName & ":=" & render(s.slBase) & "," &
      render(s.slLen) & ")"
  of isVariantField:
    "vfield(" & s.vfRetName & ":=" & render(s.vfRecv) & "." &
      s.vfFieldName & ")"
  of isVariantReassign:
    "vreassign(" & s.vrObjName & ".kind:=" & s.vrTagName &
      ")"
  of isVariantReassignSymbolic:
    "vreassignSym(" & s.vrsObjName & "." &
      (if s.vrsDiscName.len == 0: "kind" else: s.vrsDiscName) &
      ":=" & render(s.vrsRhs) & ")"
  of isVariantConstructSym:
    var tags = ""
    for t in s.vcsTagSet: tags.add $t & ","
    var plains = ""
    for c in s.vcsPlainFields: plains.add render(c) & ","
    "vconstructSym(" & s.vcsResultVar & ":=disc(" & render(s.vcsDiscExpr) &
      ")@[" & tags & "];plain=[" & plains & "])"
  of isTargetLabel:  "target(" & s.tname & ")"
  of isRaise:
    if s.raiseCrash: "crash(" & s.raiseTypeId & ")"
    elif s.raiseIsReraise: "raise()"
    elif s.raiseSlot.len > 0: "raise(@" & s.raiseSlot & ")"
    elif s.raiseMsg == nil: "raise(" & s.raiseTypeId & ")"
    else: "raise(" & s.raiseTypeId & "," & render(s.raiseMsg) & ")" &
      (if s.raiseCell != nil: "@" & render(s.raiseCell) else: "")
  of isTry:
    var hs = ""
    for h in s.tryHandlers:
      hs.add "[" & h.typeIds.join("|") &
        (if h.bindSlot.len > 0: " as @" & h.bindSlot else: "") & "=>" &
        render(h.body) & "]"
    let fin = if s.tryFinally != nil:
                "[finally=>" & render(s.tryFinally) & "]"
              else: ""
    "try{" & render(s.tryBody) & "}except" & hs & fin
  of isDeref:
    let fam = if s.dPtrFamily: "ptr" else: "ref"
    let fld = if s.dField.len > 0: "." & s.dField else: ""
    s.dRetName & "=deref<" & fam & ">(" & render(s.dPtr) & ")" & fld & ":" &
      $s.dElemTy
  of isNew:
    s.nRetName & "=new(" & $s.nRefTy & ")" &
      (if s.nAddrOf.len > 0: "@" & s.nAddrOf else: "") &   # RFC-0005 S8ax
      (if s.nAddrIdx != nil: "[" & render(s.nAddrIdx) & "]" else: "") &   # S8be
      (if s.nAddrField.len > 0: "." & s.nAddrField else: "") &   # RFC-0005 S8bo
      (if s.nUninit: " uninit" else: "") &   # RFC-0016 PRC-07
      (if s.nFrame: " frame+" & $s.nFrameOff else: "")   # RFC-0016 INT-93
  of isDerefWrite:
    let fam = if s.dwPtrFamily: "ptr" else: "ref"
    let fld = if s.dwField.len > 0: "." & s.dwField else: ""
    "deref<" & fam & ">(" & render(s.dwPtr) & ")" & fld & ":" & $s.dwElemTy &
      (if s.dwInit: "=init " else: "=") & render(s.dwValue)
  of isUndefined:    "undefined(" & $s.udKind & ": " & s.udSite & ")"
  of isUnsupported:  "unsupported(" & $s.unKind & ": " & s.reason & ")"
  of isUnsafeCast:   "unsafeCast(" & s.ucReason & ")"

# ---- RFC-0016 INT-83: the ref sort id of a pointee (moved from heap_model) ----

proc sanitizeTypeId*(base: string): string =
  ## The heap/sort-name spelling of a type id: every character outside
  ## `[A-Za-z0-9_]` becomes `_` (split out of `refPointeeTypeId` at RFC-0005
  ## S8bh, whose `fieldHeapKey` spells a declaring type's id the same way).
  result = base
  for i in 0 ..< result.len:
    if result[i] notin {'a'..'z', 'A'..'Z', '0'..'9', '_'}:
      result[i] = '_'

proc refPointeeTypeId*(pointeeTy: IRType): string =
  ## Phase 15 R1; flipped at Cluster H Step B (ADR-0022). A stable
  ## per-pointee-type identifier used to key the `Ref_T` sort + heap array +
  ## nil const (and, via `fieldHeapKey`, the per-field heap arrays — an
  ## object's ref sort and its field-array keys must agree, so the same
  ## preference applies uniformly to `refPointeeTypeId(objTy)` calls too).
  ##
  ## Prefer the pointee's `nominalId` (a canonical, symbol-unique nominal
  ## identity — Cluster H Step A) over the structural `$pointeeTy` rendering
  ## when the pointee is a named object (`itTuple` with a non-empty
  ## `nominalId`). Two `IRType`s for the SAME nominal object can carry
  ## DIFFERENT structural renderings — e.g. a bare ref's full-field pointee
  ## vs. a recursive field's empty-fielded placeholder (`namedRefPlaceholder`,
  ## built to break compile-time self-reference) — yet they denote the same
  ## Nim type and must key the SAME `Ref_T` sort. Keying on `nominalId`
  ## unifies them; keying on `$pointeeTy` (the pre-Step-B behaviour) would
  ## mint two distinct sorts and a Z3 sort mismatch on the first cross-use
  ## (degrading to `sxUnknown`). That unification becomes reachable once a
  ## bare named-ref parameter itself routes through `itRef` (Step C); Step B
  ## proves the mechanism keeps inline-ref sort naming consistent first.
  ## Anonymous tuples and non-object pointees have no `nominalId` and keep
  ## the structural rendering (unchanged behaviour).
  ##
  ## RFC-0005 S8j: a variant pointee keys on its `vNominalId` the same way.
  ## An inline `ref Obj` field's pointee is the empty-fielded placeholder
  ## tuple, keyed on `nominalId(Obj)`; when `Obj` is a case object, every
  ## other position (the nil in `h.v != nil`, the pointee of `h.v.kind`)
  ## carries the full variant. Keyed structurally, the two were distinct
  ## sorts for one Nim type: a Z3 sort error, or a false `sxUnsat`.
  ## RFC-0005 S8l: a multi-variant keys on its `mvNominalId` for the same
  ## reason (an inline `ref MV` field was that sort error).
  ## RFC-0005 S8bh (item 3): a type of an inheritance hierarchy keys on the
  ## hierarchy's ROOT (`inheritChain[0]`): every ref of the hierarchy is an
  ## address of one sort, as in Nim, where `Base(d)` is `d`'s own address.
  ## RFC-0016 K9c follow-up: a named object the classifier could not
  ## represent (`__unsupported:<name>`) keys on `uninterpRefKey`, the key
  ## its placeholder pointee carries, for the same reason.
  let base = if pointeeTy.kind == itTuple and pointeeTy.inheritChain.len > 0:
               pointeeTy.inheritChain[0]
             elif pointeeTy.kind == itVariant and
                  pointeeTy.vInheritChain.len > 0:
               pointeeTy.vInheritChain[0]   # RFC-0005 S8bn (item 8)
             elif pointeeTy.kind == itTuple and pointeeTy.nominalId.len > 0:
               pointeeTy.nominalId
             elif pointeeTy.kind == itVariant and pointeeTy.vNominalId.len > 0:
               pointeeTy.vNominalId
             elif pointeeTy.kind == itMultiVariant and pointeeTy.mvNominalId.len > 0:
               pointeeTy.mvNominalId   # RFC-0005 S8l
             elif pointeeTy.kind == itUninterp and
                  pointeeTy.uninterpRefKey.len > 0:
               pointeeTy.uninterpRefKey   # RFC-0016 K9c follow-up
             else:
               $pointeeTy
  result = sanitizeTypeId(base)

const pointerTypeId* = "pointer"
  ## RFC-0016 INT-83. The ref sort id of Nim's untyped `pointer`
  ## (`Ref_pointer`, the address space every `ptr`/`ref` sort maps into).

proc pointerPointeeTy*(): IRType =
  ## RFC-0016 INT-83. The pointee a `pointer` is held as (`tPtr` of it): a
  ## placeholder no cell is ever read at (`p[]` does not compile for a
  ## `pointer`), keyed on `pointerTypeId` so every `pointer` is one sort.
  tUninterp("__pointer", pointerTypeId)

proc isPointerTy*(t: IRType): bool =
  ## RFC-0016 INT-83. `t` is Nim's `pointer` (`tPtr(pointerPointeeTy())`).
  t != nil and t.kind == itPtr and t.ptrPointeeTy != nil and
    t.ptrPointeeTy.kind == itUninterp and
    t.ptrPointeeTy.uninterpRefKey == pointerTypeId

proc isOrderTupleTy*(t: IRType): bool =
  ## RFC-0016 W-36n. `t` is a tuple (not an object) of one or more fields,
  ## each an `int`, `bool`, `string` or float: the element a `sort`,
  ## `sorted` or `isSorted` by `cmp` is modelled over (`orderModelOp`).
  ## `system.cmp[T]` of it is lexicographic over the fields' `cmp`.
  if t == nil or t.kind != itTuple or t.objectName.len > 0 or
     t.fields.len == 0:
    return false
  for f in t.fields:
    if f == nil or f.kind notin {itInt, itBool, itString, itFloat32,
                                 itFloat64}:
      return false
  true

proc orderHasFloat*(t: IRType): bool =
  ## RFC-0016 W-36n. A sort's element whose `cmp` is no order where a NaN
  ## is held: a float, or an order tuple (`isOrderTupleTy`) with a float
  ## field. Such a sort is split on "no NaN" (W-36m, `floatSortSplit`).
  if t == nil: return false
  if t.kind in {itFloat32, itFloat64}: return true
  if isOrderTupleTy(t):
    for f in t.fields:
      if f.kind in {itFloat32, itFloat64}: return true
  false
