## RFC-0016 INT-115 (K8c): the differential generator for runtime storage
## fidelity.
##
## Nim's runtime storage differs from a naive value model in places a walker
## can get wrong without any arithmetic being involved: a string literal's
## bytes are read-only (`var s = "ab"; inc(s[0])` is a native SIGSEGV, never a
## verdict to trust); an assignment, a `sink` parameter or an `add` copies,
## moves or reallocates; an element handed to a `var` parameter is a borrow of
## the holder's storage; and the holder may be a local, a `var` parameter, an
## object field, a seq element, a ref field or a global.
##
## One program is the cross product of three dimensions:
##   origin  how the storage came to be: a literal, a literal written once
##           (`[]=`), `newString`/`newSeq`, a `&` concatenation, a copy of a
##           literal by assignment;
##   holder  where it lives (`Holder`);
##   op      what is then done to it (`Op`), always through the holder.
## over a string (elements are `char`) or a `seq[int]`. The program takes one
## index `k` (0 or 1), notes `before = H[k]`, does the op, and asks three
## targets of the walker, each judged natively through the crash-isolated
## child runner (`s0016_nativechild`, INT-114):
##   `new`  `H[k] != before` after the op
##   `old`  `H[k] == before`
##   `aux`  `H.len` changed (`add`, `setLen`), or for `alias`/`sink` the
##          other holder's `al[k] != before` (it must NOT change: value
##          semantics, so a walker `sxUnsat` is right and a native hit would
##          be the finding)
## A program whose op writes a literal's storage crashes natively: the
## walker must decline it (`sxUnknown`), and a verdict over it is judged by
## `pinExactImpl` as a crash (a finding). The generator needs no model of
## what native does: the native run is the oracle, which is the point.
##
## `genStorage` is pure and compile-time evaluable. `storageBatch` emits each
## program's proc and `runBatch_<tag>()`, which runs each of its three targets
## through `symexFind` and `pinExactImpl` and returns one `StOutcome` each.
import std/[macros, strutils, tables]
import nelli
import nelli/symex
import nelli/smt/admission
import ./s8cu_helpers
import ./s0016_k8a_gen

type
  StKind* = enum skStr, skSeq
  Origin* = enum
    orLit       ## the literal itself
    orOwned     ## the literal, then one `[]=` store into it
    orNew       ## `newString(2)` / `newSeq[int](2)`, then two stores
    orConcat    ## `"a" & x` over a local (not folded to a literal)
    orCopy      ## `let src = <literal>`, the holder initialised from `src`
  Holder* = enum hoLocal, hoVarParam, hoField, hoElem, hoRef, hoGlobal
  Op* = enum
    opInc, opDec, opSwap, opStore, opAdd, opSetLen, opAlias, opSink,
    opVarElem,   ## `bump(H[k])` with `bump(c: var E)`
    opBorrowGrow ## `bg(H, H[k])`: the element borrowed, the holder grown
  StProg* = object
    id*: int
    kind*: StKind
    origin*: Origin
    holder*: Holder
    op*: Op
  StOutcome* = object
    ## `captureRes` fills `status`, `trusted`, `annotations` and `raised`.
    progId*: int
    label*: string
    kind*: OutKind
    status*: string
    trusted*: bool
    raised*: string
    msg*: string
    annotations*: int

const
  storageCell* = CellKey(scope: axConstruct, key: "k8c-gen/Storage")
    ## The cell every storage program's pin record names: one no table
    ## derives (an orphan K1 lists and does not judge), as `k8b-gen/Axis`.
  storageDomain* = "[-1, 0, 1, 2]"
    ## `k` in 0..1 reaches the program; -1 and 2 return at the guard. The
    ## native domain is sampled (the type is `int`), as `boundaryInts` is.

func tyOf(k: StKind): string = (if k == skStr: "string" else: "seq[int]")
func elOf(k: StKind): string = (if k == skStr: "char" else: "int")
func lit(k: StKind): string = (if k == skStr: "\"ab\"" else: "@[1, 2]")
func chr0(k: StKind): string = (if k == skStr: "'a'" else: "1")
func chr1(k: StKind): string = (if k == skStr: "'b'" else: "2")
func chrZ(k: StKind): string = (if k == skStr: "'z'" else: "9")

func holderOps(p: StProg; name, H: string): string =
  ## The statements after the holder is built: note, op, three targets.
  let k = p.kind
  var s = "  let before = " & H & "[k]\n  let len0 = " & H & ".len\n"
  var aux = "if " & H & ".len != len0: symexTarget(\"aux\")"
  case p.op
  of opInc: s.add "  inc(" & H & "[k])\n"
  of opDec: s.add "  dec(" & H & "[k])\n"
  of opSwap: s.add "  swap(" & H & "[0], " & H & "[1])\n"
  of opStore: s.add "  " & H & "[k] = " & chrZ(k) & "\n"
  of opAdd: s.add "  " & H & ".add " & chrZ(k) & "\n"
  of opSetLen:
    s.add "  " & H & ".setLen(3)\n  " & H & "[k] = " & chrZ(k) & "\n"
  of opAlias, opSink:
    let src = if p.op == opAlias: H else: name & "_snk(" & H & ")"
    s.add "  var al = " & src & "\n  " & H & "[k] = " & chrZ(k) & "\n"
    aux = "if al[k] != before: symexTarget(\"aux\")"
  of opVarElem: s.add "  " & name & "_bump(" & H & "[k])\n"
  of opBorrowGrow: s.add "  " & name & "_bg(" & H & ", " & H & "[k])\n"
  s.add "  if " & H & "[k] != before: symexTarget(\"new\")\n"
  s.add "  if " & H & "[k] == before: symexTarget(\"old\")\n"
  s.add "  " & aux & "\n"
  s

func renderStorage*(p: StProg; name: string): string =
  ## The program's proc `name(k: int)` and the declarations it needs.
  let k = p.kind
  let T = tyOf(k)
  let E = elOf(k)
  var top = ""
  case p.op
  of opSink: top.add "proc " & name & "_snk(x: sink " & T & "): " & T &
                     " = result = x\n"
  of opVarElem: top.add "proc " & name & "_bump(c: var " & E & ") = inc c\n"
  of opBorrowGrow:
    # the element is stepped before the holder grows: defined behaviour (a
    # step after the growth would write a freed block)
    top.add "proc " & name & "_bg(s: var " & T & "; c: var " & E &
            ") =\n  inc c\n  s.add " & chrZ(k) & "\n"
  else: discard
  # origin: statements before the holder, its initialiser, stores after it
  var pre = ""
  var init = ""
  var post: seq[string]   # with `@` for the holder expression
  case p.origin
  of orLit: init = lit(k)
  of orOwned:
    init = lit(k)
    post.add "@[0] = " & chr0(k)
  of orNew:
    init = (if k == skStr: "newString(2)" else: "newSeq[int](2)")
    post.add "@[0] = " & chr0(k)
    post.add "@[1] = " & chr1(k)
  of orConcat:
    pre = "  let x = " & (if k == skStr: "\"b\"" else: "@[2]") & "\n"
    init = (if k == skStr: "\"a\" & x" else: "@[1] & x")
  of orCopy:
    pre = "  let src = " & lit(k) & "\n"
    init = "src"
  proc stores(h: string): string =
    for l in post: result.add "  " & l.replace("@", h) & "\n"
  var body = "  if k < 0 or k > 1: return\n" & pre
  case p.holder
  of hoLocal:
    body.add "  var h = " & init & "\n" & stores("h") & holderOps(p, name, "h")
  of hoVarParam:
    # the storage is built in the caller; the op runs through the borrow
    top.add "proc " & name & "_in(h: var " & T & "; k: int) =\n" &
            holderOps(p, name, "h")
    body.add "  var h = " & init & "\n" & stores("h") &
             "  " & name & "_in(h, k)\n"
  of hoField:
    top.add "type " & name & "_O = object\n  f: " & T & "\n"
    body.add "  var o = " & name & "_O(f: " & init & ")\n" & stores("o.f") &
             holderOps(p, name, "o.f")
  of hoElem:
    body.add "  var q = @[" & init & ", " & lit(k) & "]\n" & stores("q[0]") &
             holderOps(p, name, "q[0]")
  of hoRef:
    top.add "type " & name & "_R = ref object\n  f: " & T & "\n"
    body.add "  let o = " & name & "_R(f: " & init & ")\n" & stores("o.f") &
             holderOps(p, name, "o.f")
  of hoGlobal:
    top.add "var " & name & "_g: " & T & "\n"
    body.add "  " & name & "_g = " & init & "\n" & stores(name & "_g") &
             holderOps(p, name, name & "_g")
  top & "proc " & name & "(k: int) =\n" & body

func procNameOf*(tag: string; p: StProg): string = "st" & tag & "_" & $p.id

func genStorage*(holder: Holder; kind: StKind): seq[StProg] =
  ## Every origin x op for one holder and one element kind, ids in that
  ## order (so program `i` is the same program however the set is sliced).
  var id = 0
  for o in Origin:
    for op in Op:
      result.add StProg(id: id, kind: kind, origin: o, holder: holder, op: op)
      inc id

func describeProg*(p: StProg): string =
  $p.kind & "/" & $p.holder & "/" & ($p.origin)[2 .. ^1] & "/" & ($p.op)[2 .. ^1]

const stLabels* = ["new", "old", "aux"]

proc storageSrc*(progs: seq[StProg]; tag, file: string): string =
  ## Each program as a proc, plus `runBatch_<tag>()`: one `StOutcome` per
  ## program and target. A `PinFailure` on a trusted definite verdict is a
  ## disagreement (a finding); on a decline, a decline.
  var src = ""
  var runs = ""
  for p in progs:
    let name = procNameOf(tag, p)
    src.add renderStorage(p, name)
    for lab in stLabels:
      # One proc per run: a single straight-line batch proc keeps every
      # run's temporaries in one C frame (about 2 MB for a 150-run batch
      # where no stack slot is shared, as MSVC /Od), past the 1 MB
      # default main-thread stack.
      let rn = "runOne_" & name & "_" & lab
      src.add "proc " & rn & "(): StOutcome =\n" &
        "  var o = StOutcome(progId: " & $p.id & ", label: \"" & lab & "\")\n" &
        "  try:\n" &
        "    discard pinExactImpl(" & name &
        ", claimed(captureRes(symexFind(" & name & ", tLabel(\"" & lab &
        "\"), pinSettingsConst), o, false), \"symexFind\"), " &
        "storageCell, tLabel(\"" & lab & "\"), sampled(" & storageDomain &
        "), \"" & file & "\", {})\n" &
        "    o.kind = okExact\n" &
        "  except PinFailure as e:\n" &
        "    o.msg = e.msg\n" &
        "    o.kind = if o.trusted and o.status != \"sxUnknown\": okDisagree " &
        "else: okDecline\n" &
        "  result = o\n"
      runs.add "  result.add " & rn & "()\n"
  src.add "proc runBatch_" & tag & "*(): seq[StOutcome] =\n"
  src.add runs
  src

proc emitStorage*(progs: seq[StProg]; tag, file: string): NimNode =
  let src = storageSrc(progs, tag, file)
  when defined(k8cDump): echo "K8CDUMP-BEGIN ", tag, "\n", src, "K8CDUMP-END"
  parseStmt(src)

macro storageBatch*(progs: static seq[StProg]; tag, file: static string):
    untyped =
  emitStorage(progs, tag, file)

# --- reporting ---------------------------------------------------------------

proc progOf(progs: seq[StProg]; id: int): StProg =
  for p in progs:
    if p.id == id: return p
  raise newException(KeyError, "no program " & $id)

proc findingsOf*(progs: seq[StProg]; outs: seq[StOutcome]; tag: string):
    seq[string] =
  ## One report per disagreement, naming the shape, the target and the source.
  for o in outs:
    if o.kind == okDisagree:
      let p = progOf(progs, o.progId)
      result.add "FINDING " & describeProg(p) & " target=" & o.label &
        " walker=" & o.status & "\n" & o.msg & "\n" &
        renderStorage(p, procNameOf(tag, p))

proc tally*(progs: seq[StProg]; outs: seq[StOutcome]): string =
  ## Counts of runs by outcome, per op and per origin: (exact/declined/found).
  var byOp = initOrderedTable[string, array[OutKind, int]]()
  var byOrigin = initOrderedTable[string, array[OutKind, int]]()
  var total: array[OutKind, int]
  for o in outs:
    let p = progOf(progs, o.progId)
    inc byOp.mgetOrPut(($p.op)[2 .. ^1], default(array[OutKind, int]))[o.kind]
    inc byOrigin.mgetOrPut(($p.origin)[2 .. ^1], default(array[OutKind, int]))[o.kind]
    inc total[o.kind]
  func fmt(a: array[OutKind, int]): string =
    $a[okExact] & "/" & $a[okDecline] & "/" & $a[okDisagree]
  result = "k8c total exact/declined/findings " & fmt(total) & "\n"
  for k, v in byOp: result.add "  op " & k & " " & fmt(v) & "\n"
  for k, v in byOrigin: result.add "  origin " & k & " " & fmt(v) & "\n"

proc declineReasons*(outs: seq[StOutcome]): string =
  var counts = initCountTable[string]()
  for o in outs:
    if o.kind == okDecline:
      let i = o.msg.find("errors:")
      counts.inc (if i >= 0: o.msg[i .. min(o.msg.high, i + 90)]
                  else: o.msg[0 .. min(o.msg.high, 90)])
  for k, v in counts: result.add "  " & $v & "x " & k & "\n"

proc exactCount*(outs: seq[StOutcome]): int =
  for o in outs:
    if o.kind == okExact: inc result
