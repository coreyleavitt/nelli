## RFC-0016 slice 114mt': the variant reads of a ref cell. 114mt stopped a
## plain field read (`walkHeapArm`'s deref) from asserting the INPUT cell's
## well-formedness where the read resolves to the value the heap's last
## store wrote there (`cellStoredAt`). Three more reads of a ref variant
## asserted the same facts unconditionally:
##
## - the WHOLE read `p[]` (`refVariantWholeRead`), once per part;
## - the ARM field read `p.s` (the in-arm continuation), once per matching
##   arm;
## - the CARRY of a same-branch discriminator move `p.kind = kB`, once per
##   tag of the branch, into the path condition.
##
## Each can read a cell the program stored (the constructor writes every
## part; an arm-field store writes every tag of its branch; the carry stores
## what it carried), so each now goes through `cellStoredAt` too.
##
## Pinned STRUCTURALLY, not by spend as 114mt is: the regex these facts add
## cost Z3 nothing measurable on any variant program tried (Z3 5.1.0, before
## the fix; ref/local units): the arm read 73.7M/108.6M (`old`), 83.7M/73.9M
## with a constant store; the whole read 73.7M/89.3M and 83.7M/73.9M; the
## carry 73.7M/89.3M and 83.8M/73.9M -- never above the 114mt bound of twice
## the local spend plus 2M. So the walk of a program that only reads cells
## it stored must build no input-cell fact set (`containerCard.cellWfBuilt`), and the
## walk of a ref parameter's read, at each site, must still build them.
##
## And by soundness: a read that reaches the input cell (a ref parameter, or
## a store at another address) keeps its facts, so a byte string the solver
## could only satisfy outside `0..255` is still UNSAT, and a SAT witness
## replays natively.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/runtime
import nelli/smt/heap_model
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  K = enum kA, kB, kC
  VObj = object
    case kind: K
    of kA, kB: s: string
    of kC: n: int
  V = ref VObj

# --- reads of cells the program stored ------------------------------------
# `V(kind: kA, s: "ab")` stores every part; `o.s[k] = 'z'` re-stores `s` at
# every tag of its branch. Every later read is of a stored cell.

proc storedArm(k: int) =
  if k < 0 or k > 1: return
  let o = V(kind: kA, s: "ab")
  let before = o.s[k]
  let len0 = o.s.len
  o.s[k] = 'z'
  if o.s[k] != before: symexTarget("new")
  if o.s.len != len0: symexTarget("aux")
  if o.s[1-k] == 'z': symexTarget("aux")

proc storedWhole(k: int) =
  if k < 0 or k > 1: return
  let o = V(kind: kA, s: "ab")
  var w0 = o[]
  let before = w0.s[k]
  let len0 = w0.s.len
  o.s[k] = 'z'
  var w1 = o[]
  if w1.s[k] != before: symexTarget("new")
  var w2 = o[]
  if w2.s.len != len0: symexTarget("aux")
  var w3 = o[]
  if w3.s[1-k] == 'z': symexTarget("aux")

proc storedCarry(k: int) =
  if k < 0 or k > 1: return
  let o = V(kind: kA, s: "ab")
  let before = o.s[k]
  let len0 = o.s.len
  o.s[k] = 'z'
  o.kind = kB
  o.kind = kA
  if o.s[k] != before: symexTarget("new")
  if o.s.len != len0: symexTarget("aux")
  if o.s[1-k] == 'z': symexTarget("aux")

# The local twin of the three: the same program over a by-value object.
# Its "aux" target is the spend bound of theirs.
proc localArm(k: int) =
  if k < 0 or k > 1: return
  var o = VObj(kind: kA, s: "ab")
  let before = o.s[k]
  let len0 = o.s.len
  o.s[k] = 'z'
  if o.s[k] != before: symexTarget("new")
  if o.s.len != len0: symexTarget("aux")
  if o.s[1-k] == 'z': symexTarget("aux")

# --- reads that reach the input cell --------------------------------------
# `s > "\xff"` with `s.len == 1` holds of no byte string; a solver string
# whose one character lies outside `0..255` satisfies it.

proc paramWholeHigh(p: V) =
  if p != nil and p.kind == kA:
    var w = p[]
    if w.s.len == 1 and w.s > "\xff": symexTarget("high")

proc paramArmHigh(p: V) =
  if p != nil and p.kind == kA and p.s.len == 1 and p.s > "\xff":
    symexTarget("high")

proc paramCarryHigh(p: V) =
  if p != nil and p.kind == kA:
    p.kind = kB
    if p.s.len == 1 and p.s > "\xff": symexTarget("high")

proc otherWholeHigh(p: V) =
  ## A store at another address: `o`'s cell is stored, `p`'s is the input.
  let o = V(kind: kA, s: newString(2))
  if p != nil and p.kind == kA and o.s.len == 2:
    var w = p[]
    if w.s.len == 1 and w.s > "\xff": symexTarget("high")

proc otherArmHigh(p: V) =
  let o = V(kind: kA, s: newString(2))
  if p != nil and p.kind == kA and o.s.len == 2 and p.s.len == 1 and
     p.s > "\xfe": symexTarget("hi")

proc paramWholeByte(p: V) =
  if p != nil and p.kind == kA:
    var w = p[]
    if w.s.len == 1 and w.s > "\xfe": symexTarget("hi")

proc paramCarryByte(p: V) =
  if p != nil and p.kind == kA:
    p.kind = kB
    if p.s.len == 1 and p.s > "\xfe": symexTarget("hi")

template reproduces(call: untyped; label: string): bool =
  block:
    symexCaptureBegin()
    call
    label in symexCaptureEnd()

template wfBuilt(body: untyped): int =
  block:
    body
    containerCard.cellWfBuilt   # the run's own count, reset at its entry

suite "114mt': a variant read of a stored ref cell asserts no input-cell facts":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 974

  template stored(site: static string; p: typed; lab: static string;
                  want: SymexStatusKind) =
    test "the " & site & " read of a stored cell builds no input-cell facts (" &
         lab & ")":
      var r: typeof(symexFind(p, tLabel(lab)))
      let u0 = ownContextUnits
      let built = wfBuilt:
        r = symexFind(p, tLabel(lab))
      echo "114mtp ", site, " ", lab, ": wf sets built=", built,
           " units=", ownContextUnits - u0, " ", r.status
      checkpoint($r.errors)
      check r.status == want
      check ownContextUnits - u0 > 0      # the walk ran and queried Z3
      check built == 0

  stored("arm", storedArm, "new", sxSat)
  stored("arm", storedArm, "aux", sxUnsat)
  stored("whole", storedWhole, "new", sxSat)
  stored("whole", storedWhole, "aux", sxUnsat)
  stored("carry", storedCarry, "new", sxSat)
  stored("carry", storedCarry, "aux", sxUnsat)

  # The spend of an "aux" target, whose last check reads `o.s[1-k]` after
  # the store. Dropping the input-cell facts left that query with no free
  # string at all (every read resolves to a stored constant), so it went
  # straight to the full sequence-theory solve, charged at the HANG-1
  # weight: 32.1M units against the local twin's 0.62M (0.50M with the
  # facts), where the facts' free cell had routed it through the
  # theory-free refutation. The bound is 114mt's rule: a read of a stored
  # ref cell costs at most twice its local twin plus 2M.
  var localAux = -1
  test "the local twin's aux spend":
    let u0 = ownContextUnits
    let r = symexFind(localArm, tLabel("aux"))
    localAux = ownContextUnits - u0
    echo "114mtp local aux: units=", localAux, " ", r.status
    check r.status == sxUnsat

  template auxSpend(site: static string; p: typed) =
    test "the " & site & " read's aux spend is within 114mt's bound":
      require localAux > 0
      let u0 = ownContextUnits
      let r = symexFind(p, tLabel("aux"))
      let spent = ownContextUnits - u0
      echo "114mtp ", site, " aux: units=", spent, " local=", localAux
      check r.status == sxUnsat
      check spent <= 2 * localAux + 2_000_000   # 114mt's bound

  auxSpend("arm", storedArm)
  auxSpend("whole", storedWhole)
  auxSpend("carry", storedCarry)

  template infeasible(p: typed) =
    test "an input cell read by " & astToStr(p) & " is still a byte string":
      var r: typeof(symexFind(p, tLabel("high")))
      let built = wfBuilt:
        r = symexFind(p, tLabel("high"))
      checkpoint($r.status & " wf sets built=" & $built)
      check r.status == sxUnsat
      check built > 0

  infeasible(paramWholeHigh)
  infeasible(paramArmHigh)
  infeasible(paramCarryHigh)
  infeasible(otherWholeHigh)

  template feasible(p: typed) =
    test "an input cell read by " & astToStr(p) & " solves to a byte string":
      let r = pinFind(p, tLabel("hi"))
      checkpoint($r.status)
      check r.status == sxSat
      if r.status == sxSat:
        check r.witness[0] != nil
        check r.witness[0].s == "\xff"
        check reproduces(p(r.witness[0]), "hi")

  feasible(otherArmHigh)
  feasible(paramWholeByte)
  feasible(paramCarryByte)
