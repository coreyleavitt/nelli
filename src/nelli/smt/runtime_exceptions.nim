# runtime_exceptions.nim -- Cluster E: the `lower()` dispatch arm for
# `iekGetCurrentExnMsg` and `iekGetCurrentExn` (Cluster E, Stage 7 / Stage 8,
# CR-7). A real module (RFC-0016 review D3c-3): it imports `./symval` and
# `./walk_state` and names no `runtime.nim` symbol. `runtime.nim` imports it
# before `lower`'s body. `routeRaise`, raise-walker, and try/finally arms are
# named procs in `walk` and are NOT moved here.
import std/options
import std/tables
import z3
import ./types
import ./symval
import ./walk_state
import ./exn_hierarchy

proc inFlightIsA*(raised, target: string; bound: bool;
                  splitOn: seq[string];
                  exnTable: Table[string, seq[string]];
                  userExnHierarchy: Table[string, string]): Option[bool] =
  ## RFC-0016 PRC-38b. Whether the in-flight exception, raised as `raised`, is
  ## a `target` (`getCurrentException() of target`): the test a handler arm
  ## runs (`isSubtypeOf`). `none` when `raised` is neither `target` nor known
  ## to the hierarchy, so its ancestry cannot be told. A `bound` record (an
  ## abstract raise's fork: the object may be of a subtype) answers false for
  ## a strict subtype `target` only if `raiseSplit` split on it (`splitOn`,
  ## `SymexProgram.inFlightOfTargets`) -- the object of that subtype then has
  ## a fork of its own; one it did not split on is not told apart, so `none`.
  if raised == target: some(true)
  elif isKnownExnType(raised, exnTable, userExnHierarchy):
    if bound and target notin splitOn and
       isKnownExnType(target, exnTable, userExnHierarchy) and
       isSubtypeOf(target, raised, exnTable, userExnHierarchy):
      none(bool)
    else:
      some(isSubtypeOf(raised, target, exnTable, userExnHierarchy))
  else: none(bool)

proc lowerExnArm*(env: Env, e: IRExpr): SymVal =
  ## Stage 7 (CR-7) Cluster E extraction. Called from `lower`'s case arm for
  ## `iekGetCurrentExnMsg` and `iekGetCurrentExn`. `proto` is NOT used.
  ## `routeRaise`, raise-walker, try/finally arms are already named procs in
  ## `walk` — only the `lower`-level expression arms are moved here.
  ##
  ## Shared-symbol dependencies for Stage 8 include-ordering:
  ##   currentInFlightTypeId, currentInFlightMsg, currentExnRefCounter,
  ##   lastGetCurrentExnRef, requireCurrentContext, mkUninterpretedSort,
  ##   Z3_mk_string_symbol, Z3_mk_const, wrap, mkString,
  ##   SymexNotInHandlerError, svUninterpRef
  case e.kind
  of iekGetCurrentExnMsg:
    # Phase 15 E8. `getCurrentExceptionMsg()`. Valid only inside an `except`
    # handler body (in-flight exn present). The in-flight msg is mirrored into
    # `currentInFlightMsg` by the handler-body walk; a `none` inFlightId means we
    # are outside any handler → classified `eeNotInHandler` (Invariant 3).
    if currentInFlightTypeId.isNone:
      raise (ref SymexNotInHandlerError)(  # [raise-audited: boundary-abort -- caught by runSymexCaught -> sxUnknown + eeNotInHandler, never a silent UNSAT; reached outside a handler from nested frames by tsymex_phase15_E8 (D3-fix-c)]
        msg: "getCurrentExceptionMsg")
    # RFC-0016 HRV-13b: a message the walk does not hold is a FREE string
    # (one per in-flight record), never `""`: natively it is some string, and
    # a `""` read as true for `== ""` and false for `!= ""` on a path that
    # holds neither.
    if currentInFlightMsg.isSome:
      SymVal(kind: svString, str: mkString(currentInFlightMsg.get))
    else:
      # RFC-0016 HRV-13e: an explicit raise's symbolic message is the free
      # string's value on the path (`msgBound`): held, no degrade.
      if not currentInFlightMsgBound:
        queueDegrade(feExnMsgUnheld,
          "getCurrentExceptionMsg()/e.msg read where the raised message is " &
          "not held: a free string, a candidate is replayed (feExnMsgUnheld)")
      SymVal(kind: svString,
             str: mkStringVar("__exnMsg#" & $currentInFlightMsgId))
  of iekGetCurrentExn:
    # Phase 15 E8. `getCurrentException()`. Returns an opaque `svUninterpRef`
    # keyed by the in-flight type: a FRESH uninterpreted-sort constant whose
    # sort is `Exn_<inFlightId>`. Fields are not modeled (no witness leaf is
    # read from it). Out of a handler → `eeNotInHandler`.
    if currentInFlightTypeId.isNone:
      raise (ref SymexNotInHandlerError)(  # [raise-audited: boundary-abort -- caught by runSymexCaught -> sxUnknown + eeNotInHandler, never a silent UNSAT; reached outside a handler from nested frames by tsymex_phase15_E8 (D3-fix-c)]
        msg: "getCurrentException")
    let inFlightId  = currentInFlightTypeId.get
    let srtName = "Exn_" & inFlightId
    inc currentExnRefCounter
    let constName = srtName & "#" & $currentExnRefCounter
    # Fresh constant of the (per-type) uninterpreted sort, erased to Z3AnyAst.
    let z3c = requireCurrentContext()
    let srt = mkUninterpretedSort(z3c, srtName)
    let sym = z3c.checkErr Z3_mk_string_symbol(z3c.raw, constName.cstring)
    let rawConst = z3c.checkErr Z3_mk_const(z3c.raw, sym, srt.raw)
    let anyAst = wrap[Z3AnyAst](z3c, rawConst)
    lastGetCurrentExnRef = (sortName: srtName, typeTag: inFlightId)  ## E8 test hook
    SymVal(kind: svUninterpRef, uninterpAst: anyAst,
           sortName: srtName, typeTag: inFlightId)
  else:
    raise newException(ValueError,  # [raise-audited: category-c: `lower` dispatches only iekGetCurrentExnMsg/iekGetCurrentExn to lowerExnArm (runtime.nim, the single call site), both handled above]
      "lowerExnArm: unexpected e.kind=" & $e.kind &
      " (not iekGetCurrentExnMsg/iekGetCurrentExn)")
