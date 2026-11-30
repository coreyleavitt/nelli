## RFC-0016 W1-d2 (W-07), the checks-off build half of
## `tsymex_163rev_inert_exclusions` R14c. This file builds with
## `--overflowChecks:off` (its `.nim.cfg`): the wrap scan reads the BUILD
## (`the build regime`), not an `arithChecks` opt-out, so the ban of an
## unprovable add/sub/mul is only meaningful here. RFC-0016 HRV-24 (walker
## 641): the ban is per node, not whole-program. An unprovable node bans the
## int params it depends on (through the locals it reads); a param that shares
## no value with it promotes, a param it reads (`depBan`) does not.
import std/unittest
import nelli/symex
import ./s8cu_helpers

const Unchecked = SymexSettings(integerSemantics: isOptimised)

proc safeAlone(safeP: range[0'i64..1000'i64]) =
  let s = safeP + safeP     ## <= 2000 -- provably safe in isolation
  symexTarget("t")
  discard s

proc mixedBan(safeP: range[0'i64..1000'i64],
              unsafeP: range[0'i64..4_000_000_000'i64]) =
  let s = safeP + safeP        ## still provably safe, taken alone
  let u = unsafeP * unsafeP    ## reaches 1.6e19 -- NOT provably safe
  symexTarget("t")
  discard s
  discard u

proc depBan(safeP: range[0'i64..1000'i64],
            unsafeP: range[0'i64..4_000_000_000'i64]) =
  let u = unsafeP * unsafeP    ## reaches 1.6e19 -- NOT provably safe
  let t = safeP + u            ## reads `u`, so `unsafeP` and `safeP` both
  symexTarget("t")
  discard t

suite "#163 review R14c -- the wrap-scan bans what the unprovable node depends on":

  test "oracle -- safeP's own doubling never leaves int64, unsafeP's square does":
    proc rtSafe(a: range[0'i64..1000'i64]): int64 = a + a
    check rtSafe(1000'i64) == 2000'i64
    {.push overflowChecks: off.}
    proc rtUnsafe(a: range[0'i64..4_000_000_000'i64]): int64 = a * a
    {.pop.}
    ## True product at the ceiling is 1.6e19, which does not fit int64 (max
    ## ~9.22e18) -- it wraps under unchecked semantics to a negative value,
    ## which is the whole reason it is "unprovable": no finite int64
    ## interval bounds it honestly.
    check rtUnsafe(4_000_000_000'i64) < 0'i64

  test "in isolation, the provably-safe param DOES promote":
    let r = pinFind(safeAlone, tLabel("t"), Unchecked)
    check r.status == sxSat
    check r.abstractions.len == 1

  test "sharing a program with an unrelated unprovable sibling, the safe param still promotes":
    ## RFC-0016 HRV-24. `safeP` shares no value with `unsafeP * unsafeP`, so
    ## only `unsafeP` is banned and `safeP` is promoted (and stamped, so its
    ## arithmetic keeps the regime's overflow handling).
    let r = pinFind(mixedBan, tLabel("t"), Unchecked)
    check r.status == sxSat
    check r.abstractions.len == 1
    check r.abstractions[0].name == "safeP"

  test "a param the unprovable node reads through a local is banned with it":
    ## The mixed-sort state the old whole-program ban prevented: `safeP + u`
    ## would meet a bit-vector `u` through `reconcileInt`. It is banned too.
    let r = pinFind(depBan, tLabel("t"), Unchecked)
    check r.status == sxSat
    check r.abstractions.len == 0
