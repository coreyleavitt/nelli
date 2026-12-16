## RFC-0016 slice 114w6''': the compile-time VM aliases a `let` copy of mutable
## storage, so a `let` that "saves" a value the code then changes in place is
## not a save (`concolic.nim`'s `flatMapBinder`, slice 114w6''). The typed guard
## (`vm_alias_guard.nim`, run by `tsymex_rfc0005_s8ab_letaudit`) is the one
## check for that class. It used to stop at the first violation, in the first
## category and the first scope: `aggFork`'s `let` (PRC-55b) failed the
## guard's own import-time assertion, so the compile never reached
## `concolic.nim`'s own block, and `flatMapBinder`'s `let` was never named.
##
## This file pins the collect-all half: one report carries every category
## (audit errors, `let` hazards, parameter hazards, unforced generics) and one
## failure carries every scope that recorded something.

import std/[unittest, strutils]
import nelli/smt/vm_alias_guard

suite "tsymex_0016_hrv114w9_ct_alias":
  test "one report names a let hazard, a param hazard, an audit error and an unforced generic":
    let r = vmGuardViolationReport("14-file scope",
      @["dsl_parser.nim:f getImpl raised: boom"],
      @["dsl_parser.nim:aggFork: let l : AggLeaf (ntyObject) <- strs[at]"],
      @["dsl_parser.nim:g: param msg : string (ntyString)"],
      @["dsl_parser.nim:tr@10"])
    check "14-file scope" in r
    check "getImpl raised: boom" in r
    check "aggFork" in r
    check "g: param msg" in r
    check "dsl_parser.nim:tr@10" in r

  test "several hazards in one category are all listed":
    let r = vmGuardViolationReport("s", @[],
      @["a.nim:f: let x", "b.nim:g: let y", "c.nim:h: let z"], @[], @[])
    for n in ["a.nim:f", "b.nim:g", "c.nim:h"]:
      check n in r

  test "a clean scope reports nothing":
    check vmGuardViolationReport("s", @[], @[], @[], @[]) == ""

  test "the final failure text carries every scope that recorded a violation":
    let t = vmGuardFailText(@[
      "14-file scope:\nlet hazards:\ndsl_parser.nim:aggFork: let l",
      "concolic.nim:\nlet hazards:\nconcolic.nim:flatMapBinder: let savedBinder"])
    check "aggFork" in t
    check "flatMapBinder" in t

  test "no recorded violation means no failure text":
    check vmGuardFailText(@[]) == ""
