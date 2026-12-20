## RFC-0016 K9d-gN10. A module-level `let` of a by-value carriable type is
## CARRIED by the witness as a `var` is: the walk's entry value is a free leaf
## position, and the replay child and the native judge write it through the
## binding's address (a `let` cannot be assigned). A read of its entry value is
## then not ambient: the hit stays a trusted, native-confirmed `sxSat`, and a
## refuting twin is a trusted `sxUnsat`.
##
## Each carried class below has a host value the target does NOT need, so a
## hit confirms only when the witness's value is applied to the `let`.
import std/[unittest, strutils]
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/soundness
from ./s8cu_helpers import pinFind, show

let glSeq = @[1, 2]
let glStrSeq = @["a", "b"]
let glInt = 7
let glStr = "abc"
let glArr = [1, 2, 3]
let glTup = (1, 2)

proc seqHit(k: int) =
  if k == 3 and glSeq.len == 2 and glSeq[0] == 41 and glSeq[1] == 42:
    symexTarget("l_seq")
proc seqNever(k: int) =
  if k == 3 and glSeq.len == 2 and glSeq[0] == 41 and glSeq[0] == 42:
    symexTarget("l_seq_n")
proc strSeqHit(k: int) =
  if k == 3 and glStrSeq.len == 2 and glStrSeq[1] == "zz":
    symexTarget("l_sseq")
proc strSeqNever(k: int) =
  if k == 3 and glStrSeq.len == 2 and glStrSeq[1] == "zz" and
     glStrSeq[1] == "yy":
    symexTarget("l_sseq_n")

# A `let` int or string literal is a known value to the walk, not a free
# entry value: exact without being carried (writing a model value into it
# would contradict the known one).
proc intHit(k: int) =
  if k == 3 and glInt == 7: symexTarget("l_int")
proc intNever(k: int) =
  if k == 3 and glInt == 5: symexTarget("l_int_n")
proc strHit(k: int) =
  if k == 3 and glStr == "abc": symexTarget("l_str")
proc strNever(k: int) =
  if k == 3 and glStr == "hi": symexTarget("l_str_n")

# A `let` array or tuple with a constant initialiser is emitted by the C
# backend as read-only data: a write through its address is a SIGSEGV (probed
# natively on c: signal 11). It is not carried; its entry read stays ambient.
proc arrAmb(k: int) =
  if k == 3 and glArr[0] == 1: symexTarget("l_arr")
proc tupAmb(k: int) =
  if k == 3 and glTup[0] == 1: symexTarget("l_tup")

template trustedSat(r: untyped) =
  checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
  check r.status == sxSat
  check r.soundness.replay == rsConfirmed
  check r.trusted
  check scAmbient notin r.soundness.pathTaint

template knownSat(r: untyped) =
  checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
  check r.status == sxSat
  check r.soundness.replay != rsAmbient
  check r.trusted

template trustedUnsat(r: untyped) =
  checkpoint $r.status & " " & show(r.errors)
  check r.status == sxUnsat
  check r.trusted

template ambientSatT(r: untyped) =
  checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
  check r.status == sxSat
  check r.soundness.replay == rsAmbient
  check not r.trusted
  check r.errors.hasKind(feGlobalHavoc)

proc hasKind(errs: seq[SymexErrorInfo]; k: SymexErrorKind): bool =
  for e in errs:
    if e.kind == k: return true
  false

suite "K9d-gN10: a module-level let seq's entry value is carried":
  test "a let seq of int":
    trustedSat pinFind(seqHit, tLabel("l_seq"))
    trustedUnsat pinFind(seqNever, tLabel("l_seq_n"))
  test "a let seq of string":
    trustedSat pinFind(strSeqHit, tLabel("l_sseq"))
    trustedUnsat pinFind(strSeqNever, tLabel("l_sseq_n"))

suite "K9d-gN10: other let globals":
  test "a let int and a let string literal are known values, exact":
    knownSat pinFind(intHit, tLabel("l_int"))
    trustedUnsat pinFind(intNever, tLabel("l_int_n"))
    knownSat pinFind(strHit, tLabel("l_str"))
    trustedUnsat pinFind(strNever, tLabel("l_str_n"))
  test "a let array and a let tuple (read-only data) stay ambient":
    ambientSatT pinFind(arrAmb, tLabel("l_arr"))
    ambientSatT pinFind(tupAmb, tLabel("l_tup"))

suite "K9d-gN10":
  test "walker floor":
    check parseInt(symexWalkerVersion) >= 986
