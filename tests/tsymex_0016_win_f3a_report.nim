## RFC-0016 WIN-F3a (step b). `ReportReader` and the `O<n>\n` record: what
## it reads, and what is not a report. Includes the module to reach its
## private reader.
import std/[unittest, strutils]
include nelli/smt/replayproc

proc readAll(s: string): ReportReader =
  result.feed(s)

suite "WIN-F3a report":
  test "an O record then E is read":
    let r = readAll("HO5\nabcdeE1")
    check not r.corrupt
    check r.reached
    check r.observations == "abcde"
    check r.finished
  test "no O record, no observations":
    let r = readAll("E0")
    check not r.corrupt and r.observations == ""
  test "a second O record is not a report":
    check readAll("O1\naO1\nb").corrupt
  test "a length that is zero, wide, non-numeric or over the budget is not":
    check readAll("O0\n").corrupt
    check readAll("O12345\n").corrupt
    check readAll("Oab\n").corrupt
    check readAll("O" & $(replayObservationBudget + 1) & "\n").corrupt
    check not readAll("O" & $replayObservationBudget & "\n").corrupt
  test "the O record counts against the cap":
    let big = "O" & $replayObservationBudget & "\n" &
      "x".repeat(replayObservationBudget) & "E0"
    check not readAll(big).corrupt
    check readAll(big & "E0").corrupt == false  # past E is not read
    check readAll("M" & big).finished
  test "a truncated O record is not finished":
    let r = readAll("O5\nabc")
    check not r.corrupt and not r.finished
