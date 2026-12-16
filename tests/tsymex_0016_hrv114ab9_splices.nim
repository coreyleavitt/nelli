## RFC-0016 slice 114ab9b: the splices a flip applies to a recorded trace.
## A flip that re-aims several `oneOf`s replaces each one's recorded span
## (its mutes, its index and its arm's draws) with the chosen arm's draws.
## Arms may draw different counts, so an inner splice that changes length
## moves the end of every enclosing (earlier) span it sits in; without that
## the enclosing splice keeps or drops the wrong draws. Pure: plain choice
## nodes, no solver.

import std/unittest
import nelli/choice
import nelli/smt/runtime

proc m(b: bool): ChoiceNode = booleanChoice(b, 0.8)
proc i(v: int): ChoiceNode = integerChoice(v, 0, 100, 0)

suite "114ab9b choice splices":
  test "an enclosing splice after an inner one changed length is exact":
    # outer oneOf at 0: mutes, index, then its arm: an inner oneOf at 3
    # (mutes, index, one draw) ending at 7; a later draw at 7 is kept
    let tr = @[m(true), m(true), i(0), m(true), m(true), i(0), i(5), i(42)]
    let inner = ChoiceSplice(start: 3, nb: 2, recEnd: 7,
                             draws: @[m(true), m(true), i(1), i(6), i(7)])
    let outer = ChoiceSplice(start: 0, nb: 2, recEnd: 7,
                             draws: @[m(true), m(true), i(1), i(9)])
    check applyChoiceSplices(tr, @[outer, inner]) ==
      @[m(true), m(true), i(1), i(9), i(42)]
    # a shorter inner arm moves the enclosing end the other way
    let shorter = ChoiceSplice(start: 3, nb: 2, recEnd: 7,
                               draws: @[m(true), m(true), i(1)])
    check applyChoiceSplices(tr, @[shorter, outer]) ==
      @[m(true), m(true), i(1), i(9), i(42)]

  test "an inner splice alone keeps everything around it":
    let tr = @[m(true), m(true), i(0), m(true), m(true), i(0), i(5), i(42)]
    let inner = ChoiceSplice(start: 3, nb: 2, recEnd: 7,
                             draws: @[m(true), m(true), i(1), i(6), i(7)])
    check applyChoiceSplices(tr, @[inner]) ==
      @[m(true), m(true), i(0), m(true), m(true), i(1), i(6), i(7), i(42)]

  test "an earlier choice that does not enclose the splice keeps its span":
    # two sibling oneOfs: one at 0 ending at 4, one at 4 ending at 8
    let tr = @[m(true), m(true), i(0), i(3), m(true), m(true), i(0), i(5), i(42)]
    let second = ChoiceSplice(start: 4, nb: 2, recEnd: 8,
                              draws: @[m(true), m(true), i(1), i(6), i(7)])
    let first = ChoiceSplice(start: 0, nb: 2, recEnd: 4,
                             draws: @[m(true), m(true), i(1), i(8)])
    check applyChoiceSplices(tr, @[first, second]) ==
      @[m(true), m(true), i(1), i(8), m(true), m(true), i(1), i(6), i(7), i(42)]

  test "a trailing choice replaces everything from its start":
    let tr = @[i(1), m(true), m(true), i(0), i(5), i(6)]
    let last = ChoiceSplice(start: 1, nb: 2, toEnd: true,
                            draws: @[m(true), m(true), i(1)])
    check applyChoiceSplices(tr, @[last]) == @[i(1), m(true), m(true), i(1)]

  test "a splice whose index is past the trace is skipped":
    let tr = @[i(1), m(true), m(true)]
    let cut = ChoiceSplice(start: 1, nb: 2, recEnd: 3, draws: @[m(true)])
    check applyChoiceSplices(tr, @[cut]) == tr
