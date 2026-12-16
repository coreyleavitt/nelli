## RFC-0016 slice 114ab6r: native evidence for an intended claim is judged
## per bound cell. A cell the solve bound exactly must equal the native run's
## cell; a cell bound as an ASSUMED stand-in (an opaque `map` component) is
## never evidence either way. The end-to-end pin is
## tsymex_0016_hrv13h_assumed_tuple; this pins the pure judgement.

import std/unittest
import nelli

suite "114ab6r bound evidence is judged per exact cell":
  test "every exact cell equal and no assumed cell: evidenced":
    check boundEvidenced(@[cscInt(7), cscInt(9)], @[], @[cscInt(7), cscInt(9)])

  test "a mismatch on an exact cell is not evidence":
    check not boundEvidenced(@[cscInt(7), cscInt(9)], @[1],
                             @[cscInt(8), cscInt(9)])
    check not boundEvidenced(@[cscInt(7), cscInt(9)], @[],
                             @[cscInt(7), cscInt(10)])

  test "a mismatch only on an assumed cell is evidenced":
    check boundEvidenced(@[cscInt(7), cscInt(9)], @[1],
                         @[cscInt(7), cscInt(1009)])

  test "assumed cells are never evidence on their own":
    check not boundEvidenced(@[cscInt(7)], @[0], @[cscInt(7)])
    check not boundEvidenced(@[cscInt(7), cscInt(9)], @[0, 1],
                             @[cscInt(7), cscInt(9)])

  test "no stated value, or a native value of another shape, is not evidence":
    check not boundEvidenced(@[], @[], @[])
    check not boundEvidenced(@[cscInt(7)], @[], @[cscInt(7), cscInt(9)])
    check not boundEvidenced(@[cscInt(7), cscInt(9)], @[1], @[cscInt(7)])
    check not boundEvidenced(@[cscInt(7)], @[1], @[cscInt(7)])
