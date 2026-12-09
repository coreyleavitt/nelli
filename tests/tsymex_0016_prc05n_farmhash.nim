## RFC-0016 PRC-05n. The parser's port of Nim's key hashes (`tabslots`)
## against the native `hash` (Nim 2.2.10, `pure/hashes.nim`): FarmHash for a
## string (`hashFarm`, all three length branches and the long-string loop)
## and `hashWangYi1` for an integer, a char, an enum and a bool. The parser
## runs the port at macro time, so each is computed in the VM (`static`) and
## at run time, and both must equal the native `hash`. A mismatch means the
## parser must not lay out a Table of that key type.
import std/[unittest, hashes, strutils]
import nelli/smt/tabslots

type Color = enum cRed, cGreen = 5, cBlue

proc mkStr(n: int; seed: int): string =
  for i in 0 ..< n: result.add char((i * 37 + seed * 11 + 3) and 0x7f)

const lengths = [0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64,
                 65, 100, 127, 128, 129, 200]

proc samples(): seq[string] =
  for n in lengths: result.add mkStr(n, n)
  result.add ["a", "b", "ab", "abc", "key", "hello world",
              "\xff", "\xe9t\xe9", "\x80\x81\x82\x83", "\x00", "\x00\x00\x00",
              "caf\xc3\xa9", repeat("\xfe", 17), repeat("\xc0", 33),
              repeat("\x9f", 65), repeat("\xff", 100)]

proc portStr(s: string): int64 = genHashStr(s)
proc nativeStr(s: string): int64 =
  result = int64(hash(s))
  if result == 0: result = 314159265

const vmStr = static:
  var r: seq[int64]
  for s in samples(): r.add portStr(s)
  r

const ints = [0'i64, 1, 2, 3, 4, 5, 7, 9, 63, 64, -1, -5, high(int64),
              low(int64), 314159265, 1 shl 40]
const vmInt = static:
  var r: seq[int64]
  for k in ints: r.add genHash(k)
  r

suite "tsymex_0016_prc05n_farmhash":
  test "string keys: the FarmHash port is Nim's hash, at run time and in the VM":
    let ss = samples()
    var bad: seq[string]
    for i, s in ss:
      if portStr(s) != nativeStr(s) or vmStr[i] != nativeStr(s):
        bad.add "len " & $s.len & " " & escape(s)
    check bad.len == 0
    if bad.len > 0: echo "mismatch: ", bad

  test "the lengths each branch covers":
    for n in [0, 1, 3, 4, 8, 15, 16, 17, 31, 32, 33, 63, 64, 65, 100]:
      check n in lengths

  test "the documented homes in a 64-slot table":
    check (genHashStr("a") and 63) == 35
    check (genHashStr("b") and 63) == 22
    check (genHash(5) and 63) == 6
    check (genHash(7) and 63) == 6
    check (genHash(4) and 63) == 3
    check (genHash(9) and 63) == 3

  test "integer keys: genHash is Nim's hash, at run time and in the VM":
    for i, k in ints:
      var native = int64(hash(int(k)))
      if native == 0: native = 314159265
      check genHash(k) == native
      check vmInt[i] == native

  test "char, enum and bool keys hash as their ordinal":
    proc nz(h: Hash): int64 =
      result = int64(h)
      if result == 0: result = 314159265
    for c in ['\0', 'a', 'z', '\xff']:
      check genHash(int64(ord(c))) == nz(hash(c))
    for e in [cRed, cGreen, cBlue]:
      check genHash(int64(ord(e))) == nz(hash(e))
    for b in [false, true]:
      check genHash(int64(ord(b))) == nz(hash(b))
