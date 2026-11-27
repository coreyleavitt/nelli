#!/usr/bin/env python3
"""Derive and check `nimSpecialWords` (src/nelli/smt/check_options.nim).

The table is the compiler's `TSpecialWord` (compiler/wordrecg.nim) less
`wInvalid` and less the range `nonPragmaWordsLow .. nonPragmaWordsHigh`
(`wAuto .. wOneWay`): `trees.whichPragma` maps that range to `wInvalid`, so a
user macro or template pragma of those names does expand.

Usage (stdlib only; run as `python3 -I`):
  gen-nim-special-words.py emit  WORDRECG [--sha256 HEX]
      print the Nim array literal for the table
  gen-nim-special-words.py check WORDRECG [--sha256 HEX] [--table check_options.nim]
      exit 1 unless the committed table equals the derived one, in order
  gen-nim-special-words.py self-test WORDRECG
      one word dropped, added and swapped in the table must each fail check
Exit: 0 ok, 1 mismatch, 2 misuse or a source that is not the expected shape.
--sha256 first verifies the digest of WORDRECG (the pinned upstream file).
"""
import hashlib
import os
import re
import sys

DEFAULT_TABLE = os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "..",
    "src", "nelli", "smt", "check_options.nim")


def die(msg, code=2):
    sys.stderr.write("gen-nim-special-words: %s\n" % msg)
    sys.exit(code)


def strip_comment(line):
    """Drop a `#` comment, honouring double-quoted strings."""
    inq = False
    for i, c in enumerate(line):
        if c == '"':
            inq = not inq
        elif c == "#" and not inq:
            return line[:i]
    return line


def derive(text):
    m = re.search(r"TSpecialWord\*\s*=\s*enum\b", text)
    end = text.find("TSpecialWords*", m.end()) if m else -1
    if not m or end < 0:
        die("wordrecg.nim has no TSpecialWord enum of the expected shape")
    body = "\n".join(strip_comment(l) for l in text[m.end():end].splitlines())
    pairs = re.findall(r'\b(\w+)\s*=\s*"([^"]*)"', body)
    names = [n for n, _ in pairs]
    lo = re.search(r"nonPragmaWordsLow\*\s*=\s*(\w+)", text)
    hi = re.search(r"nonPragmaWordsHigh\*\s*=\s*(\w+)", text)
    if not lo or not hi or lo.group(1) not in names or hi.group(1) not in names:
        die("nonPragmaWordsLow/High not found among the enum members")
    a, b = names.index(lo.group(1)), names.index(hi.group(1))
    if b < a:
        die("nonPragmaWordsHigh precedes nonPragmaWordsLow")
    if names[0] != "wInvalid":
        die("first member is not wInvalid")
    return [w for k, (_, w) in enumerate(pairs) if w and not (a <= k <= b)]


def table_of(text):
    m = re.search(r"const nimSpecialWords\*\s*=\s*\[(.*?)\]", text, re.S)
    if not m:
        die("no `const nimSpecialWords*` array in the table file")
    return re.findall(r'"([^"]*)"', m.group(1))


def render(words):
    out, line = [], "   "
    for w in words:
        item = ' "%s",' % w
        if len(line) + len(item) > 78:
            out.append(line)
            line = "   "
        line += item
    out.append(line)
    return ("const nimSpecialWords* = [\n" + "\n".join(out))[:-1] + "]"


def load(path, sha):
    with open(path, "rb") as f:
        raw = f.read()
    if sha:
        got = hashlib.sha256(raw).hexdigest()
        if got != sha.lower():
            die("sha256 of %s is %s, expected %s" % (path, got, sha), 1)
    return raw.decode("utf-8")


def compare(derived, table):
    if derived == table:
        return True
    sd, st = set(derived), set(table)
    sys.stderr.write("nimSpecialWords differs from wordrecg.nim\n")
    sys.stderr.write("  missing from table: %s\n" % sorted(sd - st))
    sys.stderr.write("  not in wordrecg:    %s\n" % sorted(st - sd))
    if sd == st:
        sys.stderr.write("  same words, different order or multiplicity\n")
    return False


def main(argv):
    args = argv[1:]
    sha, table_path = None, DEFAULT_TABLE
    for flag in ("--sha256", "--table"):
        if flag in args:
            i = args.index(flag)
            if i + 1 >= len(args):
                die("%s needs a value" % flag)
            val = args[i + 1]
            del args[i:i + 2]
            if flag == "--sha256":
                sha = val
            else:
                table_path = val
    if len(args) != 2 or args[0] not in ("emit", "check", "self-test"):
        die(__doc__.strip().splitlines()[0] + " (see the header for usage)")
    mode, src = args
    derived = derive(load(src, sha))
    if mode == "emit":
        print(render(derived))
        return 0
    with open(table_path, encoding="utf-8") as f:
        table = table_of(f.read())
    if mode == "check":
        if not compare(derived, table):
            return 1
        print("nimSpecialWords == wordrecg.nim (%d words)" % len(table))
        return 0
    # self-test: the committed table passes, each perturbation fails
    if not compare(derived, table):
        return 1
    mutants = {
        "drop": table[:5] + table[6:],
        "add": table + ["bogusword"],
        "swap": [table[1], table[0]] + table[2:],
        "rename": table[:3] + ["noinlin"] + table[4:],
    }
    for name, m in mutants.items():
        if compare(derived, m):
            die("self-test: perturbation %r was not detected" % name, 1)
    print("self-test ok: %d perturbations detected" % len(mutants))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
