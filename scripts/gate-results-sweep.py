#!/usr/bin/env python3
"""Per-test gate results (gh-gate contract) from a sweep.sh shard log.

usage: gate-results-sweep.py <shard.log> <expected.txt> <outdir>

Writes <outdir>/results.tsv (`test<TAB>status`) and <outdir>/expected.txt.
A log line is `<rc> <backend> tests/<name>.nim ...` (scripts/sweep.sh):
  rc 0                 pass
  rc skip              skip
  rc 137 / 138         timeout (137 hit the bound; 138 was SIGKILLed from
                       outside well short of it, e.g. the OOM killer: no
                       verdict either way, and never a pass)
  any other rc         fail
A test in expected.txt with no log line gets no row, so a consumer reports it
`missing`; a shard killed mid-run therefore never reads as green. A missing
log is not an error: the shard may have died before writing one.
"""
import os
import sys


def status(rc):
    if rc == "0":
        return "pass"
    if rc == "skip":
        return "skip"
    if rc in ("137", "138"):
        return "timeout"
    return "fail"


def main(argv):
    if len(argv) != 4:
        sys.exit(__doc__)
    log, expected, out = argv[1:]
    os.makedirs(out, exist_ok=True)
    rows = {}
    if os.path.exists(log):
        for line in open(log, encoding="utf-8", errors="replace"):
            f = line.split()
            if len(f) < 3 or not f[2].endswith(".nim"):
                continue
            rows[os.path.basename(f[2])[:-4]] = status(f[0])
    names = []
    if os.path.exists(expected):
        names = [n for n in open(expected, encoding="utf-8").read().split() if n]
    with open(os.path.join(out, "results.tsv"), "w", encoding="utf-8", newline="\n") as f:
        for t in sorted(rows):
            f.write("%s\t%s\n" % (t, rows[t]))
    with open(os.path.join(out, "expected.txt"), "w", encoding="utf-8", newline="\n") as f:
        for n in sorted(set(names)):
            f.write(n + "\n")


if __name__ == "__main__":
    main(sys.argv)
