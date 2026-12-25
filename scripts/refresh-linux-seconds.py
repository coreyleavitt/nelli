#!/usr/bin/env python3
"""Refresh scripts/ci-suite-seconds-linux.tsv from symex-linux shard artifacts.

Usage:
    gh run download RUN -p 'symex-linux-shard-*' -D DIR/RUN     (one dir per run)
    python3 -I scripts/refresh-linux-seconds.py DIR/RUN [DIR/RUN ...]

Reads every `*.log.times` (`<seconds> <backend> <tests/file.nim>`) under the
given directories. A test's value is the WORST (max) seconds over all the runs
and the runs' shards: hosted-runner time varies by 1.4x or more between runs,
and a shard plan built on a mean is the one that gets cut at the job limit.
A registered test no run measured keeps its old value; an entry for a test no
longer registered is dropped. Both counts are printed.
"""
import glob
import os
import re
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
TSV = os.path.join(ROOT, "scripts", "ci-suite-seconds-linux.tsv")


def registered():
    text = open(os.path.join(ROOT, "nelli.nimble")).read()
    m = re.search(r"task test,.*?for f in \[(.*?)\]:", text, re.S)
    body = re.sub(r"#[^\r\n]*", "", m.group(1))
    return set(re.findall(r'"([^"]+)"', body))


def main(dirs):
    if not dirs:
        sys.exit(__doc__)
    old = {}
    for line in open(TSV):
        if line.strip() and not line.startswith("#"):
            f = line.rstrip("\n").split("\t")
            old[f[0]] = float(f[1])
    obs = {}
    runs = 0
    for d in dirs:
        files = glob.glob(os.path.join(d, "**", "*.log.times"), recursive=True)
        runs += 1
        for f in files:
            for line in open(f):
                p = line.split()
                if len(p) == 3 and p[1] == "c":
                    n = os.path.basename(p[2])[:-4]
                    obs[n] = max(obs.get(n, 0.0), float(p[0]))
    reg = registered()
    new = {n: s for n, s in old.items() if n in reg}
    dropped = len(old) - len(new)
    new.update({n: s for n, s in obs.items() if n in reg})
    lines = [
        "# Seconds to compile and run each test on the symex-linux leg (hosted",
        "# ubuntu-24.04, sweep.sh -j 4, c backend), one `<test stem>\\t<seconds>` per line.",
        "# Each value is the worst seconds seen in the `.times` sidecars of the runs",
        "# fed to scripts/refresh-linux-seconds.py (run 51826619412 and the three before",
        "# it); a test those runs did not measure keeps its earlier value. The seconds",
        "# are per test while four tests share the runner, so a shard's wall time is",
        "# its sum / 4. Read by scripts/derive-linux-shards.py (NELLI_TIMES). A",
        "# registered test absent here is planned at a conservative weight and listed",
        "# by the planner, never dropped.",
    ]
    lines += ["%s\t%.1f" % (n, new[n]) for n in sorted(new)]
    open(TSV, "w").write("\n".join(lines) + "\n")
    print("%d runs; %d observed, %d registered rows; %d dropped (unregistered); "
          "%d registered tests still unmeasured" % (runs, len(obs), len(new), dropped, len(reg - set(new))))


main(sys.argv[1:])
