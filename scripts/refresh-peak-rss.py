#!/usr/bin/env python3
"""Regenerate scripts/ci-suite-peak-rss.tsv from measured peak-RSS records.

Usage:
    python3 -I scripts/refresh-peak-rss.py --source "<run id and runner shape>" PATH [PATH ...]

Each PATH is a file or a directory searched recursively. Two record shapes are
read (c backend only; the table is the memory estimate scripts/mem-sched.sh
admits tests against):
  * a job log line written by scripts/sweep.sh to stderr, with or without the
    Actions timestamp prefix:
        sweep: done rc=0 c tests/<t>.nim peak_rss_kb=<kB> HH:MM:SS
  * a `*.rss` sidecar line:  <kB> c tests/<t>.nim
and, because a test the runner killed writes no `done` line, the memory sampler
(scripts/ci-mem-sampler.sh) lines in a job log:
  * `memtest <stem> rss=<MB> procs=<n>`: the summed RSS of the test's process
    tree at one sample;
  * the older top-5 `memsample   pid= rss=<MB> ... test=tests/<t>.nim` lines (or
    a binary path .../tests/<t>), summed per test within one sample. These see
    only the five biggest processes, so they are a lower bound.
The value is the peak RSS of the test's whole process tree where it was
measured that way (scripts/peak-rss.py, the sampler) and of its largest single
process in older records, in MB rounded up. A test's row is the WORST value seen
over the existing table and the new records: hosted-runner memory varies, and
an estimate built on a mean is the one that lets a shard be killed. Rows for
tests no longer registered are dropped. Every `# source:` line of the existing
header is kept and --source appends one, so the file always says which runs it
came from. The table is generated; do not edit it by hand.
"""
import argparse
import os
import re
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
TSV = os.path.join(ROOT, "scripts", "ci-suite-peak-rss.tsv")
LOG = re.compile(r"sweep: done rc=\S+ (c|cpp) tests/(\S+?)\.nim peak_rss_kb=(\d+)")
SIDE = re.compile(r"^(\d+) (c|cpp) tests/(\S+?)\.nim\s*$")


def registered():
    text = open(os.path.join(ROOT, "nelli.nimble")).read()
    m = re.search(r"task test,.*?for f in \[(.*?)\]:", text, re.S)
    body = re.sub(r"#[^\r\n]*", "", m.group(1))
    return set(re.findall(r'"([^"]+)"', body))


def files(paths):
    for p in paths:
        if os.path.isdir(p):
            for d, _, fs in os.walk(p):
                for f in sorted(fs):
                    yield os.path.join(d, f)
        else:
            yield p


MEMTEST = re.compile(r"memtest (\S+) rss=(\d+)MB")
TOP = re.compile(r"memsample   pid=\d+ rss=(\d+)MB (.*)")
SAMPLE = re.compile(r"memsample \d\d:\d\d:\d\d used=")
BIN = re.compile(r"/tests/([A-Za-z0-9_]+)\s*$")
NIM = re.compile(r"test=tests/([A-Za-z0-9_]+)\.nim")


def harvest(paths):
    obs = {}
    for path in files(paths):
        try:
            lines = open(path, encoding="utf-8", errors="replace")
        except OSError:
            continue
        with lines:
            top = {}
            for line in lines:
                if SAMPLE.search(line):
                    for n, mb in top.items():
                        obs[n] = max(obs.get(n, 0), mb * 1024)
                    top = {}
                    continue
                m = MEMTEST.search(line)
                if m:
                    obs[m.group(1)] = max(obs.get(m.group(1), 0), int(m.group(2)) * 1024)
                    continue
                m = TOP.search(line)
                if m:
                    t = NIM.search(m.group(2)) or BIN.search(m.group(2))
                    if t:
                        top[t.group(1)] = top.get(t.group(1), 0) + int(m.group(1))
                    continue
                m = LOG.search(line)
                if m:
                    be, name, kb = m.group(1), m.group(2), int(m.group(3))
                else:
                    m = SIDE.match(line)
                    if not m:
                        continue
                    kb, be, name = int(m.group(1)), m.group(2), m.group(3)
                if be == "c":
                    obs[name] = max(obs.get(name, 0), kb)
            for n, mb in top.items():
                obs[n] = max(obs.get(n, 0), mb * 1024)
    return obs


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--source", required=True, help="where the records came from: run id, runner shape")
    ap.add_argument("paths", nargs="+")
    a = ap.parse_args()
    old, sources = {}, []
    if os.path.exists(TSV):
        for line in open(TSV):
            if line.startswith("# source: "):
                sources.append(line[len("# source: "):].rstrip("\n"))
            elif line.strip() and not line.startswith("#"):
                n, mb = line.rstrip("\n").split("\t")
                old[n] = int(mb)
    obs = harvest(a.paths)
    if not obs:
        sys.exit("refresh-peak-rss: no peak_rss_kb records under the given paths")
    reg = registered()
    new = {n: mb for n, mb in old.items() if n in reg}
    for n, kb in obs.items():
        if n in reg:
            new[n] = max(new.get(n, 0), -(-kb // 1024))
    sources.append(a.source)
    out = [
        "# Peak resident memory in MB of each test, c backend, measured by sweep.sh",
        "# -j 4 on the symex-linux leg: the SUM over the test's process tree (nim,",
        "# gcc workers, test binary) where the source is scripts/peak-rss.py or the",
        "# sampler's memtest lines, the largest single process in older records (a",
        "# lower bound). One `<test stem>\\t<MB>` per line; a row is the worst",
        "# value seen over the sources below. scripts/mem-sched.sh admits tests",
        "# against these; a test not listed counts at the whole budget (runs alone).",
        "# Generated by scripts/refresh-peak-rss.py; do not edit by hand.",
    ] + ["# source: " + s for s in sources]
    out += ["%s\t%d" % (n, new[n]) for n in sorted(new)]
    open(TSV, "w").write("\n".join(out) + "\n")
    dropped = len(old) - len([n for n in old if n in reg])
    print("peak rss: %d tests (%d from these records, %d dropped as unregistered), max %d MB"
          % (len(new), len([n for n in obs if n in reg]), dropped, max(new.values())))


main()
