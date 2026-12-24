#!/usr/bin/env -S python3 -I
"""Derive the fuzzer-msvc walker shard count and pack the tests into shards.

Usage: shard-walker-tests.py <globs> <nshards|auto> [--times FILE]
           [--timeout-min N | --workflow FILE --job NAME]
           [--headroom 1.4] [--max-shards 200]
  <globs>   comma/space separated globs, relative to the repo root.
  <nshards> an integer (forced count) or `auto` (derived, the CI mode).

Sizing rule (the one fuzzer-msvc.yaml documents):
    shards >= ceil(total_seconds / (timeout_min * 60 / headroom))
total_seconds is the sum of each test's measured seconds from --times (a test
the table does not list counts at the mean of the ones it does); timeout_min
is the walker job's own `timeout-minutes`, read from the workflow so the two
cannot drift apart; headroom is 1.4 (a shard may run 40% over its estimate
before the timeout bites). The count is capped by --max-shards (GitHub's
matrix limit is 256) and by the number of tests; a derivation that would need
more than the cap FAILS rather than quietly under-sharding.

Packing: longest test first, each into the shard with the least time so far
(ties by shard index, then test name), so the result is deterministic and the
per-shard load is near-even. With a forced integer count and no times the
old assignment applies (sorted by file name, test i to shard i % N).

Self-check (always run, exit 1 on failure): the union of the shards must equal
the full glob, with no test missing and none duplicated, the glob must match
at least one file, and no shard's predicted load may exceed the job timeout.
Emits GitHub outputs when GITHUB_OUTPUT is set:
  shard_ids   JSON list of shard indexes
  shards_json JSON object {"<idx>": ["tests/x.nim", ...]}
  total       number of tests
"""
import argparse
import glob
import heapq
import json
import math
import os
import re
import sys


def read_times(path):
    times = {}
    if path and os.path.isfile(path):
        for line in open(path, encoding="utf-8"):
            if not line.strip() or line.lstrip().startswith("#"):
                continue
            name, sec = line.rstrip("\n").split("\t")[:2]
            times[name] = float(sec)
    return times


def job_timeout(workflow, job):
    """`timeout-minutes` of one job of a workflow file, by indentation scan."""
    in_job = False
    for line in open(workflow, encoding="utf-8"):
        if re.match(r"^  [A-Za-z0-9_-]+:\s*$", line):
            in_job = line.strip() == f"{job}:"
            continue
        if in_job:
            m = re.match(r"^    timeout-minutes:\s*(\d+)\s*$", line)
            if m:
                return int(m.group(1))
    raise SystemExit(f"no timeout-minutes found for job {job!r} in {workflow}")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("globs")
    ap.add_argument("nshards")
    ap.add_argument("--times", default="scripts/walker-vcc-seconds.tsv")
    ap.add_argument("--timeout-min", type=float)
    ap.add_argument("--workflow")
    ap.add_argument("--job")
    ap.add_argument("--headroom", type=float, default=1.4)
    ap.add_argument("--max-shards", type=int, default=200)
    a = ap.parse_args()

    globs = [g for g in re.split(r"[,\s]+", a.globs) if g]
    full = sorted({p for g in globs for p in glob.glob(g) if os.path.isfile(p)},
                  key=lambda p: os.path.basename(p))
    if not full:
        print(f"glob {globs} matched 0 files -- refusing to report a false green",
              file=sys.stderr)
        return 1

    timeout_min = a.timeout_min
    if timeout_min is None and a.workflow:
        timeout_min = job_timeout(a.workflow, a.job)
    times = read_times(a.times)
    stem = lambda p: os.path.splitext(os.path.basename(p))[0]
    known = [times[stem(p)] for p in full if stem(p) in times]
    mean = sum(known) / len(known) if known else 120.0
    est = {p: times.get(stem(p), mean) for p in full}
    total = sum(est.values())

    if a.nshards == "auto":
        if timeout_min is None:
            print("auto needs --timeout-min or --workflow/--job", file=sys.stderr)
            return 1
        window = timeout_min * 60.0 / a.headroom
        n = max(1, math.ceil(total / window))
        n = min(n, len(full)) if n <= a.max_shards else n
        print(f"derivation: {len(full)} tests, {len(known)} timed, {len(full) - len(known)} "
              f"untimed at the mean {mean:.0f} s, {total / 60:.0f} min of work; window "
              f"{timeout_min:g} min / {a.headroom:g} = {window / 60:.1f} min; "
              f"shards = ceil({total / 60:.0f} / {window / 60:.1f}) = {n}")
        if n > a.max_shards:
            print(f"derived {n} shards exceeds the cap of {a.max_shards} "
                  "(GitHub matrix limit 256): refusing to under-shard", file=sys.stderr)
            return 1
    else:
        n = int(a.nshards)
        if n < 1:
            print("nshards must be >= 1", file=sys.stderr)
            return 1

    shards = {str(i): [] for i in range(n)}
    loads = [0.0] * n
    if a.nshards == "auto" or times:
        heap = [(0.0, i) for i in range(n)]
        heapq.heapify(heap)
        for p in sorted(full, key=lambda p: (-est[p], os.path.basename(p))):
            load, i = heapq.heappop(heap)
            shards[str(i)].append(p)
            loads[i] = load + est[p]
            heapq.heappush(heap, (loads[i], i))
        for v in shards.values():
            v.sort(key=lambda p: os.path.basename(p))
    else:
        for i, p in enumerate(full):
            shards[str(i % n)].append(p)
            loads[i % n] += est[p]

    flat = [p for s in shards.values() for p in s]
    dups = sorted({p for p in flat if flat.count(p) > 1})
    missing = sorted(set(full) - set(flat))
    extra = sorted(set(flat) - set(full))
    if dups or missing or extra or len(flat) != len(full):
        print(f"SHARD SELF-CHECK FAILED: duplicated={dups} missing={missing} extra={extra}",
              file=sys.stderr)
        return 1
    for k, v in shards.items():
        print(f"shard {k}: {len(v)} tests, predicted {loads[int(k)] / 60:.1f} min")
    print(f"self-check OK: {len(flat)} shard slots == {len(full)} globbed tests, "
          "no gaps, no duplicates")
    print(f"predicted shard load: max {max(loads) / 60:.1f} min, "
          f"mean {sum(loads) / n / 60:.1f} min")
    if timeout_min is not None and max(loads) > timeout_min * 60.0:
        print(f"predicted longest shard {max(loads) / 60:.1f} min exceeds the "
              f"{timeout_min:g}-min job timeout", file=sys.stderr)
        return 1
    out = os.environ.get("GITHUB_OUTPUT")
    if out:
        with open(out, "a") as f:
            f.write(f"shard_ids={json.dumps(list(shards))}\n")
            f.write(f"shards_json={json.dumps(shards)}\n")
            f.write(f"total={len(full)}\n")
    return 0


sys.exit(main())
