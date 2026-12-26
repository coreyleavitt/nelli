#!/usr/bin/env python3
"""RFC-0016 CI-A3: derive + shard the symex-linux run set.

The Linux twin of scripts/derive-ci-suites.ps1, and the same placement: the
run set is nelli.nimble's `test` task (what `sweep.sh --derive` runs), each
test is weighted by scripts/ci-suite-seconds.tsv (a test the table does not
list counts at the table's median), and the tests go longest first into the
least-loaded shard, with as many shards as keep each near TARGET_SHARD_MIN.
Unlike the Windows script this covers EVERY registered test, not only
tsymex_*: the Linux leg is the one that runs the fuzzer and base suites.

In derived mode (below) the table is scripts/ci-suite-seconds-linux.tsv instead.
Otherwise the table was measured on the symex-mingw leg (Windows, one test at a time),
so on Linux it is a relative weight, not a duration; TIME_SCALE converts it
to the Linux wall time at JOBS parallel workers. Calibration (run 42434778262, 8 shards at scale 0.5 / 25 min): the shards ran
20 to 35 min of wall time, about 2.4 times the prediction, and unevenly (the
mingw table is only a rough proxy for Linux cost), so the target is held low
(12 predicted min, 16 shards) to keep the slowest shard well inside the job's
45-minute cap. Retune TIME_SCALE or the target from a run's per-shard times
(the shard summary prints them).

DERIVED MODE (symex-linux). When NELLI_WORKFLOW and NELLI_JOB name a job, the
shard count is not a target but follows from that job's own `timeout-minutes`:
    shards >= ceil(total_seconds / JOBS / (timeout_min * 60 / headroom))
where total_seconds is the sum of each test's seconds in NELLI_TIMES (a test the
table does not list counts at the table's 90th percentile and is printed as UNTIMED), JOBS is the
sweep's -j (the seconds are per test while JOBS tests share the runner), and
headroom is NELLI_HEADROOM. symex-linux uses
scripts/ci-suite-seconds-linux.tsv (measured on hosted runners, run
51493468169) and headroom 2.0: on that run the same work took 1.04 to 1.87
times its eos time per shard, and three shards that were killed at the 45-min
cap had about 2x, so the 1.4 the fuzzer-msvc walker leg uses would have
lowered the count while shards were still being killed. The count is raised to
meet the rule, never the timeout. The derivation fails if the longest shard's
predicted wall time exceeds the job timeout. TIME_SCALE and MIN_SHARDS do not
apply in this mode. Without NELLI_WORKFLOW the TARGET_SHARD_MIN rule above
stands (symex-nightly).

Outputs (to $GITHUB_OUTPUT under Actions, else stdout):
  shards_json  {"0": ["tsymex_a", ...], ...}
  shard_ids    [0, 1, ...]
  regexes_json {"0": "^(tsymex_a|tsymex_b)$", ...}  the sweep.sh -f value
"""
import json
import math
import os
import re
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
# CI-B knobs: the symex-msvc leg cuts only tsymex_* (NELLI_NAME_PREFIX) for a
# runner that runs one test at a time (NELLI_JOBS=1), at the scale the table
# was measured on (NELLI_LINUX_TIME_SCALE=1.0).
TARGET_SHARD_MIN = float(os.environ.get("NELLI_TARGET_MIN", "12"))  # wall minutes per shard
JOBS = int(os.environ.get("NELLI_JOBS", "4"))   # sweep.sh -j on a 4-core ubuntu-24.04 runner
NAME_PREFIX = os.environ.get("NELLI_NAME_PREFIX", "")
OUT_PREFIX = os.environ.get("NELLI_OUTPUT_PREFIX", "")   # e.g. msvc_ -> msvc_shards_json
TIME_SCALE = float(os.environ.get("NELLI_LINUX_TIME_SCALE", "1.2"))
MIN_SHARDS = int(os.environ.get("NELLI_MIN_SHARDS", "8"))
CORPUS_FLOOR = 200 if NAME_PREFIX else 500
WORKFLOW = os.environ.get("NELLI_WORKFLOW", "")   # derived mode: the workflow file ...
JOB = os.environ.get("NELLI_JOB", "")             # ... and the job whose timeout bounds a shard
TIMES = os.environ.get("NELLI_TIMES", "scripts/ci-suite-seconds.tsv")
HEADROOM = float(os.environ.get("NELLI_HEADROOM", "1.4"))


def registered():
    text = open(os.path.join(ROOT, "nelli.nimble")).read()
    m = re.search(r"task test,.*?for f in \[(.*?)\]:", text, re.S)
    if not m:
        sys.exit("derive-linux-shards: no 'task test' suite array in nelli.nimble")
    body = re.sub(r"#[^\r\n]*", "", m.group(1))
    return sorted(set(re.findall(r'"([^"]+)"', body)))


def job_timeout(workflow, job):
    """`timeout-minutes` of one job of a workflow file, by indentation scan."""
    in_job = False
    for line in open(os.path.join(ROOT, workflow), encoding="utf-8"):
        if re.match(r"^  [A-Za-z0-9_-]+:\s*$", line):
            in_job = line.strip() == job + ":"
            continue
        if in_job:
            m = re.match(r"^    timeout-minutes:\s*(\d+)\s*$", line)
            if m:
                return int(m.group(1))
    sys.exit("derive-linux-shards: no timeout-minutes for job %r in %s" % (job, workflow))


def measured():
    out = {}
    path = os.path.join(ROOT, TIMES)
    for line in open(path):
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        f = line.rstrip("\n").split("\t")
        out[f[0]] = float(f[1])
    return out


def main():
    names = [n for n in registered() if os.path.exists(os.path.join(ROOT, "tests", n + ".nim"))]
    if NAME_PREFIX:
        names = [n for n in names if n.startswith(NAME_PREFIX)]
    only = os.environ.get("NELLI_TESTS_REGEX", "")
    floor = CORPUS_FLOOR
    if only:                  # a dispatch narrowing the run: no floor, no MIN_SHARDS
        names = [n for n in names if re.search(only, n)]
        floor = 1
    if len(names) < floor:
        sys.exit("derive-linux-shards: only %d registered tests with a file (floor %d)"
                 % (len(names), floor))
    meas = measured()
    known = sorted(meas[n] for n in names if n in meas)
    derived = bool(WORKFLOW)
    if derived:
        # CONSERVATIVE default: the 90th percentile of the table, not the mean.
        # A test the table lacks is a new or heavy one (the 288 untimed tests of
        # run 51826619412 averaged 140 s against a 109 s mean), and under-
        # weighting it is what packs a shard past the job limit. It is also
        # LISTED below (log, annotation, step summary) so the table is refreshed.
        default = known[min(len(known) - 1, int(len(known) * 0.9))] if known else 45.0
        scale = 1.0
    else:
        default = known[len(known) // 2] if known else 45.0
        scale = TIME_SCALE
    est = {n: meas.get(n, default) * scale for n in names}
    untimed = [n for n in names if n not in meas]
    if untimed:
        msg = ("%d registered tests are not in %s and are planned at %.1f s each: %s"
               % (len(untimed), TIMES, default * scale, " ".join(untimed)))
        print("UNTIMED " + msg, file=sys.stderr)
        print("::warning title=untimed tests::" + msg[:3000])
        summary = os.environ.get("GITHUB_STEP_SUMMARY")
        if summary:
            with open(summary, "a") as f:
                f.write("### derive: %d untimed tests\n\nPlanned at %.1f s each (still sharded; "
                        "refresh with scripts/refresh-linux-seconds.py):\n\n```\n%s\n```\n"
                        % (len(untimed), default * scale, "\n".join(untimed)))
    stale = sorted(set(meas) - set(registered()))
    if stale:
        print("STALE %d rows in %s name no registered test: %s" % (len(stale), TIMES, " ".join(stale)),
              file=sys.stderr)
    total = sum(est.values())
    if derived:
        timeout_min = job_timeout(WORKFLOW, JOB)
        window = timeout_min * 60.0 / HEADROOM
        count = max(1, math.ceil(total / JOBS / window))
        print("derivation: %d tests, %d timed, %d untimed at the p90 %.1f s, %.0f core-min of work; "
              "window %g min / %g = %.1f min at -j %d; shards = ceil(%.0f / %d / %.1f) = %d"
              % (len(names), len(known), len(names) - len(known), default, total / 60,
                 timeout_min, HEADROOM, window / 60, JOBS, total / 60, JOBS, window / 60, count),
              file=sys.stderr)
    else:
        count = max(1 if only else MIN_SHARDS, -(-int(total) // int(60 * TARGET_SHARD_MIN * JOBS)))
    count = min(count, len(names))
    shards = [[] for _ in range(count)]
    loads = [0.0] * count
    for n in sorted(names, key=lambda n: (-est[n], n)):
        i = min(range(count), key=lambda k: (loads[k], k))
        shards[i].append(n)
        loads[i] += est[n]
    shards = [sorted(s) for s in shards]
    assert sum(len(s) for s in shards) == len(names) == len(set(sum(shards, [])))
    if derived and max(loads) / JOBS > timeout_min * 60.0:
        sys.exit("derive-linux-shards: the longest shard is predicted at %.1f min, over the %g-min job timeout"
                 % (max(loads) / JOBS / 60, timeout_min))
    print("corpus: %d tests, %.1f weighted core-min, %d untimed at the default %.1f s: %d shards"
          % (len(names), total / 60, len([n for n in names if n not in meas]), default, count),
          file=sys.stderr)
    for i, s in enumerate(shards):
        print("  shard %d: %d tests, ~%.1f wall min" % (i, len(s), loads[i] / 60 / JOBS), file=sys.stderr)
    out = {
        "shards_json": json.dumps({str(i): s for i, s in enumerate(shards)}, separators=(",", ":")),
        "shard_ids": json.dumps(list(range(count)), separators=(",", ":")),
        "regexes_json": json.dumps({str(i): "^(" + "|".join(s) + ")$" for i, s in enumerate(shards)},
                                   separators=(",", ":")),
    }
    gh = os.environ.get("GITHUB_OUTPUT")
    if gh:
        with open(gh, "a") as f:
            for k, v in out.items():
                f.write("%s%s=%s\n" % (OUT_PREFIX, k, v))
    else:
        for k, v in out.items():
            print("%s%s=%s" % (OUT_PREFIX, k, v))


main()
