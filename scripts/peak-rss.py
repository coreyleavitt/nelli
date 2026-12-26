#!/usr/bin/env python3
"""Run a command and record the peak resident memory of its whole process tree.

usage: peak-rss.py <outfile> <command> [args...]

Writes to <outfile> the larger of two figures, in kB, and exits with the
command's status:
  * the SUM of the RSS of the command and every descendant, sampled from /proc
    every 0.2 s. A test is a nim process, then several gcc/cc1 workers in
    parallel, then the test binary (Z3 can hold GBs); what the runner must hold
    at one moment is their sum, not the largest of them;
  * getrusage RUSAGE_CHILDREN ru_maxrss (the largest single waited-for
    descendant), which catches a process that lived and died between two
    samples.
It needs only python3, which every runner has; GNU time is not on every image.
Without /proc (not Linux) only the second figure is recorded.
"""
import os
import resource
import subprocess
import sys
import threading
import time

PAGE_KB = os.sysconf("SC_PAGE_SIZE") // 1024 if hasattr(os, "sysconf") else 4


def tree_rss_kb(root):
    """Sum of RSS in kB of root and all its descendants, 0 if /proc is unusable."""
    kids, rss = {}, {}
    try:
        pids = [p for p in os.listdir("/proc") if p.isdigit()]
    except OSError:
        return 0
    for p in pids:
        try:
            with open("/proc/%s/stat" % p) as f:
                s = f.read()
            ppid = int(s[s.rindex(")") + 2:].split()[1])
            with open("/proc/%s/statm" % p) as f:
                rss[int(p)] = int(f.read().split()[1]) * PAGE_KB
            kids.setdefault(ppid, []).append(int(p))
        except (OSError, ValueError, IndexError):
            continue
    total, stack = 0, [root]
    while stack:
        p = stack.pop()
        total += rss.get(p, 0)
        stack.extend(kids.get(p, ()))
    return total


def main(argv):
    if len(argv) < 3:
        sys.exit(__doc__)
    proc = subprocess.Popen(argv[2:])
    peak = [0]
    done = threading.Event()

    def poll():
        while not done.is_set():
            peak[0] = max(peak[0], tree_rss_kb(proc.pid))
            done.wait(0.2)

    t = threading.Thread(target=poll, daemon=True)
    t.start()
    rc = proc.wait()
    done.set()
    t.join()
    kb = max(peak[0], resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    with open(argv[1], "w") as f:
        f.write("%d\n" % kb)
    return 128 - rc if rc < 0 else rc


if __name__ == "__main__":
    sys.exit(main(sys.argv))
