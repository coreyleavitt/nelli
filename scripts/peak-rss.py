#!/usr/bin/env python3
"""Run a command and record the peak RSS of its largest descendant.

usage: peak-rss.py <outfile> <command> [args...]

Writes the peak resident set in kB (getrusage RUSAGE_CHILDREN, which on Linux
is the largest ru_maxrss among the waited-for descendants: here the compiler
or the test binary) to <outfile> and exits with the command's status. It
needs only python3, which every runner has; GNU time is not on every image.
"""
import resource
import subprocess
import sys


def main(argv):
    if len(argv) < 3:
        sys.exit(__doc__)
    rc = subprocess.call(argv[2:])
    kb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    with open(argv[1], "w") as f:
        f.write("%d\n" % kb)
    return 128 - rc if rc < 0 else rc


if __name__ == "__main__":
    sys.exit(main(sys.argv))
