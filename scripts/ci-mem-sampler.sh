#!/usr/bin/env bash
# Print a memory sample to stdout every INTERVAL seconds (default 10): a
# timestamp, `free -m` used/available, and the top 5 processes by RSS with
# pid, RSS in MB and the command line truncated to 120 chars plus the tests/*.nim it names (the argument
# often falls past the truncation). CI runs it in
# the background around scripts/sweep.sh so the job LOG (which survives a
# runner kill, unlike artifacts) shows what exhausted memory.
# Usage: scripts/ci-mem-sampler.sh [INTERVAL_SECONDS]
interval="${1:-10}"
while :; do
  printf 'memsample %s %s\n' "$(date -u +%H:%M:%S)" \
    "$(free -m | awk '/^Mem:/ { printf "used=%sMB avail=%sMB", $3, $7 }')"
  ps -eo pid=,rss=,args= --sort=-rss | head -n 5 \
    | awk '{ pid=$1; rss=$2; $1=""; $2=""; sub(/^ +/, ""); t = ""; if (match($0, /tests\/[A-Za-z0-9_]+\.nim/)) t = " test=" substr($0, RSTART, RLENGTH); printf "memsample   pid=%s rss=%dMB %s%s\n", pid, rss/1024, substr($0, 1, 120), t }'
  sleep "$interval"
done
