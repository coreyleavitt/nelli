#!/usr/bin/env bash
# Print a memory sample to stdout every INTERVAL seconds (default 10): a
# timestamp, `free -m` used/available, the top 5 processes by RSS (pid, RSS in
# MB, the command line truncated to 120 chars plus the test it belongs to), and
# one `memtest` line per running test with the SUM of the RSS of its whole
# process tree (nim, the gcc drivers and cc1/as/ld workers, then the test
# binary). A test is the tree under the process whose command line names
# tests/<stem>.nim (scripts/dt-bounded.sh, nim c) or, for the run phase, the
# binary tests/<stem>. CI runs it in the background around scripts/sweep.sh so
# the job LOG (which survives a runner kill, unlike artifacts) shows what
# exhausted memory; scripts/refresh-peak-rss.py reads the `memtest` lines (and
# the older top-5 lines) back into the estimate table.
# Usage: scripts/ci-mem-sampler.sh [INTERVAL_SECONDS]
interval="${1:-10}"
while :; do
  printf 'memsample %s %s\n' "$(date -u +%H:%M:%S)" \
    "$(free -m | awk '/^Mem:/ { printf "used=%sMB avail=%sMB", $3, $7 }')"
  ps -eo pid=,ppid=,rss=,args= --sort=-rss | awk '
    function stem(s,   t) {
      if (match(s, /tests\/[A-Za-z0-9_]+\.nim/)) return substr(s, RSTART + 6, RLENGTH - 10)
      if (match(s, /\/tests\/[A-Za-z0-9_]+( |$)/)) { t = substr(s, RSTART + 7, RLENGTH - 7); sub(/ $/, "", t); return t }
      return ""
    }
    function owner(p,   n, s) {
      for (n = 0; p in par && n < 32; n++) { s = tag[p]; if (s != "") return s; p = par[p] }
      return ""
    }
    { pid = $1; par[pid] = $2; rss[pid] = $3; ord[++cnt] = pid
      a = $0; sub(/^ *[0-9]+ +[0-9]+ +[0-9]+ +/, "", a); cmd[pid] = a; tag[pid] = stem(a) }
    END {
      for (i = 1; i <= cnt; i++) { p = ord[i]; o = owner(p); if (o != "") { sum[o] += rss[p]; procs[o]++ } }
      for (i = 1; i <= cnt && i <= 5; i++) { p = ord[i]; t = owner(p)
        printf "memsample   pid=%s rss=%dMB %s%s\n", p, rss[p] / 1024, substr(cmd[p], 1, 120), (t != "" ? " test=tests/" t ".nim" : "") }
      for (o in sum) printf "memtest %s rss=%dMB procs=%d\n", o, sum[o] / 1024, procs[o]
    }'
  sleep "$interval"
done
