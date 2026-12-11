## RFC-0016 INT-115 (K8c): what the storage-fidelity suites
## (`tsymex_0016_k8c_<holder>_<kind>`) share: each runs every origin x op for
## one holder and one element kind (`genStorage`) through `symexFind` and the
## native differential (crash-isolated: s0016_nativechild), prints the
## per-shape counts and fails on any finding not recorded as a row.
import std/[os, unittest, strutils, times]
import ./s8cu_helpers
import ./s0016_k8c_storage
export unittest, strutils

template storageHalf*(hld: static Holder; knd: static StKind;
                      tag, file: static string; runBatch: untyped;
                      known: seq[string] = @[]) =
  ## `known`: `describeProg/label` of runs whose finding is recorded as a
  ## work-list row (each is judged in `tsymex_0016_k8c_findings`, never
  ## silently skipped: here it is excluded so the rest stays a gate).
  let pinTmp = getTempDir() / ("k8c_" & tag & "_" & $getCurrentProcessId())
  createDir(pinTmp)
  putEnv("NELLI_PIN_DIR", pinTmp)

  const progs = genStorage(hld, knd)
  storageBatch(progs, tag, file)

  suite "K8c storage " & $hld & " " & $knd:
    test "the set is the origin x op cross product, one source each":
      check progs.len == (ord(high(Origin)) + 1) * (ord(high(Op)) + 1)
      var seen: seq[string]
      for p in progs:
        let s = renderStorage(p, "g")
        check s notin seen
        seen.add s

    test "storage programs agree with native":
      let t0 = epochTime()
      let outs = runBatch()
      echo "k8c run seconds: ", int(epochTime() - t0)
      echo tally(progs, outs)
      echo "k8c declines:\n", declineReasons(outs)
      var unexpected: seq[string]
      for o in outs:
        if o.kind == okDisagree:
          let key = describeProg(progs[o.progId]) & "/" & o.label
          if key notin known:
            unexpected.add key & ": " & o.msg.splitLines()[0]
      for f in findingsOf(progs, outs, tag): echo f
      check unexpected.len == 0
      check exactCount(outs) > 0
