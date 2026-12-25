## RFC-0016 WIN-H4 -- a pin site's expansion is a frame of its own.
##
## The five suites left at 0xC00000FD after WIN-H2's big stack (`hrv24f_escape`,
## `k9d_pinfind`, `prc39_cursor_alias`, `w41h_floatfmt`, `w41i_floatfmt`) die with
## no output, because the overflow is not in the engine: every engine entry
## (`runSymex`, the concolic collection and flip) runs on the engine's own
## stack. It is the suite's module top level, where every `test` body is part
## of `NimMainModule`, so every `pinExact` / `pinFind` site (the domain, the
## witness closures, the result copies) puts its temporaries in that one frame.
## Measured at gcc -O0 with no stack-slot sharing (an MSVC /Od stand-in):
## `prc39_cursor_alias` (101 sites) 886 KB; the probe below (32 sites) 240.8 KB
## before, 27.8 KB after (0.9 KB a site), with the probe dying at a 256 KB main
## stack before and running at 128 KB after.
##
## The probe `s0016_h4_probe` is that shape. It is built in a child and
##   * structurally: `NimMainModule` calls one `pinSite` proc per site and holds
##     none of the judging machinery (`pinJudge`, `pinFindJudge`), only the
##     per-site gate `pinEnter` (the engine call stays in the caller's scope);
##   * behaviourally: it is run with a main stack of `probeStackKb` and must not
##     die of it.
##
## The bound, from the requirement (the 1 MB Windows reserve), as in
## `tsymex_0016_d1vcc_frame`: gcc c 192 KB (between the 128 KB the fixed probe
## runs at and the 288 KB the inline one needs), cpp 256 KB; MSVC re-derived by
## `stackBoundKb` from the 32 sites.
import std/[unittest, os, osproc, strutils, sequtils]
import ./probe_build

const probeStackKb = hostStackBoundKb(defined(cpp), 192, 256, 32, 1024)

proc mainModuleBody(c: string): string =
  ## The text of the C function `NimMainModule`, to the next top-level declaration.
  let at = c.find("NimMainModule)(void) {")
  doAssert at >= 0, "the probe's C has no NimMainModule"
  var stop = -1
  for marker in ["\nN_LIB_PRIVATE", "\nN_CDECL", "\nN_NIMCALL", "\nstatic ",
                 "\nextern "]:
    let m = c.find(marker, at + 1)
    if m >= 0 and (stop < 0 or m < stop): stop = m
  c[at ..< (if stop < 0: c.len else: stop)]

suite "RFC-0016 WIN-H4: a pin site is outside the caller's frame":
  test "a top level of pinFind and pinExact sites calls one proc per site":
    let probeDir = currentSourcePath().parentDir
    let pb = prepareProbe("winh4", probeDir / "s0016_h4_probe.nim",
                          hostStackLinkFlags(probeStackKb) &
                          @["--path:" & probeDir])
    defer: removeDir(pb.dir)
    let (cout, crc) = execCmdEx(pb.cmd)
    if crc != 0: checkpoint cout
    require crc == 0
    var main = ""
    for f in walkFiles(pb.dir / "cache" / "*"):
      if f.endsWith(".nim.c") or f.endsWith(".nim.cpp"):
        let c = readFile(f)
        if "NimMainModule)(void) {" in c: main = mainModuleBody(c)
    require main.len > 0
    check main.count("pinSite__") == 32
    # the gate and the engine call stay in the caller's scope (the replay's
    # nested-routine addresses need a module-owned probe): one gate a site
    check main.count("pinEnter") == 32
    check "pinJudge" notin main
    check "pinFindJudge" notin main
    # the probe's records go to its own directory, not the suite's
    putEnv("NELLI_PIN_DIR", pb.dir / "pins")
    defer: delEnv("NELLI_PIN_DIR")
    let (o, rc) = runBoundedStack(pb.exe, probeStackKb)
    checkpoint o[0 ..< min(o.len, 400)]
    check rc == 0

proc codeLines(path: string): seq[string] =
  ## The lines of `path` that are code (no `#` comment or doc line).
  for l in readFile(path).splitLines:
    if not l.strip.startsWith("#"): result.add l

suite "RFC-0016 WIN-H4: the engine's deep work has exactly three doors":
  test "each walk body is entered only through runOnBigStack":
    # Source-shape: the engine's recursion (the walk, the concolic collection
    # and flip) lives in three bodies; each is called from one place, inside
    # `runOnBigStack`. A fourth caller, or a body called outside its door,
    # would run the walk on the caller's stack.
    let src = currentSourcePath().parentDir.parentDir / "src" / "nelli"
    var calls: seq[string]
    for f in walkDirRec(src):
      if not f.endsWith(".nim"): continue
      for l in codeLines(f):
        if (("runSymexImpl(" in l or "runConcolicCollectBody(" in l or
             "runConcolicFlipBody(" in l) and not l.startsWith("proc ")):
          calls.add l.strip
    check calls.len == 3
    check calls.countIt("runOnBigStack(proc() = res = runSymexImpl(" in it) == 1
    check calls.countIt("res = runConcolicCollectBody(" in it) == 1
    check calls.countIt("res = runConcolicFlipBody(" in it) == 1
    # and the door is entered by those three alone
    var doors = 0
    for f in walkDirRec(src):
      if not f.endsWith(".nim"): continue
      for l in codeLines(f):
        if "runOnBigStack(proc()" in l: inc doors
    check doors == 3
