## RFC-0016 INT-114: the harness runs a pin's native side in a child process.
##
## A pin compares the walker's verdict with the native program. The native
## program may crash (a write into a string literal's read-only storage is a
## SIGSEGV), abort (`quit`), or never return; run in the suite's own process,
## each takes the whole suite down and reads as a broken test. This module is
## the child runner: the native outcome of one pin is computed in a re-exec of
## the test binary, and a death is an outcome the pin compares with the
## walker's verdict, never a loss of the suite.
##
## How a child finds its pin. The child is this same binary, filtered to the
## one test the pin is in (unittest's `suite::test` argument), with the
## environment variable `NELLI_NATIVE_CHILD` naming the pin by (suite, test,
## occurrence of that name, ordinal of the pin within the test). Every
## `pinEnter()` counts a pin in; in the child, every pin but the named one is
## skipped (its walker claim is not evaluated) and the named one runs its
## native side, streams what it does to the file `out` (one flushed line at a
## time, so the lines up to a death survive it), and ends the process with
## `_exit`. One child serves one pin: a witness replay, or a whole domain.
##
## Lines of `out` (a newline or backslash in a payload is escaped):
##   S            native work begins
##   M <input>    domain value about to run (the last one is the one that died)
##   L <label>    a label was hit (witness replay: kept to the death)
##   H <label>    the replay's final hit set
##   R <name>     the exception type the replay raised ("" returned)
##   Q            the replay was rejected by `symexAssume`
##   F <input>    domain run: the first input that hit ("" none)
##   E <text>     the native side raised in the child: `Type<US>message`
##   Z            done, the process returns on its own
##
##
## Two ways to start the child, one protocol. On POSIX the parent `fork`s: the
## child IS the pin's state (witness, closures, globals), so nothing is
## replayed and it costs about a millisecond. Where there is no `fork`
## (Windows), or under `NELLI_NATIVE_REEXEC=1`, the child is the re-exec just
## described. A re-exec child replays the test up to its pin, so a test whose
## code between two pins reads an earlier pin's result may not reach it; such
## a pin (`Trace.unreached`) is then run in this process, as before INT-114.
##
## The parent classifies how the child ended: normal, a POSIX signal (with its
## number), a Windows OS exception code, a plain exit code (`quit(3)`, `abort`
## on Windows, an unhandled Defect), or a kill after `nativeBoundMs` without
## the child writing a line.
import std/[unittest, os, osproc, strutils, sets, tables, times]
import nelli/engine/markers

const
  childEnv* = "NELLI_NATIVE_CHILD"
  us = '\x1f'

# --- the host seam --------------------------------------------------------------
# The one place this module asks which host it runs on. Everything below speaks
# to the host through these procs and constants, so every host runs the same
# assertions and the same code; only the spawn primitive and how a death is
# read differ.
when defined(posix):
  import std/posix
  proc cExit(c: cint) {.importc: "_exit", header: "<unistd.h>", noreturn.}
  const
    nullDevice = "/dev/null"
    canFork = true
    faultIsSignal = true      ## a fault code is a signal number, not an OS exception
  proc muteErrorDialogs(): uint32 = 0
  proc restoreErrorDialogs(prev: uint32) = discard
  proc nimReportExit(rc: int): bool =
    ## Nim's own fatal-signal report ends the process with exit code 1.
    rc == 1
  proc faultCode(rc: int): int =
    ## The signal a shell-style exit `128 + n` stands for, else 0.
    if rc > 128 and rc - 128 <= 64: rc - 128 else: 0
  proc forkNow(): int = int(fork())
  proc reapNow(pid: int; block0: bool; rc: var int): bool =
    ## True once `pid` has ended, with its shell-style exit in `rc`.
    var status: cint
    let r = waitpid(Pid(pid), status, if block0: 0.cint else: WNOHANG)
    if r == Pid(pid):
      rc = if WIFSIGNALED(status): 128 + int(WTERMSIG(status))
           else: int(WEXITSTATUS(status))
      return true
    r < 0
  proc killNow(pid: int) = discard kill(Pid(pid), SIGKILL)
else:
  proc cExit(c: cint) {.importc: "_exit", header: "<stdlib.h>", noreturn.}
  proc ncSetErrorMode(mode: uint32): uint32
    {.importc: "SetErrorMode", stdcall, dynlib: "kernel32".}
  const
    nullDevice = "NUL"
    canFork = false
    faultIsSignal = false
  proc muteErrorDialogs(): uint32 =
    ## No crash dialog (SEM_FAILCRITICALERRORS | SEM_NOGPFAULTERRORBOX): a
    ## child's fault ends it instead of waiting for a click.
    ncSetErrorMode(0x0001'u32 or 0x0002'u32)
  proc restoreErrorDialogs(prev: uint32) = discard ncSetErrorMode(prev)
  proc nimReportExit(rc: int): bool = true
  proc faultCode(rc: int): int =
    ## An NT status with the error bits set is an OS exception; its code is `rc`.
    if (cast[uint32](int32(rc)) and 0xC0000000'u32) == 0xC0000000'u32: rc else: 0
  proc forkNow(): int = -1
  proc reapNow(pid: int; block0: bool; rc: var int): bool = true
  proc killNow(pid: int) = discard

let inProc = getEnv("NELLI_NATIVE_INPROC").len > 0
  ## Debugging and A/B timing only: run every native side in this process, as
  ## before INT-114. A crash then ends the suite.

var
  nativeBoundMs* = 20_000
    ## A child that writes no line for this long, once its native work began,
    ## is killed and its pin is judged as a hang. A suite that plants a hang
    ## lowers it.
  nativeSetupBoundMs* = 600_000
    ## The same, before the native work began (the child re-runs the test up
    ## to its pin, walker claim included).

# --- which pin is running -----------------------------------------------------

type PinTrack = ref object of OutputFormatter

var
  curSuite, curTest: string
  curOcc, curOrd: int
  occCount: CountTable[string]
  entered: bool    ## a pin was entered and not yet judged (parent)
  skipping: bool   ## child: this pin is not the target
  childOn: bool
  childSuite, childTest, childMode: string
  childOcc, childOrd: int
  childOut: File
  childTarget: bool

method suiteStarted*(f: PinTrack, suiteName: string) {.gcsafe.} =
  {.cast(gcsafe).}: curSuite = suiteName
method suiteEnded*(f: PinTrack) {.gcsafe.} =
  {.cast(gcsafe).}: curSuite = ""
method testStarted*(f: PinTrack, testName: string) {.gcsafe.} =
  {.cast(gcsafe).}:
    curTest = testName
    let key = curSuite & $us & testName
    curOcc = occCount.getOrDefault(key)
    occCount.inc key
    curOrd = 0
method testEnded*(f: PinTrack, testResult: TestResult) {.gcsafe.} =
  {.cast(gcsafe).}: curTest = ""

proc escape(s: string): string =
  for c in s:
    case c
    of '\\': result.add "\\\\"
    of '\n': result.add "\\n"
    of '\r': result.add "\\r"
    else: result.add c

proc unescape(s: string): string =
  var i = 0
  while i < s.len:
    if s[i] == '\\' and i + 1 < s.len:
      inc i
      case s[i]
      of 'n': result.add '\n'
      of 'r': result.add '\r'
      else: result.add s[i]
    else: result.add s[i]
    inc i

proc nativeChildActive*(): bool = childOn
proc nativeChildTarget*(): bool = childOn and childTarget
proc nativeChildSkips*(): bool = childOn and skipping
proc nativeChildMode*(): string = childMode

proc emit*(tag: char; s = "") =
  childOut.write(tag & escape(s) & "\n")
  childOut.flushFile()

template pinMark*(input: untyped) =
  ## Domain runs: the value about to run, written before it runs.
  if nativeChildTarget() and nativeChildMode() == "D": emit('M', input)

proc hitSink(name: string; depth: int) {.nimcall, gcsafe.} =
  {.cast(gcsafe).}: emit('L', name)

proc nativeChildBegin*() =
  ## The target pin's native work begins (child).
  emit('S')
  if childMode == "W": symexHitSink = hitSink

proc nativeChildEnd*() {.noreturn.} =
  emit('Z')
  cExit(0)

proc nativeChildMain*(body: proc () {.closure.}) {.noreturn.} =
  ## The child's whole job: the native side `body`, its outcome streamed.
  nativeChildBegin()
  try:
    body()
  except CatchableError, Defect:
    emit('E', $getCurrentException().name & $us & getCurrentExceptionMsg())
  nativeChildEnd()

proc pinEnter*(): bool =
  ## Counts a pin in. True when the pin's walker claim is to be evaluated:
  ## always in the parent; in a child only for the named pin, and only when it
  ## replays a witness (a domain run needs no verdict).
  inc curOrd
  entered = not inProc
  if not childOn: return true
  childTarget = childSuite == curSuite and childTest == curTest and
                childOcc == curOcc and childOrd == curOrd
  skipping = not childTarget
  childTarget and childMode == "W"

proc pinTake*(): bool =
  ## True once per entered pin: its native side is run in a child.
  result = entered
  entered = false

# --- the child's side -------------------------------------------------------------

proc initChild() =
  let raw = getEnv(childEnv)
  if raw.len == 0: return
  delEnv(childEnv)
  let f = raw.split(us)
  if f.len != 8: return
  childOn = true
  childSuite = f[0]; childTest = f[1]
  childOcc = parseInt(f[2]); childOrd = parseInt(f[3])
  childMode = f[4]
  childOut = open(f[5], fmAppend)
  discard stdout.reopen(nullDevice, fmWrite)
  discard stderr.reopen(f[6], fmWrite)

initChild()
addOutputFormatter(if childOn: newConsoleOutputFormatter(PRINT_NONE)
                   else: defaultConsoleFormatter())
addOutputFormatter(PinTrack())

# --- the parent's side ---------------------------------------------------------

type
  DeathKind* = enum
    dkNone, dkSignal, dkExit, dkOsException, dkTimeout
  Death* = object
    kind*: DeathKind
    code*: int
    err*: string
  Trace* = object
    started*, finished*: bool
    marks*: seq[string]
    last*: string                 ## the last domain value that began
    hits*: HashSet[string]        ## label hits streamed (replay)
    finalHits*: HashSet[string]
    raised*: string
    rejected*: bool
    found*: string
    error*: string                ## the native side raised in the child
    unreached*: bool              ## a re-exec child never got to the pin
    death*: Death

proc signalName(n: int): string =
  case n
  of 1: "SIGHUP"
  of 2: "SIGINT"
  of 4: "SIGILL"
  of 6: "SIGABRT"
  of 7: "SIGBUS"
  of 8: "SIGFPE"
  of 9: "SIGKILL"
  of 11: "SIGSEGV"
  of 13: "SIGPIPE"
  of 15: "SIGTERM"
  else: "signal"

proc describeDeathKind(d: Death): string

proc describeDeath*(d: Death): string =
  let tail = d.err.strip()
  (if tail.len > 0 and d.kind in {dkExit, dkOsException}:
     describeDeathKind(d) & " (stderr: " & tail[0 ..< min(tail.len, 400)] & ")"
   else: describeDeathKind(d))

proc describeDeathKind(d: Death): string =
  case d.kind
  of dkNone: "returned"
  of dkSignal: signalName(d.code) & " (signal " & $d.code & ")"
  of dkExit: "exit code " & $d.code
  of dkOsException: "OS exception 0x" & toHex(cast[uint32](int32(d.code)))
  of dkTimeout: "no progress for " & $nativeBoundMs & " ms (killed)"

proc classify(rc: int; err: string): Death =
  result.err = err
  # Nim's own report on a platform where the CRT maps the fault to a signal
  for (txt, n) in [("SIGSEGV: Illegal storage access", 11),
                   ("SIGFPE: Arithmetic error", 8),
                   ("SIGABRT", 6), ("SIGBUS", 7), ("SIGILL", 4)]:
    if txt in err and rc != 0 and nimReportExit(rc):
      result.kind = dkSignal; result.code = n; return
  let fault = faultCode(rc)
  if fault != 0:
    result.kind = if faultIsSignal: dkSignal else: dkOsException
    result.code = fault
    return
  result.kind = dkExit; result.code = rc

var childSeq = 0

proc parseTrace(path: string; t: var Trace) =
  let body = try: readFile(path) except IOError, OSError: ""
  for line in body.split('\n'):
    if line.len == 0: continue
    let p = unescape(line[1 .. ^1])
    case line[0]
    of 'S': t.started = true
    of 'M': t.last = p; t.marks.add p
    of 'L': t.hits.incl p
    of 'H': t.finalHits.incl p
    of 'R': t.raised = p
    of 'Q': t.rejected = true
    of 'F': t.found = p
    of 'E': t.error = p
    of 'Z': t.finished = true
    else: discard

proc runChild*(mode: string): Trace =
  ## Runs the entered pin's native side in a child (`mode` "W": replay its
  ## witness, "D": run its domain) and reports what it streamed and how it
  ## ended.
  inc childSeq
  let dir = getTempDir() / ("nelli-nc-" & $getCurrentProcessId() & "-" & $childSeq)
  createDir(dir)
  let outP = dir / "out"
  let errP = dir / "err"
  writeFile(outP, "")
  putEnv(childEnv, [curSuite, curTest, $curOcc, $curOrd, mode, outP, errP,
                    ""].join($us))
  var args: seq[string]
  if curTest.len > 0:
    args.add (if curSuite.len > 0: curSuite & "::" & curTest else: curTest)
  let prev = muteErrorDialogs()
  var p: Process
  try:
    p = startProcess(getAppFilename(), args = args, options = {poParentStreams})
  finally:
    delEnv(childEnv)
    restoreErrorDialogs(prev)
  var lastSize = -1'i64
  var lastProgress = epochTime()
  var poll = 1
  var timedOut = false
  while p.running:
    sleep(poll)
    if poll < 20: poll = poll * 2
    let sz = try: getFileSize(outP) except OSError, IOError: 0'i64
    if sz != lastSize:
      lastSize = sz
      lastProgress = epochTime()
    let bound = if sz > 0: nativeBoundMs else: nativeSetupBoundMs
    if (epochTime() - lastProgress) * 1000.0 > float(bound):
      timedOut = true
      break
  if timedOut: p.kill()
  let rc = p.waitForExit()
  let pid = p.processID
  p.close()
  parseTrace(outP, result)
  # the suite's module level names per-process scratch after its pid
  # (`k8a_gen_<pid>`): the child made one, and `_exit` ran no cleanup
  for kind, path in walkDir(getTempDir()):
    let n = path.extractFilename
    if n.endsWith("_" & $pid) or ("_" & $pid & "_") in n:
      try: (if kind == pcDir: removeDir(path) else: removeFile(path))
      except OSError: discard
  let err = try: readFile(errP) except IOError, OSError: ""
  removeDir(dir)
  let tail = if err.len > 1500: err[^1500 .. ^1] else: err
  if timedOut:
    result.death = Death(kind: dkTimeout, err: tail)
  elif result.finished:
    discard
  elif not result.started:
    result.unreached = true
  else:
    result.death = classify(rc, tail)

let useFork = canFork and getEnv("NELLI_NATIVE_REEXEC").len == 0

proc forkChild*(mode: string; body: proc () {.closure.}): Trace =
  ## Where the host can `fork`: the native side `body` in a forked copy of this
  ## process.
  inc childSeq
  let dir = getTempDir() / ("nelli-nc-" & $getCurrentProcessId() & "-" & $childSeq)
  createDir(dir)
  let outP = dir / "out"
  let errP = dir / "err"
  writeFile(outP, "")
  flushFile(stdout); flushFile(stderr)
  let pid = forkNow()
  if pid < 0: raiseOSError(osLastError())
  if pid == 0:
    childOn = true; childTarget = true; childMode = mode
    childOut = open(outP, fmAppend)
    discard stdout.reopen(nullDevice, fmWrite)
    discard stderr.reopen(errP, fmWrite)
    nativeChildMain(body)
  var rc = 0
  var lastSize = -1'i64
  var lastProgress = epochTime()
  var poll = 1
  var timedOut = false
  while not reapNow(pid, false, rc):
    sleep(poll)
    if poll < 20: poll = poll * 2
    let sz = try: getFileSize(outP) except OSError, IOError: 0'i64
    if sz != lastSize:
      lastSize = sz
      lastProgress = epochTime()
    let bound = if sz > 0: nativeBoundMs else: nativeSetupBoundMs
    if (epochTime() - lastProgress) * 1000.0 > float(bound):
      timedOut = true
      killNow(pid)
      discard reapNow(pid, true, rc)
      break
  parseTrace(outP, result)
  let err = try: readFile(errP) except IOError, OSError: ""
  removeDir(dir)
  let tail = if err.len > 1500: err[^1500 .. ^1] else: err
  if timedOut:
    result.death = Death(kind: dkTimeout, err: tail)
  elif result.finished:
    discard
  else:
    result.death = classify(rc, tail)

proc runNative*(mode: string; body: proc () {.closure.}): Trace =
  ## The native side `body` of the entered pin, in a child (`mode` "W" or
  ## "D"): forked where that is possible, else the re-exec of this binary.
  if useFork: forkChild(mode, body) else: runChild(mode)
