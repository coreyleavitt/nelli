## RFC-0005 S8ca -- the native stack the walker runs on.
##
## `walk` recurses natively once per inlined call, and one level costs tens
## of kilobytes (measured on the Linux/podman debug build, in
## `tsymex_rfc0005_s8ca_stack`'s header). `maxCallDepth` bounds that depth by
## a count, which cannot know the frame size of the backend (cpp's frames
## are larger than c's) or the size of the stack (8 MB for a Linux main
## thread, 2 MB for a Nim `createThread`; on Windows the solve runs on a
## 16 MB fiber, `runOnBigStack`, and on Linux a 16 MB `makecontext` stack). This module reads the second
## directly from the OS, so the walker can decline in-band (`walk`'s
## `isCall` arm) before the stack runs out instead of taking the process
## down with a SIGSEGV.
##
## The bounds are cached per thread and read again when the stack pointer
## leaves them (a new fiber). On a platform this module has no query for,
## or a stack pointer outside what the OS reports, `nativeStackLeft` is
## `high(int)`: the stack is not measured there and `maxCallDepth` alone
## bounds the walk, as before S8ca.

from ./buildprofile import buildSemantics   ## RFC-0016 W1-c1b

when defined(windows):
  proc getCurrentThreadStackLimits(low, high: ptr uint) {.
    importc: "GetCurrentThreadStackLimits", stdcall, dynlib: "kernel32".}
elif defined(macosx):
  import std/posix
  proc pthread_get_stackaddr_np(t: Pthread): pointer {.
    importc, header: "<pthread.h>".}
  proc pthread_get_stacksize_np(t: Pthread): csize_t {.
    importc, header: "<pthread.h>".}
elif defined(linux):
  import std/posix
  proc pthread_getattr_np(t: Pthread; attr: ptr Pthread_attr): cint {.
    importc, header: "<pthread.h>".}

var stackLowCache {.threadvar.}: uint
  ## The lowest usable address of the stack the thread is on (the stack
  ## grows down on every platform this module measures); 0 when unknown.
var stackHighCache {.threadvar.}: uint
  ## Its highest address. A thread may run on more than one stack: on
  ## Windows the walk runs on a fiber with its own 16 MB stack, one per
  ## solve (`runSymexWithBigStack`), and the OS reports the bounds of the
  ## stack the thread is on now. The cache is read again whenever the
  ## stack pointer is outside it.

proc readStackBounds(): tuple[low, high: uint] =
  ## The OS's record of the current stack, (0, 0) when unknown.
  when defined(windows):
    var lo, hi: uint
    getCurrentThreadStackLimits(addr lo, addr hi)
    (lo, hi)
  elif defined(macosx):
    let t = pthread_self()
    let top = cast[uint](pthread_get_stackaddr_np(t))
    (top - uint(pthread_get_stacksize_np(t)), top)
  elif defined(linux):
    var attr: Pthread_attr
    if pthread_getattr_np(pthread_self(), addr attr) != 0: return (0'u, 0'u)
    var base: pointer
    var size: int
    let rc = pthread_attr_getstack(addr attr, base, size)
    discard pthread_attr_destroy(addr attr)
    if rc != 0: (0'u, 0'u)
    else: (cast[uint](base), cast[uint](base) + uint(size))
  else:
    (0'u, 0'u)

proc nativeStackPointer*(): uint {.noinline.} =
  ## An address in the caller's frame region: the stack pointer, to within
  ## this one small frame.
  var marker: int
  result = cast[uint](addr marker)
  # Keep `marker` on the stack: an address taken and returned is enough.

const nimCallDepthLimit {.intdefine.} = 2000
  ## The limit in Nim's `nimFrame` (`system/excpt.nim`, the same define): a
  ## build with stack traces ends the process at this many nested frames.

proc nimFramesLeft*(): int =
  ## RFC-0005 batch 9. The frames Nim's call depth check leaves below the
  ## current one, `high(int)` in a build with no stack traces (no check).
  when buildSemantics.stackTrace:
    let f = getFrame()
    if f == nil: nimCallDepthLimit
    else: nimCallDepthLimit - int(f.calldepth)
  else:
    high(int)

proc nativeStackLeft*(): int =
  ## Bytes of native stack below the current frame on this thread;
  ## `high(int)` where the stack is not measured.
  let sp = nativeStackPointer()
  if sp < stackLowCache or sp >= stackHighCache:
    (stackLowCache, stackHighCache) = readStackBounds()
  if stackLowCache == 0'u or sp < stackLowCache or sp >= stackHighCache:
    return high(int)
  int(sp - stackLowCache)

const replayScrubChunk = 2048
  ## `int`s per chunk of `scrubStackBelow` (16 KB), small enough that one
  ## frame never outruns a guard page.
const replayScrubBytes = 256 * 1024
  ## RFC-0016 INT-43 slice 5. How far below the replay child's frame the
  ## precondition reaches. The routine under test is arbitrary, so its frame
  ## cannot be known here; the model's own measure is the S8ca figure above
  ## (one walker level costs tens of kilobytes), and the replayed routine's
  ## frames plus the calls it makes before the read of an unwritten slot are
  ## a small multiple of that. 256 KB is the child's reach, capped by the
  ## stack that is left (`scrubStackBelow`).

proc scrubChunks(n: int) {.noinline.} =
  var a {.volatile.}: array[replayScrubChunk, int]
  var i {.volatile.} = 0
  while i < a.len:
    a[i] = 0
    inc i
  i = 0 # precaution only; see `scrubStackTail`
  if n > 1: scrubChunks(n - 1)

proc scrubStackBelow*() {.noinline.} =
  ## RFC-0016 INT-43 slice 5. Zeroes the stack below the caller, where the
  ## routine under test's frames are about to land, so a read of a slot the
  ## routine never wrote sees zero by construction. The replay child calls it
  ## once, right before it binds the witness and calls the routine: its own
  ## stack beneath that point holds whatever the host's earlier work left
  ## there (the walk's frames, on the engine's stack), and a witness that
  ## claims an indeterminate read is only confirmed if the slot reads the
  ## value the model chose (zero). Without this the confirmation depended on
  ## the host's stack layout and was refuted on some runners.
  let left = nativeStackLeft()
  let want = replayScrubBytes
  let chunkBytes = replayScrubChunk * sizeof(int)
  # Keep at least half of what is left, and 64 KB, untouched.
  let room = if left == high(int): want else: min(want, max(0, left div 2 - 65536))
  let n = room div chunkBytes
  if n > 0: scrubChunks(n)

proc scrubStackTail() {.noinline.} =
  ## The words `scrubStackBelow`'s own frame, and the first chunk's, leave
  ## behind are not zero (locals, saved registers), and they sit exactly where
  ## the routine's frame lands. This frame holds nothing but zeros, so
  ## called right after it the region reads zero from the caller's frame
  ## down.
  ## The loop counter is reset to zero at the end as a precaution, and the
  ## reset has no observable effect in the suites' build: the counter is a
  ## volatile stack slot, and in the generated C (`-O0`) it sits at the LOW
  ## end of this frame (rbp-0x2008, below the array, which ends at rbp), 8 KB
  ## under the caller. The first slot a routine's own frame uses (rbp-8) is
  ## array, already zero, and a routine with a frame of 8 KB or more would
  ## also meet this frame's TFrame record (rbp-0x2040), which is not zero.
  ## `tsymex_0016_int43_s5_scrub` pins the first slot reading zero; removing
  ## the reset leaves it and `w1d3_undefined` green. It costs one store.
  var a {.volatile.}: array[replayScrubChunk div 2, int]
  var i {.volatile.} = 0
  while i < a.len:
    a[i] = 0
    inc i
  i = 0

template scrubReplayStack*() =
  ## RFC-0016 INT-43 slice 5. Two calls, in the caller's own frame, so that
  ## nothing the scrub itself writes survives under the caller.
  scrubStackBelow()
  scrubStackTail()

proc nativeStackCapacity*(): int =
  ## RFC-0016 WIN-H2. The size in bytes of the stack the thread is on now,
  ## 0 where it is not measured. `runOnBigStack` (runtime.nim) reads it to
  ## tell a caller that is already on a stack as large as its own.
  let sp = nativeStackPointer()
  if sp < stackLowCache or sp >= stackHighCache:
    (stackLowCache, stackHighCache) = readStackBounds()
  if stackLowCache == 0'u or sp < stackLowCache or sp >= stackHighCache:
    return 0
  int(stackHighCache - stackLowCache)

proc adoptStackBounds*(low, high: uint) =
  ## RFC-0016 WIN-H2. The engine's own stack (`runOnBigStack`, POSIX): the OS
  ## reports the thread's original stack, not a `makecontext` one, so the
  ## trampoline names the bounds of the stack it switches to.
  stackLowCache = low
  stackHighCache = high

proc forgetStackBounds*() =
  ## Back on the original stack: the next query reads the OS's record again.
  stackLowCache = 0'u
  stackHighCache = 0'u

# RFC-0016 S8ck-r (INF-04): this module's per-thread state goes back to
# default on `releaseSymexThreadState` (src/nelli/thread_state.nim), so
# a thread that exits leaks none of it. A threadvar added to this module
# is named here, or tsymex_0016_s8ckr_threadstate_audit fails.
import ../thread_state

proc releaseThreadState() {.nimcall, gcsafe, raises: [].} =
  releaseToDefault(stackLowCache, stackHighCache)

registerThreadStateRelease(releaseThreadState)
