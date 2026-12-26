## RFC-0016 WIN-E. On Windows a replay child that dies of an allocation the
## job's memory limit refused, under `-d:useMalloc`, ends with
## STATUS_ACCESS_VIOLATION (0xC0000005): the same fault a SUT's own nil
## dereference ends it with, so it is run-dependent (`windowsAllocFailure`,
## which `signalledFromOutside` answers with where there is no POSIX signal).
## Platform-neutral, so Linux pins what the Windows leg of
## `tsymex_0016_replay3_oom_malloc` exercises.
import std/unittest
import nelli/smt/replayproc
import nelli/smt/canonicalize
import std/strutils

proc child(e: ReplayEnding; code: int): ReplayChild =
  ReplayChild(ending: e, code: code)

suite "WIN-E: a Windows access violation under useMalloc":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 1007

  test "run-dependent under -d:useMalloc":
    check windowsAllocFailure(child(reSignalled, 0xC0000005), true)

  test "the program's own under Nim's allocator (its hook reports the limit)":
    check not windowsAllocFailure(child(reSignalled, 0xC0000005), false)

  test "another system exception code is the program's":
    check not windowsAllocFailure(child(reSignalled, 0xC0000094), true)  # int divide by zero
    check not windowsAllocFailure(child(reSignalled, 0xC00000FD), true)  # stack overflow

  test "an exit with that number, or no ending, is not a fault":
    check not windowsAllocFailure(child(reExited, 0xC0000005), true)
    check not windowsAllocFailure(child(reFinished, 0), true)
