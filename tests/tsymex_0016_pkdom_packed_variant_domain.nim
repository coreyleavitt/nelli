## PKDOM: the toolchain defect that keeps a `{.packed.}` variant object out
## of native replay.
##
## Nim's C codegen emits a packed variant as
## `struct __attribute__((packed)) Pk { NU8 k; union { .. }; }` and leaves the
## anonymous union of the `case` part unpacked. Nim's own `sizeof(Pk)` is the
## packed 6, C's is 9. The seq runtime (`seqs_v2`) allocates `sizeof(T) * n`
## by Nim's figure while C indexes `data[i]` at a stride of 9, so every
## `seq[Pk]` of more than a few elements writes past its block. The native
## judge (`pinFind`) must build a `seq` of a formal's type for its generated
## domain, so a packed-variant formal cannot be replayed natively: the
## prc53c/d/e overlays decline those checks (`# k9d-witness:`) and cite this
## pin.
##
## The defect is the gcc/clang spelling only. Under `--cc:vcc` Nim emits
## `#pragma pack(push, 1)` around the whole struct, which packs the union too,
## so C's `sizeof` is 6 there and agrees with Nim's (fuzzer-msvc, run
## 51493468108). That branch pins the agreement, so a vcc codegen that stops
## packing the union fails here as well.
##
## This suite is a tripwire. When it fails, Nim and C agree on the size: the
## patched toolchain has shipped, and the prc53c/d/e declines must be
## converted to `pinFind`.
import std/unittest

type
  K = enum kA, kB, kC
  Pk {.packed.} = object
    case k: K
    of kA: i: uint32
    of kB:
      b: uint8
      c: uint32
    of kC: discard

proc cSizeof[T](x: T): int =
  ## C's `sizeof` of `T`, read through a value so no mangled name is spelled.
  {.emit: [result, " = (NI)sizeof(", x, ");"].}

suite "PKDOM: the packed variant size defect (Nim codegen, pinned)":
  test "Nim and C disagree on sizeof of a packed variant (the unpacked " &
       "anonymous union; pinned until the patched toolchain ships)":
    var v = Pk(k: kA, i: 1)
    let nimSize = sizeof(Pk)
    let cSize = cSizeof(v)
    checkpoint "Nim sizeof(Pk) = " & $nimSize & ", C sizeof = " & $cSize
    check nimSize == 6
    when defined(vcc):
      check cSize == 6
    else:
      check cSize == 9
    if cSize == nimSize and not defined(vcc):
      checkpoint "Nim codegen defect fixed: C now packs the anonymous union " &
        "of a packed variant, so the toolchain is patched. Flip this pin and " &
        "convert the prc53c/d/e k9d-witness declines to pinFind"
