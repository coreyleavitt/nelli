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
## The defect is gcc/clang's: they emit `__attribute__((packed))` on the
## struct only. MSVC emits `#pragma pack(push, 1)`, which packs the union too,
## so under vcc C's `sizeof` is Nim's 6 and there is no defect to pin (MSVC
## runs 51565190527 and 51493468108 printed `C sizeof = 6`). The expected C
## size is therefore keyed on the C compiler family, not on the platform.
## That branch pins the agreement, so a vcc codegen that stops packing the
## union fails here as well.
##
## This suite is a tripwire. When it fails, Nim and C agree on the size: the
## patched toolchain has shipped, and the prc53c/d/e declines must be
## converted to `pinFind`.
import std/unittest
import nelli/smt/buildprofile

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
    check cSize == (if buildProvenance.ccFamily == ccVcc: 6 else: 9)
    if cSize == nimSize and buildProvenance.ccFamily != ccVcc:
      checkpoint "Nim codegen defect fixed: C now packs the anonymous union " &
        "of a packed variant, so the toolchain is patched. Flip this pin and " &
        "convert the prc53c/d/e k9d-witness declines to pinFind"
