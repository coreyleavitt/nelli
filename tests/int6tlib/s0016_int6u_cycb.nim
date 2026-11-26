## RFC-0016 CR4-H1 (round 4 review, R4A-4; pinned in round 6). The other
## member of the scan-level import cycle: see `s0016_int6u_cyca`. The `when`
## is false for the compiler (no recursive module dependency) and undecided
## for the scan (`sizeof` is no `defined` atom), so the scan reads the
## import. `cycWrap` pushes nothing: a routine in its block is read even
## through the cycle.
when sizeof(int) == 3:
  import ./s0016_int6u_cyca
let cycSeedB* = 1
template cycWrap*(body: untyped) =
  ## Pushes nothing. (A one-line `= body` hands a lone statement the call's
  ## line, which the text check declines as a disk/compiler mismatch.)
  body
