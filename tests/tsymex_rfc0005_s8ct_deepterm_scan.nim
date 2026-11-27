## RFC-0016 W4: `tsymex_rfc0005_s8ct_deepterm` with `-d:nelliScanCheckOptions` (its `.nim.cfg`), which
## forces `check_options.compilerCheckOptions` false: an SND-13 re-pin on the scan fallback.
## On a toolchain with `macros.getCheckOptions` this keeps the fallback's
## branches covered; without it the twin is the original.
include ./tsymex_rfc0005_s8ct_deepterm
