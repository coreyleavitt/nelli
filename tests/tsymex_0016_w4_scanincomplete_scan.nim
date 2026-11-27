## RFC-0016 W4: `tsymex_0016_w4_scanincomplete` with `-d:nelliScanCheckOptions` (its `.nim.cfg`), which
## forces `check_options.compilerCheckOptions` false: the incomplete-scan suite on the scan fallback.
## On a toolchain with `macros.getCheckOptions` this keeps the fallback's
## branches covered; without it the twin is the original.
include ./tsymex_0016_w4_scanincomplete
