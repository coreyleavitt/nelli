## RFC-0016 W4: `tsymex_0016_w4_getcheckopts` with `-d:nelliScanCheckOptions` (its `.nim.cfg`), which
## forces `check_options.compilerCheckOptions` false: the compiler-API suite on the scan fallback.
## On a toolchain with `macros.getCheckOptions` this keeps the fallback's
## branches covered; without it the twin is the original.
include ./tsymex_0016_w4_getcheckopts
