## RFC-0016 CR4-H1 (round 4 review, R4A-1 / R4B-1). The injection is two
## instantiations deep: `viaTwo` calls the template-defining template of a
## module this one does not re-export, and is itself called at the module's
## level, so `pushyR4` is this module's export. An importer sees `viaTwo`
## and `pushyR4`, never `defPushR4`.
import ./s0016_int6u_defr4
template viaTwo*() = defPushR4()
viaTwo()
