## RFC-0016 CR4-H1 (round 4 review, R4A-4; pinned in round 6). One member of
## an import cycle the scan sees and the compiler does not: this module
## imports `s0016_int6u_cycb`, whose text imports this one under a `when` the
## compiler decides false and the scan cannot decide (every branch may be
## compiled: fail closed). The scope built while the other is active meets
## it open ("an import cycle through ...").
import ./s0016_int6u_cycb
export s0016_int6u_cycb
let cycSeedA* = 1
