## RFC-0016 CR4-H1 (round 3 review). A template that names a pushing
## template as a value, not as a call.
import ./s0016_int6u_exprhook
template viaExpr*(body: untyped) =
  discard hookOnE
  body
  hookOffE()
