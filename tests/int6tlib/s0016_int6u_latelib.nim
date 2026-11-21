## RFC-0016 CR4-H1 (round 3 review). A template whose body names two helpers
## this module does not declare: they bind where the template is instantiated.
template aliasOff*(body: untyped) =
  hookOnZ()
  body
  hookOffZ()
