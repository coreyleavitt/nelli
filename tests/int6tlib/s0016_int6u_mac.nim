## RFC-0016 CR4-H1 (round 4 review, R4A-3 / R4B-2). Macros whose output
## defines a pushing template at this module's level, none of whose text
## names a template, a macro or a parser: a `quote do` call, a `newCall` of
## an identifier, a `newCall` of a bound symbol, and a body passed through
## with the definition written in the call's block. A macro's output is never
## read, so a module that calls one at its module level may define any name.
import std/macros
import ./s0016_int6u_defr4c

macro runDefQ*(): untyped =
  result = quote do:
    defPushQ()

macro runDefN*(): untyped =
  result = newCall(ident"defPushN")

macro runDefS*(): untyped =
  result = newCall(bindSym"defPushS")

macro passBody*(body: untyped): untyped = body

runDefQ()
runDefN()
runDefS()
passBody:
  template pushyP*(body: untyped) =
    {.push rangeChecks: off.}
    body
    {.pop.}
