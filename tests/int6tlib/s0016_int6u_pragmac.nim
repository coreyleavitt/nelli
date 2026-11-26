## RFC-0016 CR4-H1 (round 5). A macro pragma: applied to a routine definition
## at a module's level, it rewrites the definition where it stands, and its
## output, never read, may define anything beside it. This one hands the
## definition back with a call of a template-defining template it binds here
## (`bindSym`): no text of the macro, nor any module the test imports, holds
## the definition of the template the module then calls.
import std/macros
import ./s0016_int6u_defr4p

macro alsoDefines*(def: untyped): untyped =
  newStmtList(def, newCall(bindSym"defPushPrag"))
