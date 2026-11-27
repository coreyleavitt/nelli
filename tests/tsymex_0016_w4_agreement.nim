## RFC-0016 W4: the compiler's check options against the text scan's, where
## both read. `tsymex_0016_w4_getcheckopts` holds the shapes only the
## compiler places; this suite holds the shapes BOTH place and compares them
## exactly (`agrees` there accepted any scan decline, so it compared two
## routines). On the toolchain with `macros.getCheckOptions`:
##
## - the compiler's exact sets, per routine kind: a proc, a method, a
##   converter, an inline and a closure iterator, a lambda, a generic and its
##   instance, a proc whose own body pushes (the symbol's options are its
##   declaration's; the body's push is the parser's region; the statement
##   form `{.rangeChecks: off.}` is no pragma inside a body, Nim rejects it,
##   so it is read at the module's level alone, `checksOffA`), and
##   two stdlib routines (one plain, one under strutils' `{.push checks: off.}`);
## - the agreement: for a plain routine, one under a written push, one under
##   nested pushes, one after an inner pop, and one under a statement-form
##   `{.checks: off.}`, the scan reads the position whole and its one reading
##   IS the compiler's set.
##
## Walker version floor: 504.
import std/[unittest, strutils, macros]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/check_options
import ./s8cu_helpers

{.experimental: "dynamicBindSym".}

type R = range[0 .. 10]

# --- the positions both readings place ---------------------------------------
proc plainA(v: int) = discard int(R(v))

{.push rangeChecks: off.}
proc pushedA(v: int) = discard int(R(v))
{.push boundChecks: off.}
proc nestedA(v: int) = discard int(R(v))
{.pop.}
proc innerPoppedA(v: int) = discard int(R(v))
{.pop.}

{.push rangeChecks: on.}   # a frame for the statement form to be popped with
{.checks: off.}
proc checksOffA(v: int) = discard int(R(v))
{.pop.}
proc restoredA(v: int) = discard int(R(v))

# --- the kinds the compiler places --------------------------------------------
type Base = ref object of RootObj
method methA(b: Base; v: int): int {.base.} = int(R(v))

type Wrap = object
  v: int
converter convA(w: Wrap): int = int(R(w.v))

iterator iterA(n: int): int =
  yield int(R(n))

iterator citerA(n: int): int {.closure.} =
  yield int(R(n))

{.push rangeChecks: off.}
proc genA[T](v: T) = discard T(R(v))
{.pop.}

proc ownPushA(v: int) =
  {.push rangeChecks: off.}
  discard int(R(v))
  {.pop.}

const base = everyOption - defaultOff
  ## The build's defaults: every check but the float ones, and `assert`.

when compilerCheckOptions:
  macro cc(fn: typed): untyped =
    ## The compiler's set for `fn`: a routine symbol, a call (its callee: a
    ## generic's instance), or a lambda as written.
    var n = fn
    if n.kind in {nnkCall, nnkCommand} and n.len > 0: n = n[0]
    let impl = if n.kind == nnkSym: n.getImpl else: n
    newLit(compilerChecks(impl))

  macro ccOf(name: static string): untyped =
    ## `cc` by name, for a routine that is no expression (an inline iterator).
    var s = bindSym(name)
    if s.kind in {nnkOpenSymChoice, nnkClosedSymChoice}: s = s[0]
    newLit(compilerChecks(s.getImpl))

  type Agreement = tuple
    on: set[CheckOption]
    maybeOn, maybeOff: set[CheckOption]
    leaked: set[CheckOption]
    why, unreadable: string

  macro agreement(fn: typed): untyped =
    let impl = fn.getImpl
    beginCheckOptionRun()
    let pos = scannedPosition(impl)
    let a: Agreement = (compilerChecks(impl), pos.st.maybeOn, pos.st.maybeOff,
                        pos.leaked, pos.why, pos.unreadable)
    newLit(a)

  template exact(name: untyped; want: set[CheckOption]) =
    ## Both read the position, the scan's one reading is the compiler's set.
    test astToStr(name):
      let a = agreement(name)
      checkpoint $a
      check a.why.len == 0
      check a.unreadable.len == 0
      check a.leaked == set[CheckOption]({})
      check a.on == want
      check a.maybeOn == want
      check a.maybeOff == everyOption - want

suite "W4 agreement: version floor":
  test "the walker is at or past the order rule's openers by shape":
    check parseInt(symexWalkerVersion) >= 504

suite "W4 agreement: the natives":
  test "the positions run as written":
    check coRange in buildSemantics.checks
    check native(plainA(300)) == "RangeDefect"
    check native(pushedA(300)) == "ran"
    check native(nestedA(300)) == "ran"
    check native(innerPoppedA(300)) == "ran"
    check native(checksOffA(300)) == "ran"
    check native(restoredA(300)) == "RangeDefect"
    check native(genA(300)) == "ran"
    check native(ownPushA(300)) == "ran"

when compilerCheckOptions:
  suite "W4 agreement: the compiler's exact sets, per routine kind":
    test "a method":
      check cc(methA) == base
    test "a converter":
      check cc(convA) == base
    test "an inline iterator":
      check ccOf("iterA") == base
    test "a closure iterator":
      check cc(citerA) == base
    test "a lambda, as written":
      check cc(proc (v: int): int = int(R(v))) == base
      {.push rangeChecks: off.}
      check cc(proc (v: int): int = int(R(v))) == base - {coRange}
      {.pop.}
    test "a generic's instance takes the definition's options":
      check cc(genA(3)) == base - {coRange}
    test "a proc whose body pushes keeps its declaration's options":
      check cc(ownPushA) == base
    test "a stdlib routine, plain":
      check ccOf("toUpperAscii") == base
    test "a stdlib routine under strutils' push checks: off":
      check ccOf("cmpIgnoreStyle") == set[CheckOption]({})

  suite "W4 agreement: the scan's one reading is the compiler's set":
    exact(plainA, base)
    exact(pushedA, base - {coRange})
    exact(nestedA, base - {coRange, coBound})
    exact(innerPoppedA, base - {coRange})
    exact(checksOffA, set[CheckOption]({}))
    exact(restoredA, base)
