## RFC-0016 W4 round 11 -- an import's `{.all.}` names the same module as
## the import without it, in every form the parser gives it.
##
## The parser binds `{.all.}` to the last path component: `import std/sequtils
## {.all.}` is `Infix(/, std, PragmaExpr(sequtils, all))`, not a pragma around
## the path. Round 10 read the bracketed item `std/[sequtils {.all.}]`; the
## unbracketed form still fell through `includePathOf`, which reads no pragma,
## and so became a `?` target that opened the importing module's scope from
## its first lookup (tsymex_0016_int6x2_seqctr on the stock toolchain, through
## `s0016_int6x2_fakectr`'s `import std/sequtils {.all.}`). The pragma widens
## what is imported, never which module: each form here places as its plain
## twin does, with no `?` target and no unknown reason, and an alias with the
## pragma on it (`as sq {.all.}`) still names the module by `sq`.
import std/[unittest, strutils]
import nelli/smt/canonicalize
import nelli/smt/check_options
import nelli/smt/check_scan

const self = currentSourcePath()

proc targetsOf(text: string): seq[string] {.compileTime.} =
  let m = scanModuleText(self, text)
  for e in m.events:
    if not e.call: result.add e.targets

proc leakOf(text: string): seq[string] {.compileTime.} =
  for l in scanModuleText(self, text).importLeak: result.add l.name

# The forms, each paired with its plain twin.
const unbracketed = (targetsOf("import std/sequtils {.all.}\n"),
                     targetsOf("import std/sequtils\n"))
const bare = (targetsOf("import sequtils {.all.}\n"),
              targetsOf("import sequtils\n"))
const quoted = (targetsOf("import \"std/sequtils\" {.all.}\n"),
                targetsOf("import \"std/sequtils\"\n"))
const relative = (targetsOf("import ./s8cu_helpers {.all.}\n"),
                  targetsOf("import ./s8cu_helpers\n"))
const parent = (targetsOf("import ../tests/s8cu_helpers {.all.}\n"),
                targetsOf("import ../tests/s8cu_helpers\n"))
const aliasAfter = (targetsOf("import std/sequtils {.all.} as sq\n"),
                    targetsOf("import std/sequtils as sq\n"))
const aliasOn = (targetsOf("import std/sequtils as sq {.all.}\n"),
                 targetsOf("import std/sequtils as sq\n"))
const bracketed = (targetsOf("import std/[os, sequtils {.all.}]\n"),
                   targetsOf("import std/[os, sequtils]\n"))
const fromStmt = (targetsOf("from std/sequtils {.all.} import foo\n"),
                  targetsOf("from std/sequtils import foo\n"))
const listed = (targetsOf("import std/sequtils {.all.}, std/os\n"),
                targetsOf("import std/sequtils, std/os\n"))
const unknowns = (scanModuleText(self, "import std/sequtils {.all.}\n").unknown,
                  scanModuleText(self, "import sequtils {.all.}\n").unknown,
                  scanModuleText(self, "import ./s8cu_helpers {.all.}\n").unknown,
                  scanModuleText(self, "import std/sequtils as sq {.all.}\n").unknown)
const leak = leakOf("{.push overflowChecks: off.}\nimport std/sequtils {.all.}\n{.pop.}\n")

# The alias with the pragma on it, through the names reading (`moduleDefs`):
# `export sq` re-exports the module `sq` names. The text is read from a memory
# environment under this file's path (`parseStmt` wants a file that exists).
const aliasText = "import std/sequtils as sq {.all.}\nexport sq\n"
const aliasPlainText = "import std/sequtils as sq\nexport sq\n"
proc memExists(path: string): bool = path == self
proc memRead(path: string): string = aliasText
proc memReadPlain(path: string): string = aliasPlainText
proc memAnchor(path: string): string = path
const aliasDefs = moduleDefs(
  SourceEnv(exists: memExists, read: memRead, anchor: memAnchor), self)
const aliasPlain = moduleDefs(
  SourceEnv(exists: memExists, read: memReadPlain, anchor: memAnchor), self)

suite "RFC-0016 W4 round 11: an import's {.all.} names its module":
  test "unbracketed std/ path":
    check unbracketed[0] == unbracketed[1]
    check "?" notin unbracketed[0].join(" ")
    check unknowns == ("", "", "", "")
  test "bare name":
    check bare[0] == bare[1]
  test "quoted path":
    check quoted[0] == quoted[1]
  test "relative and parent paths":
    check relative[0] == relative[1]
    check parent[0] == parent[1]
    check "?" notin relative[0].join(" ")
  test "an alias after the pragma, and the pragma on the alias":
    check aliasAfter[0] == aliasAfter[1]
    check aliasOn[0] == aliasOn[1]
  test "bracketed item, from statement, and a comma list":
    check bracketed[0] == bracketed[1]
    check fromStmt[0] == fromStmt[1]
    check listed[0] == listed[1]
    check listed[0].len == 2
  test "a leak under a push lands on the module's name":
    check leak == @["sequtils"]
  test "the alias with the pragma on it re-exports the module":
    check aliasDefs.unknown == ""
    check aliasPlain.reexports.len == 1
    check aliasDefs.reexports == aliasPlain.reexports
    check aliasDefs.exportedNames.len == 0

suite "RFC-0016 W4 round 11: walker version":
  test "walker version floor >= 507":
    check parseInt(symexWalkerVersion) >= 507
