## RFC-0016 Wave 5 INV-1 (rows PRC-04, W-48, W-49): the decline inventory,
## generated from the code and not from memory.
##
## A DECLINE SITE is a place under `src/nelli/smt/` that names a
## `SymexErrorKind` member in a producing position: a `declineAtSite(kind, ..)`,
## `queueDegrade(kind, ..)`, `w.degrade(kind, ..)`, `halted(kind, ..)`,
## `refused[..](some(kind), ..)`, a `SymexErrorInfo(kind: ..)`, a default
## `kind = ..`, and so on. The rule is one of exclusion so that no producer
## idiom has to be listed (and a new one cannot slip past): every occurrence
## of a member name outside `errorkind.nim` is a site, except where the line
## READS a kind (`of <kind>`, `== <kind>`, `!= <kind>`, `in {<kind>..}`,
## `$<kind>`, `case ..`). Comments and string literals are dropped first. A
## `raise (ref Symex<X>Error)(..)` is a site of the kind that error type
## stands for (`errorTypeKind` below; the carrier `SymexClassifiedDegradeError`
## takes the literal `kind:` it is raised with, and a carrier raised with a
## computed kind re-raises one a counted site already produced).
##
## A site is keyed `file:routine:kind`, never by line, so the census survives
## edits. The routine is the nearest preceding column-0 `proc`, `func`,
## `template`, `iterator`, `method`, `converter` or `macro`; for a table or
## constant, the nearest column-0 `const`, `let`, `var` or `type` with the
## indent-2 name under it (`<const:name>`).
##
## Every key must have exactly one home, in this order:
##   row      an `open` or `never` work-list row whose `cells` name the kind's
##            `errorkind:<kind>` cell: the row owns the decline (an exact model
##            owed, or a recorded reason it stays);
##   cell     the kind's own universe cell is evidenced (it is not an unscoped
##            line of `tests/0016-allowlist/errorkind.txt`), so a decline pin
##            records the kind;
##   declines `tests/0016-allowlist/declines.txt`, `site<TAB>row<TAB>reason`:
##            the classified debt, each line owned by a real row id, with a
##            ceiling in ceilings.txt that only falls.
## The census fails on an unmapped key, on a stale or redundant `declines.txt`
## line (a site that no longer exists, or one a row or cell now covers), on a
## `declines.txt` line naming no row, and on a kind with no producing site at
## all (a member nothing produces is dead, HRV-05).
##
## The mapping is BY KIND: it proves every site has a recorded home, and that
## no site can be added without one. It does not pin each site on its own; the
## exact models still owed are the rows.
##
## W-48 (the harvest): every `HRV-nn` of `docs/rfc/0016-research/` must be a
## row id, an alias of a row, or named in the text of a row.
## W-49: a file:line cited by an open PRC, INT or AUD row must lie inside the
## cited file.
import std/[unittest, os, strutils, sequtils, sets, tables, algorithm]
import nelli/smt/errorkind
import ./rfc0016_ids
import ./worklist_toml

const
  root = currentSourcePath().parentDir() / ".."
  smtDir = "src/nelli/smt"
  declinesPath = root / "tests" / "0016-allowlist" / "declines.txt"
  errorkindPath = root / "tests" / "0016-allowlist" / "errorkind.txt"
  worklistPath = root / "docs" / "rfc-data" / "0016-worklist.toml"
  researchDir = root / "docs" / "rfc" / "0016-research"
  symvalRel = "src/nelli/smt/symval.nim"
  carrier = "SymexClassifiedDegradeError"

type SrcFile = tuple[path, text: string]  ## repo-relative, forward slashes

func errorTypeKind(t: string): string =
  ## The kind a raised engine error type stands for, from the doc comment of
  ## each type in `symval.nim` ("mapped to ... carrying a `<kind>` error").
  case t
  of "SymexUnsupportedOpError": "feUnsupportedOp"
  of "SymexUnsupportedStringOpError": "seUnsupportedStringOp"
  of "SymexUnsupportedRegexError": "seUnsupportedRegex"
  of "SymexZ3StringIncompleteError": "seZ3StringIncomplete"
  of "SymexNotInHandlerError": "eeNotInHandler"
  of "SymexOwnershipUnsupportedError": "heUnsupportedOwnership"
  of "SymexNestedSeqUnsupportedError": "seNestedSeqUnsupported"
  of "SymexUnsupportedTableValTypeError": "seUnsupportedTableValType"
  of "SymexUnsupportedSetCharInteropError": "seUnsupportedSetCharInterop"
  else: ""

proc isIdentCh(c: char): bool = c in IdentChars

proc codeOf(line: string): string =
  ## The line with string literals emptied and the comment dropped.
  var i = 0
  while i < line.len:
    let c = line[i]
    if c == '\'' and i + 2 < line.len and line[i + 1] == '"' and
       line[i + 2] == '\'':
      result.add "   "
      i += 3
    elif c == '"':
      result.add '"'
      inc i
      while i < line.len and line[i] != '"':
        if line[i] == '\\': inc i
        inc i
      result.add '"'
      inc i
    elif c == '#':
      return
    else:
      result.add c
      inc i

proc isConsumer(pre: string): bool =
  ## True when the member at the end of `pre` is read, not produced.
  let p = pre.strip(leading = false)
  for t in ["==", "!=", "$"]:
    if p.endsWith(t): return true
  for w in ["of", "in", "case"]:
    if p.endsWith(w) and (p.len == w.len or not isIdentCh(p[p.len - w.len - 1])):
      return true
  let b = p.rfind('{')
  if b >= 0 and '}' notin p[b .. ^1]:
    let before = p[0 ..< b].strip(leading = false)
    if before.endsWith("in"): return true
  false

proc routineName(l: string; kw: string): string =
  var i = kw.len
  while i < l.len and l[i] == ' ': inc i
  if i < l.len and l[i] == '`':
    let e = l.find('`', i + 1)
    return if e > i: l[i + 1 ..< e] else: ""
  while i < l.len and (isIdentCh(l[i]) or l[i] == '.'): result.add l[i]; inc i

proc owners(lines: seq[string]): seq[string] =
  ## The owner of every line (see the header).
  const routineKws = ["proc ", "func ", "template ", "iterator ", "method ",
                      "converter ", "macro "]
  const blockKws = ["const", "let", "var", "type"]
  var cur = "<module>"
  var blockKw = ""
  for l in lines:
    if l.len > 0 and l[0] notin {' ', '#', '\t'}:
      blockKw = ""
      var done = false
      for kw in routineKws:
        if l.startsWith(kw):
          cur = routineName(l, kw)
          done = true
          break
      if not done:
        for kw in blockKws:
          if l.startsWith(kw) and (l.len == kw.len or l[kw.len] in {' ', ':'}):
            blockKw = kw
            let rest = l[kw.len .. ^1].strip()
            var name = ""
            for c in rest:
              if isIdentCh(c): name.add c
              else: break
            cur = "<" & kw & (if name.len > 0: ":" & name else: "") & ">"
            done = true
            break
    elif blockKw.len > 0 and l.len > 2 and l.startsWith("  ") and
         l[2] notin {' ', '#'}:
      var name = ""
      for c in l[2 .. ^1]:
        if isIdentCh(c): name.add c
        else: break
      if name.len > 0: cur = "<" & blockKw & ":" & name & ">"
    result.add cur

proc declineSites*(files: seq[SrcFile]; kinds: HashSet[string]): seq[string] =
  ## The sorted, de-duplicated site keys.
  var seen = initHashSet[string]()
  for f in files:
    if not f.path.startsWith(smtDir & "/") or f.path.endsWith("/errorkind.nim"):
      continue
    let raw = f.text.splitLines()
    let code = raw.mapIt(codeOf(it))
    let own = owners(raw)
    for n, c in code:
      var i = 0
      while i < c.len:
        if isIdentCh(c[i]) and (i == 0 or not isIdentCh(c[i - 1])):
          var j = i
          while j < c.len and isIdentCh(c[j]): inc j
          let w = c[i ..< j]
          if w in kinds and not isConsumer(c[0 ..< i]):
            seen.incl f.path & ":" & own[n] & ":" & w
          i = j
        else: inc i
      # a raise of an engine error type
      let r = c.find("raise (ref ")
      if r >= 0:
        var j = r + "raise (ref ".len
        var t = ""
        while j < c.len and isIdentCh(c[j]): t.add c[j]; inc j
        if t == carrier:
          var window = ""
          for k in n .. min(n + 3, code.high): window.add code[k] & " "
          let at = window.find("kind:")
          if at >= 0:
            var k = at + 5
            while k < window.len and window[k] == ' ': inc k
            var kd = ""
            while k < window.len and (isIdentCh(window[k]) or window[k] == '.'):
              kd.add window[k]; inc k
            if kd in kinds: seen.incl f.path & ":" & own[n] & ":" & kd
        elif errorTypeKind(t).len > 0:
          seen.incl f.path & ":" & own[n] & ":" & errorTypeKind(t)
  for s in seen: result.add s
  result.sort()

func kindOfSite*(site: string): string = site[site.rfind(':') + 1 .. ^1]

type Homes* = object
  rowOf*: Table[string, string]   ## kind -> the open or never row naming its cell
  unevidenced*: HashSet[string]   ## kinds whose cell is an unscoped errorkind.txt line

proc homesOf*(w: Worklist; errorkindAllow: seq[Allow]): Homes =
  for r in w.rows:
    if r.stateWord notin ["open", "never"]: continue
    for c in r.list("cells"):
      if c.startsWith("errorkind:"):
        let k = c["errorkind:".len .. ^1]
        if k notin result.rowOf: result.rowOf[k] = r.id
  for a in errorkindAllow:
    if a.rows.len == 0 and a.key.startsWith("errorkind:"):
      result.unevidenced.incl a.key["errorkind:".len .. ^1]

type Tally* = tuple[sites, row, cell, declines: int]

proc inventory*(sites: seq[string]; h: Homes; allow: seq[Allow];
                w: Worklist; kinds: HashSet[string]): tuple[problems: seq[string],
                                                            tally: Tally] =
  var listed = initHashSet[string]()
  let have = sites.toHashSet
  var ids = initHashSet[string]()
  for r in w.rows: ids.incl r.id
  for a in allow:
    if a.key in listed: result.problems.add "duplicate declines.txt entry: " & a.key
    listed.incl a.key
    if a.key notin have:
      result.problems.add "stale declines.txt entry (the site no longer exists; remove the line): " & a.key
    if a.slice notin ids:
      result.problems.add "declines.txt entry " & a.key & ": \"" & a.slice &
        "\" is not a work-list row id (name the row that will remove it)"
    if a.reason.len == 0:
      result.problems.add "declines.txt entry " & a.key & " has no reason"
  result.tally.sites = sites.len
  for s in sites:
    let k = kindOfSite(s)
    if k in h.rowOf:
      inc result.tally.row
      if s in listed:
        result.problems.add "redundant declines.txt entry (row " & h.rowOf[k] &
          " owns kind " & k & "; remove the line): " & s
    elif k notin h.unevidenced:
      inc result.tally.cell
      if s in listed:
        result.problems.add "redundant declines.txt entry (cell errorkind:" &
          k & " is evidenced; remove the line): " & s
    elif s in listed:
      inc result.tally.declines
    else:
      result.problems.add "unmapped decline site (name a row whose cells hold errorkind:" &
        k & ", evidence the cell, or list it in tests/0016-allowlist/declines.txt): " & s
  var produced = initHashSet[string]()
  for s in sites: produced.incl kindOfSite(s)
  for k in kinds:
    if k notin produced:
      result.problems.add "SymexErrorKind member with no producing site (dead; HRV-05): " & k

# --- W-48: the HRV harvest ---------------------------------------------------

proc hrvIds*(text: string): HashSet[string] =
  var i = 0
  while true:
    i = text.find("HRV-", i)
    if i < 0: break
    var j = i + 4
    while j < text.len and text[j] in Digits: inc j
    if j > i + 4: result.incl text[i ..< j]
    i = j

proc hrvProblems*(research: HashSet[string]; w: Worklist): seq[string] =
  var named = initHashSet[string]()
  for r in w.rows:
    named.incl r.id
    for a in r.list("aliases"): named.incl a
    for _, v in r.str: named.incl hrvIds(v)
  var missing: seq[string]
  for h in research:
    if h notin named: missing.add h
  missing.sort()
  for h in missing:
    result.add h & " is in the research file and no row names it (a row id, an alias or its text)"

# --- W-49: stale cites of open rows ------------------------------------------

proc cites*(text: string): seq[tuple[file: string, a, b: int]] =
  ## `name.nim:12` and `name.nim:12-30` (a backtick or a path before the name).
  var i = 0
  while true:
    let e = text.find(".nim:", i)
    if e < 0: break
    var s = e
    while s > 0 and (isIdentCh(text[s - 1]) or text[s - 1] == '/'): dec s
    var j = e + 5
    var a = ""
    while j < text.len and text[j] in Digits: a.add text[j]; inc j
    var b = a
    if j + 1 < text.len and text[j] == '-' and text[j + 1] in Digits:
      b = ""
      inc j
      while j < text.len and text[j] in Digits: b.add text[j]; inc j
    if a.len > 0 and e > s:
      result.add (text[s ..< e + 4].split('/')[^1], parseInt(a), parseInt(b))
    i = max(j, e + 5)

proc citeProblems*(w: Worklist; lineCount: Table[string, int]): seq[string] =
  for r in w.rows:
    if r.get("state") != "open": continue
    let id = r.id
    if not (id.startsWith("PRC-") or id.startsWith("INT-") or id.startsWith("AUD-")):
      continue
    for f in ["title", "note", "evidence", "cause", "source"]:
      for c in cites(r.get(f)):
        if c.file notin lineCount: continue   # a name that is not one file of the tree
        if c.b > lineCount[c.file] or c.a > c.b:
          result.add id & " (" & f & "): " & c.file & ":" & $c.a & "-" & $c.b &
            " is outside the file (" & $lineCount[c.file] & " lines)"

proc collect(): seq[SrcFile] =
  for p in walkDirRec(root / smtDir):
    if not p.endsWith(".nim"): continue
    result.add (p.relativePath(root).replace('\\', '/'), readFile(p))
  result.sort(proc (a, b: SrcFile): int = cmp(a.path, b.path))

proc lineCounts(): Table[string, int] =
  ## Basename -> lines, for a name that is exactly one file of src/ or tests/.
  var seen = initCountTable[string]()
  var counts: Table[string, int]
  for sub in ["src", "tests"]:
    for p in walkDirRec(root / sub):
      if not p.endsWith(".nim"): continue
      let n = p.extractFilename
      seen.inc n
      counts[n] = readFile(p).countLines
  for n, c in counts:
    if seen[n] == 1: result[n] = c

proc allKinds(): HashSet[string] =
  for k in SymexErrorKind: result.incl $k

# =============================================================================

suite "RFC-0016 INV-1: the decline census (synthetic sources)":
  let kinds = toHashSet(["feUnsupportedOp", "feX", "seUnsupportedStringOp",
                         "eeNotInHandler"])
  proc one(text: string; path = "src/nelli/smt/m.nim"): seq[string] =
    declineSites(@[(path, text)], kinds)

  test "a producer is keyed by file, routine and kind, not by line":
    let a = one("proc lowerIt(x: int) =\n  decline(feUnsupportedOp, \"m\")\n")
    let b = one("\n\n\nproc lowerIt(x: int) =\n  let y = 1\n  decline(feUnsupportedOp, \"m\")\n")
    check a == @["src/nelli/smt/m.nim:lowerIt:feUnsupportedOp"]
    check a == b

  test "a read of a kind is not a site; a comment and a string are not code":
    check one("proc p() =\n  if k == feX: discard\n  case k\n  of feUnsupportedOp: discard\n").len == 0
    check one("proc p() =\n  if k in {feX, feUnsupportedOp}: discard\n  echo \"feX\" # feX\n").len == 0
    check one("proc p() =\n  r = feX\n") == @["src/nelli/smt/m.nim:p:feX"]

  test "several sites of one kind in one routine are one key; two routines are two":
    check one("proc a() =\n  f(feX)\n  g(feX)\nproc b() =\n  f(feX)\n").len == 2

  test "a table is owned by its constant, errorkind.nim is not scanned":
    check one("const\n  rowsA = [x(feX)]\n  rowsB = [y(feX)]\n") ==
      @["src/nelli/smt/m.nim:<const:rowsA>:feX", "src/nelli/smt/m.nim:<const:rowsB>:feX"]
    check one("proc a() =\n  f(feX)\n", "src/nelli/smt/errorkind.nim").len == 0
    check one("proc a() =\n  f(feX)\n", "src/nelli/other.nim").len == 0

  test "a raise of an engine error type is a site of the kind it stands for":
    check one("proc a() =\n  raise (ref SymexUnsupportedOpError)(op: \"x\")\n") ==
      @["src/nelli/smt/m.nim:a:feUnsupportedOp"]
    check one("proc a() =\n  raise (ref SymexClassifiedDegradeError)(\n    kind: feX, msg: \"m\")\n") ==
      @["src/nelli/smt/m.nim:a:feX"]
    check one("proc a() =\n  raise (ref SymexClassifiedDegradeError)(kind: issue.kind)\n").len == 0

  let w = parseWorklist("""
[[row]]
id = "R-OPEN"
state = "open"
cells = ["errorkind:feX"]

[[row]]
id = "R-DONE"
state = "closed"
cells = ["errorkind:feUnsupportedOp"]
""")
  let homes = homesOf(w, @[Allow(key: "errorkind:seUnsupportedStringOp", slice: "s", reason: "r")])
  proc ent(site, row: string): Allow = Allow(key: site, slice: row, reason: "why")
  let allKs = kinds
  let sA = "f.nim:a:feX"
  let sB = "f.nim:a:feUnsupportedOp"
  let sC = "f.nim:a:seUnsupportedStringOp"
  let sD = "f.nim:a:eeNotInHandler"

  test "a site is homed by a row, then by its cell, then by declines.txt":
    let r = inventory(@[sA, sB, sC, sD], homes, @[ent(sC, "R-OPEN")], w, allKs)
    check r.problems.len == 0
    check r.tally == (sites: 4, row: 1, cell: 2, declines: 1)

  test "RED: a site no row, cell or entry homes fails as unmapped":
    let r = inventory(@[sA, sB, sC, sD], homes, @[], w, allKs)
    check r.problems.len == 1 and "unmapped" in r.problems[0] and sC in r.problems[0]

  test "RED: an entry for a site that is gone fails as stale":
    let r = inventory(@[sA, sB, sC, sD], homes, @[ent(sC, "R-OPEN"), ent("f.nim:z:feX", "R-OPEN")], w, allKs)
    check r.problems.len == 1 and "stale" in r.problems[0]

  test "RED: an entry a row or a cell now covers is redundant":
    let r = inventory(@[sA, sB, sC, sD], homes,
                      @[ent(sC, "R-OPEN"), ent(sA, "R-OPEN"), ent(sD, "R-OPEN")], w, allKs)
    check r.problems.len == 2 and r.problems.allIt("redundant" in it)

  test "RED: an entry must name a real row, give a reason, and not repeat":
    let bad = Allow(key: sC, slice: "R-NONE", reason: "")
    let r = inventory(@[sA, sB, sC, sD], homes, @[bad, ent(sC, "R-OPEN")], w, allKs)
    check r.problems.anyIt("duplicate" in it)
    check r.problems.anyIt("not a work-list row id" in it)
    check r.problems.anyIt("no reason" in it)

  test "RED: a kind with no producing site is reported dead":
    let r = inventory(@[sA, sB, sC], homes, @[ent(sC, "R-OPEN")], w, allKs)
    check r.problems.len == 1 and "eeNotInHandler" in r.problems[0]

  test "RED (W-48): an HRV id no row names fails; an alias or a text mention names it":
    let w2 = parseWorklist("[[row]]\nid = \"A\"\naliases = [\"HRV-02\"]\nsource = \"see HRV-03\"\n\n[[row]]\nid = \"HRV-01\"\n")
    check hrvProblems(hrvIds("HRV-01 HRV-02 HRV-03 HRV-04"), w2) ==
      @["HRV-04 is in the research file and no row names it (a row id, an alias or its text)"]

  test "RED (W-49): a cite beyond the end of its file fails, one inside does not":
    let w3 = parseWorklist("[[row]]\nid = \"PRC-99\"\nstate = \"open\"\nevidence = \"`x.nim:5-9` and `y.nim:4001` and `z.nim:3`\"\n\n" &
                           "[[row]]\nid = \"PRC-98\"\nstate = \"closed\"\nevidence = \"`x.nim:500`\"\n")
    let p = citeProblems(w3, {"x.nim": 10, "y.nim": 100}.toTable)
    check p.len == 1 and "y.nim:4001" in p[0]
    check cites("`tests/a_b.nim:12-30`, b.nim:7")[0] == (file: "a_b.nim", a: 12, b: 30)

suite "RFC-0016 INV-1: the decline census (the tree)":
  let kinds = allKinds()
  let files = collect()
  let found = declineSites(files, kinds)
  let w = parseWorklist(readFile(worklistPath))
  let allow = parseAllow(readFile(declinesPath))
  let homes = homesOf(w, parseAllow(readFile(errorkindPath)))

  test "every decline site has a home and every declines.txt line is live":
    let r = inventory(found, homes, allow, w, kinds)
    if r.problems.len > 0: echo r.problems.join("\n")
    check r.problems.len == 0
    echo "INV-1 census: ", r.tally.sites, " sites (file, routine, kind); ",
         r.tally.row, " to a row, ", r.tally.cell, " to a cell, ",
         r.tally.declines, " to declines.txt; ", kinds.len, " kinds, ",
         homes.rowOf.len, " of them named by an open or never row"

  test "the scan finds the engine's producers (a rule that finds nothing is broken)":
    check found.len > 300
    check found.anyIt(it.endsWith(":feUnsupportedOp"))
    check found.anyIt(it.endsWith(":seNestedSeqUnsupported"))
    check found.anyIt(it.startsWith("src/nelli/smt/dsl_parser.nim:"))
    check found.anyIt(it.startsWith("src/nelli/smt/runtime.nim:"))

  test "every engine error type of symval.nim maps to a kind (a new type is not missed)":
    var types: seq[string]
    for l in readFile(root / symvalRel).splitLines():
      let t = l.strip()
      if t.startsWith("Symex") and " = object of CatchableError" in t:
        types.add t.split('*')[0]
    # RFC-0016 HRV-86c: 11 -> 10, `SymexZ3VersionMissingError` deleted (its
    # one raiser, `replace` without the native op, is modelled). Counts only
    # go down.
    check types.len >= 10
    for t in types:
      check t == carrier or errorTypeKind(t).len > 0
      if errorTypeKind(t).len > 0: check errorTypeKind(t) in kinds

  test "declines.txt is classified debt: every line names a row, with the ceiling lowered with it":
    check allow.len == 0
    # the `ekZ3Error` backstop sites are homed by the open row INF-06 that
    # names the cell (a `declines.txt` line for them would be redundant)
    check homes.rowOf.getOrDefault("ekZ3Error") == "INF-06"

  test "W-48: every HRV id of the research files is named by a row":
    var research = initHashSet[string]()
    for p in walkDirRec(researchDir):
      if p.endsWith(".md"): research.incl hrvIds(readFile(p))
    check research.len >= 100
    let p = hrvProblems(research, w)
    if p.len > 0: echo p.join("\n")
    check p.len == 0

  test "W-49: every file:line an open PRC, INT or AUD row cites is inside its file":
    let p = citeProblems(w, lineCounts())
    if p.len > 0: echo p.join("\n")
    check p.len == 0
