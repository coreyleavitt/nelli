## RFC-0016 slice 114w6''': the compile-time VM aliases a `let` copy of mutable
## storage, so a `let` that "saves" a value the code then changes in place is
## not a save (`concolic.nim`'s `flatMapBinder`, slice 114w6''). The rule here
## is textual and uniform, with no allowlist: under `src/`, no `let` binds
##   * a `{.compileTime.}` global, whole or as a path (`g`, `g[k]`, `g.f`), or
##   * a `var` parameter, whole, or (as a tuple element) a field of it. Write `var` (a `var` copy detaches;
## probed in `docs/rfc/0016-native-parity-hardening.handoff.md`, slice
## 114w6''', and `vmalias/repro*.nim` there). The typed guard
## (`tsymex_rfc0005_s8ab_letaudit`) covers the audited files by type; this
## covers every file, by name, with no type to read.

import std/[unittest, os, strutils, sets, sequtils]

proc stripComment(l: string): string =
  var q = false
  for i, c in l:
    if c == '"': q = not q
    if c == '#' and not q: return l[0 ..< i]
  l

proc splitTop(s: string; sep: char): seq[string] =
  var depth = 0
  var cur = ""
  for c in s:
    if c in {'(', '[', '{'}: inc depth
    if c in {')', ']', '}'}: dec depth
    if c == sep and depth == 0:
      result.add cur
      cur = ""
    else: cur.add c
  result.add cur

proc isIdent(s: string): bool =
  s.len > 0 and s[0] in IdentStartChars and
    s.allCharsInSet(IdentChars)

proc pathRoot(e0: string): string =
  ## The root identifier of `a`, `a.b`, `a[i].c`; "" for any other
  ## expression (a call, an operator) and for a path ending in `.len`/`.high`/
  ## `.low`, which is a call returning a scalar.
  let e = e0.strip
  if e.len == 0 or e[0] notin IdentStartChars: return ""
  var i = 0
  while i < e.len and e[i] in IdentChars: inc i
  let root = e[0 ..< i]
  var rest = e[i .. ^1]
  while rest.len > 0:
    if rest[0] == '.':
      var j = 1
      while j < rest.len and rest[j] in IdentChars: inc j
      if j == 1: return ""
      let f = rest[1 ..< j]
      rest = rest[j .. ^1]
      if rest.len == 0 and f in ["len", "high", "low"]: return ""
    elif rest[0] == '[':
      var d = 0
      var j = 0
      while j < rest.len:
        if rest[j] == '[': inc d
        if rest[j] == ']':
          dec d
          if d == 0: break
        inc j
      if j >= rest.len: return ""
      rest = rest[j + 1 .. ^1]
    else: return ""
  root

proc letRhs(line: string): string =
  ## The right side of a one-line `let` section, or "".
  let l = stripComment(line).strip
  if not l.startsWith("let "): return ""
  var depth = 0
  for i in 4 ..< l.len:
    let c = l[i]
    if c in {'(', '[', '{'}: inc depth
    if c in {')', ']', '}'}: dec depth
    if c == '=' and depth == 0 and
       (i + 1 >= l.len or l[i + 1] notin {'=', '>'}) and
       l[i - 1] notin {'=', '<', '>', '!'}:
      return l[i + 1 .. ^1].strip
  ""

proc bindsRoots(rhs: string): seq[tuple[root: string; bare: bool]] =
  ## The roots a `let` copies: the right side whole, or each element of a
  ## tuple constructor.
  if rhs.len > 1 and rhs[0] == '(' and rhs[^1] == ')' and
     rhs.find(" and ") < 0 and rhs.find(" or ") < 0 and
     rhs.find(" if ") < 0 and rhs.find(" in ") < 0:
    for e in splitTop(rhs[1 ..< rhs.high], ','):
      let r = pathRoot(e)
      if r.len > 0: result.add (r, true)   # a tuple element: any path
  else:
    let r = pathRoot(rhs)
    if r.len > 0: result.add (r, rhs == r)

proc compileTimeGlobals(lines: seq[string]): HashSet[string] =
  for l in lines:
    let s = l.strip
    if s.startsWith("var ") and s.find("compileTime") > 0 and s.find("{.") > 0:
      var nm = s[4 .. ^1]
      nm = nm[0 ..< nm.find("{.")].strip.strip(chars = {'*'})
      if isIdent(nm): result.incl nm

proc varParams(hdr: string): HashSet[string] =
  let a = hdr.find('(')
  if a < 0: return
  var d = 0
  var b = a
  while b < hdr.len:
    if hdr[b] == '(': inc d
    if hdr[b] == ')':
      dec d
      if d == 0: break
    inc b
  for grp in splitTop(hdr[a + 1 ..< min(b, hdr.len)], ';'):
    let parts = splitTop(grp, ':')
    if parts.len < 2: continue
    if parts[1].strip.startsWith("var "):
      for nm in parts[0].split(','):
        if isIdent(nm.strip): result.incl nm.strip

proc indentOf(l: string): int =
  while result < l.len and l[result] == ' ': inc result

proc scanLets(path: string; lines: seq[string];
              globals: HashSet[string]): seq[string] =
  ## Every `let` under `path` that copies a global or a `var` parameter.
  var i = 0
  var active: seq[tuple[ind, until: int; names: HashSet[string]]]
  for n in 0 ..< lines.len:
    let raw = lines[n]
    let st = stripComment(raw).strip
    if st.len == 0: continue
    while active.len > 0 and indentOf(raw) <= active[^1].ind and
          not st.startsWith("proc ") and not st.startsWith("func "):
      active.setLen active.len - 1
    for p in ["proc ", "func ", "method ", "iterator ", "converter "]:
      if st.startsWith(p) and "(" in st:
        var hdr = stripComment(raw)
        var j = n
        while (hdr.count('(') > hdr.count(')') or
               not hdr.strip.endsWith("=")) and j + 1 < lines.len and
              j < n + 12 and not hdr.contains(") = ") and
              not hdr.strip.endsWith("="):
          inc j
          hdr.add " " & stripComment(lines[j]).strip
        active.add (indentOf(raw), j, varParams(hdr))
        break
    let rhs = letRhs(raw)
    if rhs.len == 0: continue
    var hit = ""
    for (r, bare) in bindsRoots(rhs):
      if r in globals: hit = "compile-time global " & r
      elif bare:
        for a in active:
          if n > a.until and r in a.names: hit = "var parameter " & r
    if hit.len > 0:
      result.add path & ":" & $(n + 1) & ": " & st & "   <- " & hit
  discard i

proc srcRoot(): string = currentSourcePath().parentDir / ".." / "src"

proc allSrc(): seq[string] =
  for f in walkDirRec(srcRoot()):
    if f.endsWith(".nim"): result.add f

proc gatherGlobals(): HashSet[string] =
  for f in allSrc(): result.incl compileTimeGlobals(readFile(f).splitLines)

suite "tsymex_0016_hrv114w9_ct_alias":
  test "the scan reads every compile-time global under src":
    let g = gatherGlobals()
    check g.len >= 100
    check "flatMapBinder" in g
    check "witnessRefCtx" in g

  test "no let copies a compile-time global":
    let g = gatherGlobals()
    var hits: seq[string]
    for f in allSrc():
      for h in scanLets(f.relativePath(srcRoot()), readFile(f).splitLines, g):
        if "compile-time global" in h: hits.add h
    if hits.len > 0: echo hits.join("\n")
    check hits.len == 0

  test "no let copies a var parameter":
    let g = gatherGlobals()
    var hits: seq[string]
    for f in allSrc():
      for h in scanLets(f.relativePath(srcRoot()), readFile(f).splitLines, g):
        if "var parameter" in h: hits.add h
    if hits.len > 0: echo hits.join("\n")
    check hits.len == 0

  test "the scan flags the shapes the VM aliases and passes the ones it copies":
    let g = toHashSet(["gS", "gT"])
    let src = """
proc f(a: int; sc: var Scanner; k: var int) =
  let saved = gS
  let (x, y) = (gS, gT)
  let e = gT[1]
  let p = gT.field
  let q = sc.stack
  let (c, s) = (sc.cur, sc.stack)
  let k0 = k
  var okSaved = gS
  var (ok1, ok2) = (gS, sc.stack)
  let n = gS.len
  let m = sc.n + 1
  let other = a
  let w = gS & "x"
  let b = (sc.ok and a > 0)
"""
    let hits = scanLets("fx.nim", src.splitLines, g)
    check hits.len == 6
    for ln in [2, 3, 4, 5, 7, 8]:
      check hits.anyIt(it.startsWith("fx.nim:" & $ln & ":"))
