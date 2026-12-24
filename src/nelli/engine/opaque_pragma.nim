## RFC-0016 WIN-F3a. The `symexOpaque` macro pragma, apart from `symex.nim`
## (the facade's line ceiling). See the doc in `symex.nim`.
import std/macros
import ./opaque_observe

## `symexOpaque` is a macro pragma: for a non-generic
## `proc` with a body it moves the body into a nested proc and brackets the
## call of that proc with the observer of `engine/opaque_observe.nim`, which
## records the call's inputs and effect only inside a replay child (a user's
## own runs record nothing). The walk then re-solves a refuted candidate
## under those samples. Any other routine (a generic one, a `func`, a
## `noSideEffect` one, a forward declaration, a foreign one) is kept as
## written and is never observed. The routine carries `symexOpaqueMarker`,
## which the parser reads as it reads `symexOpaque` (by name).
template symexOpaqueMarker*() {.pragma.}

proc opaqueWrappable(def: NimNode): bool {.compileTime.} =
  ## True when `def` is a `proc` the wrapper can restate: a body, no generic
  ## parameters, parameters whose types are written out, plain identifiers.
  if def.kind != nnkProcDef or def[2].kind != nnkEmpty or
     def[6].kind == nnkEmpty or def[0].kind notin {nnkIdent, nnkPostfix,
                                                      nnkSym}:
    return false
  if def[4].kind == nnkPragma:
    for p in def[4]:
      let nm = (case p.kind
        of nnkIdent, nnkSym: p.strVal
        of nnkExprColonExpr, nnkCall:
          (if p[0].kind in {nnkIdent, nnkSym}: p[0].strVal else: "")
        else: "")
      if nm in ["noSideEffect", "importc", "importcpp", "importobjc",
                "dynlib", "header", "inline", "noinit", "closure", "async",
                "asyncjs", "compileTime", "nimcall"]:
        return false
  for i in 1 ..< def[3].len:
    let d = def[3][i]
    let ty = d[^2]
    if ty.kind == nnkEmpty: return false
    var head = ty
    while head.kind in {nnkVarTy, nnkPtrTy, nnkRefTy, nnkBracketExpr} and
          head.len > 0:
      head = head[0]
    if head.kind in {nnkIdent, nnkSym} and
       head.strVal in ["auto", "untyped", "typed", "typedesc", "static"]:
      return false
    if head.kind in {nnkStaticTy, nnkTypeOfExpr, nnkProcTy, nnkIteratorTy}:
      return false
    for j in 0 ..< d.len - 2:
      if d[j].kind notin {nnkIdent, nnkSym}: return false
  true

macro symexOpaque*(def: untyped): untyped =
  ## See the doc above.
  result = def
  if def.kind notin {nnkProcDef, nnkFuncDef, nnkMethodDef, nnkConverterDef,
                     nnkIteratorDef, nnkLambda}:
    return
  let marker = ident"symexOpaqueMarker"
  if result[4].kind == nnkEmpty: result[4] = newNimNode(nnkPragma)
  # The compiler removes one entry of the returned pragma list after a macro
  # pragma runs (the macro's own position), and that entry would be the
  # marker: the marker goes in twice, so one survives.
  result[4].add marker
  result[4].add marker
  if not opaqueWrappable(def):
    return
  var nameNode = def[0]
  if nameNode.kind == nnkPostfix: nameNode = nameNode[1]
  let nested = ident"symexOpaqueBody"
  let done = ident"symexOpaqueDone"
  let hasRet = def[3][0].kind != nnkEmpty
  # The nested proc: the parameters without defaults, the original body.
  var formal = copyNimTree(def[3])
  for i in 1 ..< formal.len: formal[i][^1] = newEmptyNode()
  let inner = nnkProcDef.newTree(nested, newEmptyNode(), newEmptyNode(),
                                 formal, newEmptyNode(), newEmptyNode(),
                                 def[6])
  var args: seq[NimNode]
  for i in 1 ..< def[3].len:
    for j in 0 ..< def[3][i].len - 2: args.add def[3][i][j]
  var call = newCall(nested)
  for a in args: call.add a
  let obsBegin = bindSym"opaqueObserveBegin"
  let obsArg = bindSym"opaqueObserveArg"
  let obsEnd = bindSym"opaqueObserveEnd"
  let obsOn = bindSym"opaqueObserving"
  var body = newStmtList(
    newNimNode(nnkVarSection).add(newIdentDefs(done, newEmptyNode(),
                                               ident"false")),
    inner,
    newCall(obsBegin, newLit(nameNode.strVal)))
  for i, a in args: body.add newCall(obsArg, ident"false", newLit(i), a)
  var tryBody = newStmtList()
  if hasRet: tryBody.add newAssignment(ident"result", call)
  else: tryBody.add call
  tryBody.add newAssignment(done, ident"true")
  var post = newStmtList()
  for i, a in args: post.add newCall(obsArg, ident"true", newLit(i), a)
  post.add newCall(obsEnd, newLit(""))
  let exc = newCall(bindSym"getCurrentException")
  let excName = quote do:
    (let e = `exc`; if e.isNil: "Exception" else: $e.name)
  let fin = nnkFinally.newTree(newStmtList(
    nnkIfStmt.newTree(nnkElifBranch.newTree(obsOn, newStmtList(
      nnkIfStmt.newTree(
        nnkElifBranch.newTree(done, post),
        nnkElse.newTree(newStmtList(newCall(obsEnd, excName)))))))))
  body.add nnkTryStmt.newTree(tryBody, fin)
  result[6] = body
