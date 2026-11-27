## RFC-0016 W4 (SND-13). The harness the order-rule suites include
## (`tsymex_0016_w4_order`, `_b`, `_c`): definitions alone, no statement, so
## the include opens nothing in the including module's order. Expects `sk`
## (the suite's cell key) and the suites' imports.

template walked(name: untyped) =
  ## The routine is walked and trusted, with no check-option decline.
  let r = pinFind(name, tLabel("hit"))
  checkpoint show(r.errors)
  check r.status == sxSat
  check r.trusted
  var ks: set[SymexErrorKind]
  for e in r.errors: ks.incl e.kind
  check feCheckOption notin ks

macro scanReading(fn: typed): untyped =
  ## The text scan's reading of `fn`'s position, `(why, unreadable)`, on
  ## either toolchain.
  let impl = fn.getImpl
  beginCheckOptionRun()
  let pos = scannedPosition(impl)
  newLit((why: pos.why, unreadable: pos.unreadable))

template staysRead(name: untyped) =
  ## The scan reads the position whole and the routine walks.
  let rd = scanReading(name)
  checkpoint $rd
  check rd.why.len == 0
  check rd.unreadable.len == 0
  walked(name)

template declinesAfter(name: untyped; opener: string) =
  ## The scan places the routine after an opener it cannot bound (the
  ## module's first, `opener`): the reading declines on either toolchain;
  ## without the API the walk does too, with it the compiler's options walk
  ## the routine.
  let rd = scanReading(name)
  checkpoint $rd
  check rd.why.len == 0
  check "follows" in rd.unreadable
  check opener in rd.unreadable
  when compilerCheckOptions:
    walked(name)
  else:
    pinDecline(name, sk, feCheckOption, needle = "follows")

macro orderVerdict(fn: typed; name: static string): untyped =
  ## The order rule's reading of the template `name` written as a statement
  ## of `fn`'s module (`check_options.scanOrderVerdict`): "" where it is read
  ## whole and balanced, else why not. A module's first opener hides every
  ## later one from `scanReading`, so a module pins one opener end to end
  ## and the rest by this.
  beginCheckOptionRun()
  newLit(scanOrderVerdict(fn.getImpl, name))
