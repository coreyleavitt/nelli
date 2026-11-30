## RFC-0016 INT-05: an exported alias of an object type this module does not
## export, for `tsymex_0016_int05_alias`: a witness of `PubAlias` must not
## spell `PrivBase`, which the test module cannot name.
type
  PrivBase = object
    x*: int
  PubOne = PrivBase
  PubAlias* = PubOne
