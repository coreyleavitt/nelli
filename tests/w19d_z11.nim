## RFC-0016 W-19d fixture: forced into the compile by `--import:` in a `.nim.cfg`.
{.push overflowChecks: off.}
import ./w19d_x11
{.pop.}
export w19d_x11
