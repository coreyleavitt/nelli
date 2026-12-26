## RFC-0016 WIN-E: `tsymex_0016_k9d_let_global` under `-d:nelliReplayReexec`
## (this file's `.nim.cfg`), the replay Windows runs. A `let` array or tuple
## is read-only data: the child must leave it alone, so an ambient read
## confirms there (`rsAmbient`) as it does in a fork.
include tsymex_0016_k9d_let_global
