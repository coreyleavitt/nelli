## RFC-0016 INT-115 (K8c): storage fidelity, ref holder, seq[int] storage.
import nelli
import nelli/symex
import nelli/smt/admission
import ./s8cu_helpers
import ./s0016_k8a_gen
import ./s0016_k8c_storage
import ./s0016_k8c_suite

storageHalf(hoRef, skSeq, "refseq", "tsymex_0016_k8c_ref_seq.nim",
            runBatch_refseq)
