/-
  neg_06_prop3_w2_mirage_claimed_feasible — Negative Control (MUST FAIL with rc=1).
  Invokes `verifiedIntervalGate w2MirageGate` (Section V float64 sign-flip mirage W2) and
  falsely asserts `certifiedFeasible`.
-/
import CbfFilterCert

open CbfFilterCert.Spec

theorem neg_06_false_mirage_accept :
    verifiedIntervalGate w2MirageGate = VerifyVerdict.certifiedFeasible := by
  decide
