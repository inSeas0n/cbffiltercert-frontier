/-
  neg_07_eq21_w3_terminal_claimed_infeasible — Negative Control (MUST FAIL with rc=1).
  Invokes `verifiedIntervalGate w3TerminalGate` (Section V `b = M` Witness W3) and
  falsely asserts `certifiedInfeasible` instead of `unresolvedNumerical`.
-/
import CbfFilterCert

open CbfFilterCert.Spec

theorem neg_07_false_terminal_infeasible :
    verifiedIntervalGate w3TerminalGate = VerifyVerdict.certifiedInfeasible := by
  decide
