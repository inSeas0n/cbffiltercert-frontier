/-
  neg_03_lemma1_dual_path_reversed — Negative Control (MUST FAIL with rc=1).
  Invokes `dualPhi remark1Problem` and falsely asserts `phi(1) < phi(0)`, violating Lemma 1.
-/
import CbfFilterCert

open ConstellationCore
open CbfFilterCert.Core
open CbfFilterCert.Spec

theorem neg_03_false_nonmonotone :
    RatQ.lt (dualPhi remark1Problem RatQ.one) (dualPhi remark1Problem RatQ.zero) := by
  decide
