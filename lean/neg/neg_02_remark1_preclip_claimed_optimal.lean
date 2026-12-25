/-
  neg_02_remark1_preclip_claimed_optimal — Negative Control (MUST FAIL with rc=1).
  Invokes `quadObj` on `remark1Problem` and falsely claims pre-clipping (`221/4`) beats
  or ties the exact optimum (`101/2`).
-/
import CbfFilterCert

open ConstellationCore
open CbfFilterCert.Core
open CbfFilterCert.Spec

theorem neg_02_false_preclip_opt :
    RatQ.le (quadObj remark1Problem.w remark1Problem.uNom remark1PreclipU)
            (quadObj remark1Problem.w remark1Problem.uNom remark1OptU) := by
  decide
