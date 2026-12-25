/-
  CbfFilterCert — Root Unified Pure-Init Lean 4.37.0 Entrypoint (`arXiv:2611.21075`)
  Re-exports all 5 Pillars (P1-P5) and proves the unified 5-pillar capstone theorem
  `cbffiltercert_frontier_complete_pack` over vendored ConstellationCore v1.5.0.
  0 Mathlib, 0 sorryAx, 0 native_decide, 0 Classical.choice, 0 Quot.sound (axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import CbfFilterCert.Spec.SecuritySpec
import CbfFilterCert.Core
import CbfFilterCert.Spec.PointwiseFeasibility
import CbfFilterCert.Spec.ScalarDualPath
import CbfFilterCert.Spec.BreakpointSweep
import CbfFilterCert.Spec.SaturationRedistribution
import CbfFilterCert.Spec.VerifiedIntervalGate
import CbfFilterCert.Proofs.PointwiseFeasibility
import CbfFilterCert.Proofs.ScalarDualPath
import CbfFilterCert.Proofs.BreakpointSweep
import CbfFilterCert.Proofs.SaturationRedistribution
import CbfFilterCert.Proofs.VerifiedIntervalGate

namespace CbfFilterCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.WireJson
open CbfFilterCert.Spec
open CbfFilterCert.Core
open CbfFilterCert.Proofs

/-- WireJson LF-safety guarantee inherited from vendored `ConstellationCore.WireJson`. -/
theorem cbffiltercert_wire_json_lf_hygiene (cs : List Char) :
    noRawCrLfChars (escapeJsonChars cs) = true :=
  escapeJsonChars_noRawCrLf cs

/-- **Unified 5-Pillar Capstone Certificate (`arXiv:2611.21075`):**
    Conjoins P1 (Prop. 1 feasibility iff + Remark 1 pre-clipping counterexample),
    P2 (Lemma 1 monotone dual path + Lemma 2 `<= 2n`/`<= n` positive event cap),
    P3 (Theorem 1 executable Algorithm 1 optimality, uniqueness & terminal boundary),
    P4 (Proposition 2 executable Algorithm 2 optimality & `<= n` pass bound for `u_nom in U`),
    and P5 (Proposition 3 & Eq. 21 3-way verified interval gate + W2/W3 witnesses +
    Channel-1 Connectome Evergreen CBF equivalence). -/
theorem cbffiltercert_frontier_complete_pack {n : Nat} (P : CbfProblem n)
    (hadm : InBoxSpec P.uMin P.uMax P.uNom)
    (g : VerifiedGateBounds n) (exactRes maxGap : RatQ)
    (exactSlacksLo exactSlacksHi : Fin n → RatQ)
    (hRLo : RatQ.le g.rLo exactRes)
    (hDLo : ∀ i, RatQ.le (g.dLoMinus i) (exactSlacksLo i) ∧ RatQ.le (g.dLoPlus i) (exactSlacksHi i))
    (hRMaxHi : RatQ.le maxGap g.rMaxHi)
    (S : Channel1EvergreenState) :
    -- P1: Prop. 1 feasibility iff & Remark 1 pre-clipping suboptimality
    PointwiseFeasibilityIffSpec P.a P.uMin P.uMax P.b (maxAuthority P) ∧
    RatQ.lt (quadObj remark1Problem.w remark1Problem.uNom remark1OptU)
            (quadObj remark1Problem.w remark1Problem.uNom remark1PreclipU) ∧
    -- P2: Lemma 1 monotone dual path & Lemma 2 finite event cap
    MonotoneDualPathSpec (dualPhi P) ∧
    FiniteEventsCapSpec n (collectPosEvents P).length (isAdmissibleNominal P) ∧
    -- P3: Theorem 1 executable Algorithm 1 soundness & optimality
    ((algo1BreakpointSweep P).feasible = true ↔ RatQ.le P.b (maxAuthority P)) ∧
    (RatQ.le P.b (maxAuthority P) →
      GlobalOptUniqueSpec P.a P.uMin P.uMax P.b (quadObj P.w P.uNom) (algo1BreakpointSweep P).u) ∧
    -- P4: Proposition 2 executable Algorithm 2 soundness, optimality & <= n passes
    ((algo2SaturationRedistribution P).feasible = true ↔ RatQ.le P.b (maxAuthority P)) ∧
    (RatQ.le P.b (maxAuthority P) →
      GlobalOptUniqueSpec P.a P.uMin P.uMax P.b (quadObj P.w P.uNom) (algo2SaturationRedistribution P).u) ∧
    (algo2SaturationRedistribution P).passes ≤ n ∧
    -- P5: Prop. 3 & Eq. 21 verified interval gate + W2/W3 + Channel-1 Connectome CBF
    VerifiedGateSoundSpec exactRes maxGap exactSlacksLo exactSlacksHi
      (verifiedIntervalGate g = VerifyVerdict.certifiedFeasible)
      (verifiedIntervalGate g = VerifyVerdict.certifiedInfeasible) ∧
    verifiedIntervalGate w2MirageGate = VerifyVerdict.unresolvedNumerical ∧
    verifiedIntervalGate w3TerminalGate = VerifyVerdict.unresolvedNumerical ∧
    Channel1BarrierSafeSpec S.hNow S.alpha S.hNextNom (channel1FilterU S) S.uMin S.uMax :=
  ⟨prop1_pointwise_feasibility_iff P,
   remark1_preclipping_strictly_suboptimal.2.2.2.2,
   lemma1_phi_nondecreasing P,
   lemma2_finite_events_cap_spec P,
   (thm1_algo1_soundness_and_uniqueness P).1,
   (thm1_algo1_soundness_and_uniqueness P).2.1,
   (prop2_algo2_soundness_optimality_and_pass_bound P hadm).1,
   (prop2_algo2_soundness_optimality_and_pass_bound P hadm).2.1,
   (prop2_algo2_soundness_optimality_and_pass_bound P hadm).2.2,
   prop3_eq21_verified_interval_gate_sound g exactRes maxGap exactSlacksLo exactSlacksHi hRLo hDLo hRMaxHi,
   sec5_w2_float64_sign_flip_mirage_caught.2.2.2,
   sec5_w3_terminal_boundary_honest_unresolved.2.2,
   channel1_connectome_cbf_safety S⟩

end CbfFilterCert
