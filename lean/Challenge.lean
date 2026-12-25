/-
  Challenge — Palomar Mirror of Headline P1–P5 Theorems, Sharpness Witnesses & Capstone
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Every headline theorem is restated as an anonymous `example` and pinned with
  `#guard_msgs (whitespace := lax) in #print axioms` confirming axioms strictly <= {propext}.
-/
import CbfFilterCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.WireJson
open CbfFilterCert
open CbfFilterCert.Spec
open CbfFilterCert.Core
open CbfFilterCert.Proofs

/-! ### P1: Pointwise Feasibility (Prop. 1, Eq. 6), Position+Rate Reduction (Eqs. 7–9) & Remark 1 -/

example {n : Nat} (P : CbfProblem n) :
    InBoxSpec P.uMin P.uMax (alignedVec P) :=
  prop1_aligned_in_box P

example {n : Nat} (P : CbfProblem n) :
    RatQ.eqv (dotRatQ P.a (alignedVec P)) (maxAuthority P) :=
  prop1_aligned_dot_eqv_M P

example {n : Nat} (P : CbfProblem n) (u : Fin n → RatQ) (hu : InBoxSpec P.uMin P.uMax u) :
    RatQ.le (dotRatQ P.a u) (maxAuthority P) :=
  prop1_dot_le_M P u hu

example {n : Nat} (P : CbfProblem n) :
    PointwiseFeasibilityIffSpec P.a P.uMin P.uMax P.b (maxAuthority P) :=
  prop1_pointwise_feasibility_iff P

example {n : Nat} (P : CbfProblem n) (ha : ∀ i : Fin n, RatQ.eqv (P.a i) RatQ.zero) :
    (∃ u : Fin n → RatQ, FeasibleCbfSpec P.a P.uMin P.uMax P.b u) ↔
    RatQ.le P.b RatQ.zero :=
  prop1_zero_a_feasibility_iff P ha

example {n : Nat} (S : PosRateProblem n) (u : Fin n → RatQ) :
    let v : Fin n → RatQ := fun i => RatQ.sub (u i) (S.uPrev i)
    IncrementReductionSpec
      (InPosRateSet S u)
      (InBoxSpec (incVMin S) (incVMax S) v)
      (RatQ.le S.b (dotRatQ S.a u))
      (RatQ.le (incB S) (dotRatQ S.a v))
      (quadObj S.w S.uNom u)
      (quadObj S.w (incVNom S) v) :=
  eq7_9_position_rate_increment_reduction S u

example :
    FeasibleCbfSpec remark1Problem.a remark1Problem.uMin remark1Problem.uMax
      remark1Problem.b remark1OptU ∧
    FeasibleCbfSpec remark1Problem.a remark1Problem.uMin remark1Problem.uMax
      remark1Problem.b remark1PreclipU ∧
    RatQ.eqv (quadObj remark1Problem.w remark1Problem.uNom remark1OptU) remark1OptCost ∧
    RatQ.eqv (quadObj remark1Problem.w remark1Problem.uNom remark1PreclipU) remark1PreclipCost ∧
    RatQ.lt (quadObj remark1Problem.w remark1Problem.uNom remark1OptU)
            (quadObj remark1Problem.w remark1Problem.uNom remark1PreclipU) :=
  remark1_preclipping_strictly_suboptimal

/-! ### P2: Scalar Dual Path, Piecewise Affinity, & Breakpoint Event Bounds (Eqs. 10–13, Lemmas 1–2) -/

example {n : Nat} (P : CbfProblem n) (i : Fin n) (ha : ¬ RatQ.eqv (P.a i) RatQ.zero) :
    RatQ.lt (lamRel P i) (lamSat P i) :=
  eq12_lamRel_lt_lamSat P i ha

example {n : Nat} (P : CbfProblem n) (i : Fin n)
    (hlo : RatQ.le (P.uMin i) (P.uNom i)) (hhi : RatQ.le (P.uNom i) (P.uMax i))
    (ha : ¬ RatQ.eqv (P.a i) RatQ.zero) :
    RatQ.le (lamRel P i) RatQ.zero ∧ RatQ.le RatQ.zero (lamSat P i) :=
  eq12_admissible_breakpoint_signs P i hlo hhi ha

example {n : Nat} (P : CbfProblem n) (l1 l2 mu : RatQ) (h12 : RatQ.le l1 l2)
    (hNoBP : NoBreakpointInOpenInterval P l1 l2)
    (h1mu : RatQ.le l1 mu) (hmu2 : RatQ.le mu l2) :
    RatQ.eqv (dualPhi P mu)
             (RatQ.add (dualPhi P l1) (RatQ.mul (rightDeriv P l1) (RatQ.sub mu l1))) :=
  lemma1_phi_affine_on_breakpoint_free_interval P l1 l2 mu h12 hNoBP h1mu hmu2

example {n : Nat} (P : CbfProblem n) (lam : RatQ) (v : Fin n → RatQ)
    (hv : InBoxSpec P.uMin P.uMax v) :
    RatQ.le (RatQ.add (dualLagrangian P lam (dualVec P lam)) (quadGap P v (dualVec P lam)))
            (dualLagrangian P lam v) :=
  lemma1_dual_lagrangian_excess P lam v hv

example {n : Nat} (P : CbfProblem n) :
    MonotoneDualPathSpec (dualPhi P) :=
  lemma1_phi_nondecreasing P

example {n : Nat} (P : CbfProblem n) :
    (collectPosEvents P).length ≤ 2 * n :=
  lemma2_positive_events_le_2n P

example {n : Nat} (P : CbfProblem n) (hadm : InBoxSpec P.uMin P.uMax P.uNom) :
    (collectPosEvents P).length ≤ n ∧
    ∀ e, e ∈ collectPosEvents P → e.kind = EventKind.saturate :=
  lemma2_admissible_events_le_n P hadm

example {n : Nat} (P : CbfProblem n) :
    FiniteEventsCapSpec n (collectPosEvents P).length (isAdmissibleNominal P) :=
  lemma2_finite_events_cap_spec P

/-! ### P3: Exact Breakpoint Sweep, KKT Optimality, Uniqueness & Terminal Boundary (Thm. 1, Eq. 14) -/

example {n : Nat} (P : CbfProblem n) (lamStar : RatQ) (hlamNN : RatQ.le RatQ.zero lamStar)
    (hPhiEq : RatQ.eqv (dualPhi P lamStar) P.b) :
    GlobalOptUniqueSpec P.a P.uMin P.uMax P.b (quadObj P.w P.uNom) (dualVec P lamStar) :=
  thm1_kkt_global_optimality_and_uniqueness P lamStar hlamNN hPhiEq

example {n : Nat} (P : CbfProblem n) (hFeas0 : RatQ.le P.b (dualPhi P RatQ.zero)) :
    GlobalOptUniqueSpec P.a P.uMin P.uMax P.b (quadObj P.w P.uNom) (dualVec P RatQ.zero) :=
  thm1_unconstrained_clip_optimal P hFeas0

example {n : Nat} (P : CbfProblem n) (hbM : RatQ.eqv P.b (maxAuthority P)) :
    GlobalOptUniqueSpec P.a P.uMin P.uMax P.b (quadObj P.w P.uNom) (alignedVec P) :=
  thm1_terminal_boundary_b_eq_M_unique P hbM

example {n : Nat} (P : CbfProblem n) :
    ((algo1BreakpointSweep P).feasible = true ↔ RatQ.le P.b (maxAuthority P)) ∧
    (RatQ.le P.b (maxAuthority P) →
      GlobalOptUniqueSpec P.a P.uMin P.uMax P.b (quadObj P.w P.uNom) (algo1BreakpointSweep P).u) ∧
    FiniteEventsCapSpec n (algo1BreakpointSweep P).eventsProcessed (isAdmissibleNominal P) :=
  thm1_algo1_soundness_and_uniqueness P

/-! ### P4: Saturation-Redistribution Monotone Lambda & `<= n` Passes (Prop. 2, Eq. 17) -/

example {n : Nat} (P : CbfProblem n) (satMask vMask : Fin n → Bool)
    (hVsubF : ∀ i : Fin n, vMask i = true → isFreeCoord P satMask i = true)
    (hDF_pos : RatQ.lt RatQ.zero (freeSlopeSum P satMask))
    (hDF'_pos : RatQ.lt RatQ.zero (freeSlopeSum P (fun i => satMask i || vMask i))) :
    let satMask' : Fin n → Bool := fun i => satMask i || vMask i
    let lamOld := redistTrialLam P satMask
    let lamNew := redistTrialLam P satMask'
    RatQ.eqv (RatQ.sub lamNew lamOld)
             (divRaw (eq17ViolationExcess P vMask lamOld) (freeSlopeSum P satMask')) :=
  prop2_eq17_redistribution_lambda_identity P satMask vMask hVsubF hDF_pos hDF'_pos

example {n : Nat} (P : CbfProblem n) (satMask : Fin n → Bool)
    (hDF_pos : RatQ.lt RatQ.zero (freeSlopeSum P satMask))
    (i0 : Fin n) (hV0 : isViolatingCoord P satMask (redistTrialLam P satMask) i0 = true)
    (hDF'_pos : RatQ.lt RatQ.zero
      (freeSlopeSum P (fun i => satMask i || isViolatingCoord P satMask (redistTrialLam P satMask) i))) :
    let lamOld := redistTrialLam P satMask
    let satMask' : Fin n → Bool := fun i => satMask i || isViolatingCoord P satMask lamOld i
    RatQ.lt lamOld (redistTrialLam P satMask') :=
  prop2_eq17_strict_lambda_increase P satMask hDF_pos i0 hV0 hDF'_pos

example {n : Nat} (P : CbfProblem n) (i : Fin n) (ha : ¬ RatQ.eqv (P.a i) RatQ.zero)
    (lamOld lamNew : RatQ) (hSatOld : RatQ.le (lamSat P i) lamOld) (hInc : RatQ.lt lamOld lamNew) :
    RatQ.lt (lamSat P i) lamNew ∧ RatQ.eqv (dualCoord P lamNew i) (alignedVec P i) :=
  prop2_zero_actuator_release P i ha lamOld lamNew hSatOld hInc

example {n : Nat} (P : CbfProblem n) (hadm : InBoxSpec P.uMin P.uMax P.uNom) :
    let sol := algo2SaturationRedistribution P
    (sol.feasible = true ↔ RatQ.le P.b (maxAuthority P)) ∧
    (RatQ.le P.b (maxAuthority P) →
      GlobalOptUniqueSpec P.a P.uMin P.uMax P.b (quadObj P.w P.uNom) sol.u) ∧
    sol.passes ≤ n :=
  prop2_algo2_soundness_optimality_and_pass_bound P hadm

example {n : Nat} (P : CbfProblem n) (hadm : InBoxSpec P.uMin P.uMax P.uNom)
    (satMask : Fin n → Bool)
    (hDF_pos : RatQ.lt RatQ.zero (freeSlopeSum P satMask))
    (i0 : Fin n) (hV0 : isViolatingCoord P satMask (redistTrialLam P satMask) i0 = true)
    (hDF'_pos : RatQ.lt RatQ.zero
      (freeSlopeSum P (fun i => satMask i || isViolatingCoord P satMask (redistTrialLam P satMask) i))) :
    let lamOld := redistTrialLam P satMask
    let satMask' : Fin n → Bool := fun i => satMask i || isViolatingCoord P satMask lamOld i
    MonotoneRedistributionSpec lamOld (redistTrialLam P satMask')
      (algo2SaturationRedistribution P).passes n :=
  prop2_monotone_redistribution_spec P hadm satMask hDF_pos i0 hV0 hDF'_pos

/-! ### P5: Verified Outward-Interval Gate (Prop. 3, Eq. 21), W2/W3 & Channel-1 Connectome CBF -/

example {n : Nat} {A U : Fin n → RatInterval} {a u : Fin n → RatQ}
    (ha : ∀ i, InInterval (A i) (a i)) (hu : ∀ i, InInterval (U i) (u i)) :
    InInterval (ivDot A U) (dotRatQ a u) :=
  ivDot_contains ha hu

example {n : Nat} (g : VerifiedGateBounds n) (exactRes maxGap : RatQ)
    (exactSlacksLo exactSlacksHi : Fin n → RatQ)
    (hRLo : RatQ.le g.rLo exactRes)
    (hDLo : ∀ i, RatQ.le (g.dLoMinus i) (exactSlacksLo i) ∧ RatQ.le (g.dLoPlus i) (exactSlacksHi i))
    (hRMaxHi : RatQ.le maxGap g.rMaxHi) :
    VerifiedGateSoundSpec exactRes maxGap exactSlacksLo exactSlacksHi
      (verifiedIntervalGate g = VerifyVerdict.certifiedFeasible)
      (verifiedIntervalGate g = VerifyVerdict.certifiedInfeasible) :=
  prop3_eq21_verified_interval_gate_sound g exactRes maxGap exactSlacksLo exactSlacksHi hRLo hDLo hRMaxHi

example {n : Nat} (P : CbfProblem n) (uHat : Fin n → RatQ) (g : VerifiedGateBounds n)
    (hRLo : RatQ.le g.rLo (RatQ.sub (dotRatQ P.a uHat) P.b))
    (hDLo : ∀ i, RatQ.le (g.dLoMinus i) (RatQ.sub (uHat i) (P.uMin i)) ∧
                 RatQ.le (g.dLoPlus i) (RatQ.sub (P.uMax i) (uHat i)))
    (hGate : verifiedIntervalGate g = VerifyVerdict.certifiedFeasible) :
    FeasibleCbfSpec P.a P.uMin P.uMax P.b uHat :=
  prop3_certified_feasible_implies_exact_cbf P uHat g hRLo hDLo hGate

example {n : Nat} (P : CbfProblem n) (g : VerifiedGateBounds n)
    (hRMaxHi : RatQ.le (RatQ.sub (maxAuthority P) P.b) g.rMaxHi)
    (hGate : verifiedIntervalGate g = VerifyVerdict.certifiedInfeasible) :
    ∀ u : Fin n → RatQ, ¬ FeasibleCbfSpec P.a P.uMin P.uMax P.b u :=
  eq21_certified_infeasible_implies_no_feasible_u P g hRMaxHi hGate

example :
    RatQ.le RatQ.zero w2NaiveFloatRes ∧
    RatQ.lt w2ExactRes RatQ.zero ∧
    RatQ.le w2OutwardRLo w2ExactRes ∧
    verifiedIntervalGate w2MirageGate = VerifyVerdict.unresolvedNumerical :=
  sec5_w2_float64_sign_flip_mirage_caught

example :
    RatQ.le w3OutwardLo RatQ.zero ∧
    RatQ.le RatQ.zero w3OutwardHi ∧
    verifiedIntervalGate w3TerminalGate = VerifyVerdict.unresolvedNumerical :=
  sec5_w3_terminal_boundary_honest_unresolved

example (S : Channel1EvergreenState) :
    Channel1BarrierSafeSpec S.hNow S.alpha S.hNextNom (channel1FilterU S) S.uMin S.uMax :=
  channel1_connectome_cbf_safety S

example (S : Channel1EvergreenState) :
    GlobalOptUniqueSpec
      (channel1AsCbfProblem S).a
      (channel1AsCbfProblem S).uMin
      (channel1AsCbfProblem S).uMax
      (channel1AsCbfProblem S).b
      (quadObj (channel1AsCbfProblem S).w (channel1AsCbfProblem S).uNom)
      (fun _ => channel1FilterU S) ∧
    RatQ.eqv ((algo1BreakpointSweep (channel1AsCbfProblem S)).u ⟨0, Nat.zero_lt_one⟩)
             (channel1FilterU S) :=
  channel1_connectome_cbf_qp_equivalence S

example (cs : List Char) :
    noRawCrLfChars (escapeJsonChars cs) = true :=
  cbffiltercert_wire_json_lf_hygiene cs

/-! ### Palomar `#print axioms` Pins (36 Headline Theorems, Strictly `<= {propext}`) -/

/-- info: 'CbfFilterCert.Proofs.prop1_aligned_in_box' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop1_aligned_in_box

/-- info: 'CbfFilterCert.Proofs.prop1_aligned_dot_eqv_M' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop1_aligned_dot_eqv_M

/-- info: 'CbfFilterCert.Proofs.prop1_dot_le_M' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop1_dot_le_M

/-- info: 'CbfFilterCert.Proofs.prop1_pointwise_feasibility_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop1_pointwise_feasibility_iff

/-- info: 'CbfFilterCert.Proofs.prop1_zero_a_feasibility_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop1_zero_a_feasibility_iff

/-- info: 'CbfFilterCert.Proofs.eq7_9_position_rate_increment_reduction' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.eq7_9_position_rate_increment_reduction

/-- info: 'CbfFilterCert.Proofs.remark1_opt_cost_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.remark1_opt_cost_eqv

/-- info: 'CbfFilterCert.Proofs.remark1_preclip_cost_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.remark1_preclip_cost_eqv

/-- info: 'CbfFilterCert.Proofs.remark1_preclipping_strictly_suboptimal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.remark1_preclipping_strictly_suboptimal

/-- info: 'CbfFilterCert.Proofs.eq12_lamRel_lt_lamSat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.eq12_lamRel_lt_lamSat

/-- info: 'CbfFilterCert.Proofs.eq12_admissible_breakpoint_signs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.eq12_admissible_breakpoint_signs

/-- info: 'CbfFilterCert.Proofs.lemma1_phi_affine_on_breakpoint_free_interval' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.lemma1_phi_affine_on_breakpoint_free_interval

/-- info: 'CbfFilterCert.Proofs.lemma1_dual_lagrangian_excess' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.lemma1_dual_lagrangian_excess

/-- info: 'CbfFilterCert.Proofs.lemma1_phi_nondecreasing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.lemma1_phi_nondecreasing

/-- info: 'CbfFilterCert.Proofs.lemma2_positive_events_le_2n' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.lemma2_positive_events_le_2n

/-- info: 'CbfFilterCert.Proofs.lemma2_admissible_events_le_n' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.lemma2_admissible_events_le_n

/-- info: 'CbfFilterCert.Proofs.lemma2_finite_events_cap_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.lemma2_finite_events_cap_spec

/-- info: 'CbfFilterCert.Proofs.thm1_kkt_global_optimality_and_uniqueness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.thm1_kkt_global_optimality_and_uniqueness

/-- info: 'CbfFilterCert.Proofs.thm1_unconstrained_clip_optimal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.thm1_unconstrained_clip_optimal

/-- info: 'CbfFilterCert.Proofs.thm1_terminal_boundary_b_eq_M_unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.thm1_terminal_boundary_b_eq_M_unique

/-- info: 'CbfFilterCert.Proofs.thm1_algo1_soundness_and_uniqueness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.thm1_algo1_soundness_and_uniqueness

/-- info: 'CbfFilterCert.Proofs.prop2_eq17_redistribution_lambda_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop2_eq17_redistribution_lambda_identity

/-- info: 'CbfFilterCert.Proofs.prop2_eq17_strict_lambda_increase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop2_eq17_strict_lambda_increase

/-- info: 'CbfFilterCert.Proofs.prop2_zero_actuator_release' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop2_zero_actuator_release

/-- info: 'CbfFilterCert.Proofs.prop2_algo2_soundness_optimality_and_pass_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop2_algo2_soundness_optimality_and_pass_bound

/-- info: 'CbfFilterCert.Proofs.prop2_monotone_redistribution_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop2_monotone_redistribution_spec

/-- info: 'CbfFilterCert.Proofs.ivDot_contains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.ivDot_contains

/-- info: 'CbfFilterCert.Proofs.prop3_eq21_verified_interval_gate_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop3_eq21_verified_interval_gate_sound

/-- info: 'CbfFilterCert.Proofs.prop3_certified_feasible_implies_exact_cbf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop3_certified_feasible_implies_exact_cbf

/-- info: 'CbfFilterCert.Proofs.eq21_certified_infeasible_implies_no_feasible_u' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.eq21_certified_infeasible_implies_no_feasible_u

/-- info: 'CbfFilterCert.Proofs.sec5_w2_float64_sign_flip_mirage_caught' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.sec5_w2_float64_sign_flip_mirage_caught

/-- info: 'CbfFilterCert.Proofs.sec5_w3_terminal_boundary_honest_unresolved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.sec5_w3_terminal_boundary_honest_unresolved

/-- info: 'CbfFilterCert.Proofs.channel1_connectome_cbf_safety' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.channel1_connectome_cbf_safety

/-- info: 'CbfFilterCert.Proofs.channel1_connectome_cbf_qp_equivalence' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.channel1_connectome_cbf_qp_equivalence

/-- info: 'CbfFilterCert.cbffiltercert_wire_json_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.cbffiltercert_wire_json_lf_hygiene

/-- info: 'CbfFilterCert.cbffiltercert_frontier_complete_pack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.cbffiltercert_frontier_complete_pack
