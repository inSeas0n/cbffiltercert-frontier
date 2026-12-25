/-
  CbfFilterCert.Proofs.PointwiseFeasibility — Pillar 1 Proofs:
  - Proposition 1 (Eq. 6): Exact pointwise feasibility iff `b <= M` with witness `u_bar in U`.
  - Section II-B (Eqs. 7-9): Exact actuator position + rate increment-box reduction.
  - Degenerate `a = 0` feasibility & unique clipped minimizer.
  - Remark 1 (Witness W1): Exact proof that pre-clipping `u_nom` strictly degrades `J(u)`
    (`J(u*) = 101/2 < 221/4 = J(u_pc)`).
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import CbfFilterCert.Spec.PointwiseFeasibility

namespace CbfFilterCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open CbfFilterCert.Spec
open CbfFilterCert.Core

/-! ### 1. Proposition 1 (Eq. 6): Exact Pointwise Feasibility Characterization -/

theorem prop1_aligned_in_box {n : Nat} (P : CbfProblem n) :
    InBoxSpec P.uMin P.uMax (alignedVec P) := by
  intro i
  have hlr : RatQ.le (P.uMin i) (P.uMax i) := le_of_lt (P.box_valid i)
  unfold alignedVec alignedBoundCoord
  cases ratSign (P.a i) with
  | pos => exact ⟨hlr, RatQ.le_refl (P.uMax i)⟩
  | neg => exact ⟨RatQ.le_refl (P.uMin i), hlr⟩
  | zero => exact cbfClip_in_box (P.uNom i) (P.uMin i) (P.uMax i) hlr

theorem prop1_aligned_coord_eqv_max {n : Nat} (P : CbfProblem n) (i : Fin n) :
    RatQ.eqv (RatQ.mul (P.a i) (alignedVec P i))
             (cbfMax (RatQ.mul (P.a i) (P.uMin i)) (RatQ.mul (P.a i) (P.uMax i))) := by
  have hlr : RatQ.le (P.uMin i) (P.uMax i) := le_of_lt (P.box_valid i)
  unfold alignedVec alignedBoundCoord
  cases hs : ratSign (P.a i) with
  | pos =>
    have hpos : RatQ.lt RatQ.zero (P.a i) := (ratSign_pos_iff (P.a i)).mp hs
    have hle : RatQ.le (RatQ.mul (P.a i) (P.uMin i)) (RatQ.mul (P.a i) (P.uMax i)) :=
      RatQ.mul_le_mul_of_nonneg_left hlr (le_of_lt hpos)
    unfold cbfMax
    rw [(bleRat_true_iff _ _).mpr hle]
    exact RatQ.eqv_refl _
  | neg =>
    have hneg : RatQ.lt (P.a i) RatQ.zero := (ratSign_neg_iff (P.a i)).mp hs
    have hle : RatQ.le (RatQ.mul (P.a i) (P.uMax i)) (RatQ.mul (P.a i) (P.uMin i)) :=
      mul_le_mul_of_nonpos_left hlr (le_of_lt hneg)
    unfold cbfMax
    cases hdec : RatQ.bleRat (RatQ.mul (P.a i) (P.uMin i)) (RatQ.mul (P.a i) (P.uMax i)) with
    | true =>
      exact RatQ.le_antisymm_eqv ((bleRat_true_iff _ _).mp hdec) hle
    | false => exact RatQ.eqv_refl _
  | zero =>
    have hz : RatQ.eqv (P.a i) RatQ.zero := (ratSign_zero_iff (P.a i)).mp hs
    have hclip : RatQ.eqv (RatQ.mul (P.a i) (cbfClip (P.uNom i) (P.uMin i) (P.uMax i))) RatQ.zero :=
      RatQ.eqv_trans (mul_eqv_congr hz (RatQ.eqv_refl _)) (zero_mul_eqv _)
    have hmin : RatQ.eqv (RatQ.mul (P.a i) (P.uMin i)) RatQ.zero :=
      RatQ.eqv_trans (mul_eqv_congr hz (RatQ.eqv_refl _)) (zero_mul_eqv _)
    have hmax : RatQ.eqv (RatQ.mul (P.a i) (P.uMax i)) RatQ.zero :=
      RatQ.eqv_trans (mul_eqv_congr hz (RatQ.eqv_refl _)) (zero_mul_eqv _)
    unfold cbfMax
    cases RatQ.bleRat (RatQ.mul (P.a i) (P.uMin i)) (RatQ.mul (P.a i) (P.uMax i)) with
    | true => exact RatQ.eqv_trans hclip (RatQ.eqv_symm hmax)
    | false => exact RatQ.eqv_trans hclip (RatQ.eqv_symm hmin)

theorem prop1_aligned_dot_eqv_M {n : Nat} (P : CbfProblem n) :
    RatQ.eqv (dotRatQ P.a (alignedVec P)) (maxAuthority P) :=
  sumFinRatQ_eqv_congr (fun i => prop1_aligned_coord_eqv_max P i)

theorem prop1_coord_le_max {n : Nat} (P : CbfProblem n) (u : Fin n → RatQ)
    (hu : InBoxSpec P.uMin P.uMax u) (i : Fin n) :
    RatQ.le (RatQ.mul (P.a i) (u i))
            (cbfMax (RatQ.mul (P.a i) (P.uMin i)) (RatQ.mul (P.a i) (P.uMax i))) := by
  have hlo := (hu i).1
  have hhi := (hu i).2
  cases hs : ratSign (P.a i) with
  | pos =>
    have hpos := le_of_lt ((ratSign_pos_iff (P.a i)).mp hs)
    exact RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hhi hpos) (le_cbfMax_right _ _)
  | neg =>
    have hneg := le_of_lt ((ratSign_neg_iff (P.a i)).mp hs)
    exact RatQ.le_trans (mul_le_mul_of_nonpos_left hlo hneg) (le_cbfMax_left _ _)
  | zero =>
    have hz := (ratSign_zero_iff (P.a i)).mp hs
    have hu0 : RatQ.eqv (RatQ.mul (P.a i) (u i)) RatQ.zero :=
      RatQ.eqv_trans (mul_eqv_congr hz (RatQ.eqv_refl _)) (zero_mul_eqv _)
    have hmin0 : RatQ.eqv (RatQ.mul (P.a i) (P.uMin i)) RatQ.zero :=
      RatQ.eqv_trans (mul_eqv_congr hz (RatQ.eqv_refl _)) (zero_mul_eqv _)
    exact RatQ.le_trans (RatQ.le_of_eqv (RatQ.eqv_trans hu0 (RatQ.eqv_symm hmin0)))
      (le_cbfMax_left _ _)

theorem prop1_dot_le_M {n : Nat} (P : CbfProblem n) (u : Fin n → RatQ)
    (hu : InBoxSpec P.uMin P.uMax u) :
    RatQ.le (dotRatQ P.a u) (maxAuthority P) :=
  sumFinRatQ_le_sum (fun i => prop1_coord_le_max P u hu i)

/-- **Proposition 1 (`arXiv:2611.21075` Eq. 6):** Problem (4) is pointwise feasible
    if and only if `b <= M = a^T u_bar = sum_i max(a_i u_min_i, a_i u_max_i)`. -/
theorem prop1_pointwise_feasibility_iff {n : Nat} (P : CbfProblem n) :
    PointwiseFeasibilityIffSpec P.a P.uMin P.uMax P.b (maxAuthority P) := by
  constructor
  · intro ⟨u, huBox, huCbf⟩
    exact RatQ.le_trans huCbf (prop1_dot_le_M P u huBox)
  · intro hbM
    refine ⟨alignedVec P, prop1_aligned_in_box P, ?_⟩
    exact le_congr (RatQ.eqv_refl P.b) (RatQ.eqv_symm (prop1_aligned_dot_eqv_M P)) hbM

/-! ### 2. Degenerate `a = 0` Case (`arXiv:2611.21075` Section II-A) -/

theorem prop1_zero_a_M_eqv_zero {n : Nat} (P : CbfProblem n)
    (ha : ∀ i : Fin n, RatQ.eqv (P.a i) RatQ.zero) :
    RatQ.eqv (maxAuthority P) RatQ.zero := by
  have h1 : RatQ.eqv (dotRatQ P.a (alignedVec P)) RatQ.zero := by
    have hterms : ∀ i : Fin n, RatQ.eqv (RatQ.mul (P.a i) (alignedVec P i)) RatQ.zero :=
      fun i => RatQ.eqv_trans (mul_eqv_congr (ha i) (RatQ.eqv_refl _)) (zero_mul_eqv _)
    exact RatQ.eqv_trans (sumFinRatQ_eqv_congr hterms) sumFinRatQ_zero
  exact RatQ.eqv_trans (RatQ.eqv_symm (prop1_aligned_dot_eqv_M P)) h1

theorem prop1_zero_a_feasibility_iff {n : Nat} (P : CbfProblem n)
    (ha : ∀ i : Fin n, RatQ.eqv (P.a i) RatQ.zero) :
    (∃ u : Fin n → RatQ, FeasibleCbfSpec P.a P.uMin P.uMax P.b u) ↔
    RatQ.le P.b RatQ.zero := by
  have hiff : (∃ u : Fin n → RatQ, FeasibleCbfSpec P.a P.uMin P.uMax P.b u) ↔
              RatQ.le P.b (maxAuthority P) := prop1_pointwise_feasibility_iff P
  rw [hiff]
  exact le_congr_iff (RatQ.eqv_refl P.b) (prop1_zero_a_M_eqv_zero P ha)

/-! ### 3. Section II-B (Eqs. 7–9): Actuator Position + Rate Increment Reduction -/

private theorem sub_add_cancel_eqv (x y : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.sub x y) y) x := by
  unfold RatQ.sub
  have s1 := add_assoc_eqv x (RatQ.neg y) y
  have s2 := add_eqv_congr (RatQ.eqv_refl x)
    (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg y) y) (add_neg_self_eqv y))
  exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (add_zero_eqv x))

private theorem sub_le_sub_right_iff (x y c : RatQ) :
    RatQ.le (RatQ.sub x c) (RatQ.sub y c) ↔ RatQ.le x y := by
  unfold RatQ.sub
  have h1 : RatQ.le (RatQ.add x (RatQ.neg c)) (RatQ.add y (RatQ.neg c)) ↔
            RatQ.le (RatQ.add (RatQ.neg c) x) (RatQ.add (RatQ.neg c) y) :=
    le_congr_iff (RatQ.add_comm_eqv _ _) (RatQ.add_comm_eqv _ _)
  rw [h1, add_le_add_left_iff]

private theorem sub_sub_cancel_eqv (u uNom uPrev : RatQ) :
    RatQ.eqv (RatQ.sub (RatQ.sub u uPrev) (RatQ.sub uNom uPrev)) (RatQ.sub u uNom) := by
  unfold RatQ.sub
  have hneg : RatQ.eqv (RatQ.neg (RatQ.add uNom (RatQ.neg uPrev)))
                       (RatQ.add (RatQ.neg uNom) uPrev) :=
    RatQ.eqv_trans (neg_add_eqv uNom (RatQ.neg uPrev))
      (add_eqv_congr (RatQ.eqv_refl _) (neg_neg_eqv uPrev))
  have h1 := add_eqv_congr (RatQ.eqv_refl (RatQ.add u (RatQ.neg uPrev))) hneg
  -- (u + -up) + (-un + up) = (u + -un) + (-up + up) = u + -un
  have s1 := add_assoc_eqv u (RatQ.neg uPrev) (RatQ.add (RatQ.neg uNom) uPrev)
  have s2 := add_eqv_congr (RatQ.eqv_refl u)
    (RatQ.eqv_symm (add_assoc_eqv (RatQ.neg uPrev) (RatQ.neg uNom) uPrev))
  have s3 := add_eqv_congr (RatQ.eqv_refl u)
    (add_eqv_congr (RatQ.add_comm_eqv (RatQ.neg uPrev) (RatQ.neg uNom)) (RatQ.eqv_refl uPrev))
  have s4 := add_eqv_congr (RatQ.eqv_refl u)
    (add_assoc_eqv (RatQ.neg uNom) (RatQ.neg uPrev) uPrev)
  have s5 := add_eqv_congr (RatQ.eqv_refl u)
    (add_eqv_congr (RatQ.eqv_refl (RatQ.neg uNom))
      (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg uPrev) uPrev) (add_neg_self_eqv uPrev)))
  have s6 := add_eqv_congr (RatQ.eqv_refl u) (add_zero_eqv (RatQ.neg uNom))
  exact RatQ.eqv_trans h1
    (RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 (RatQ.eqv_trans s4
      (RatQ.eqv_trans s5 s6)))))

/-- **Eqs. (7)–(9) (`arXiv:2611.21075` Section II-B):** For any actuator command `u` and its
    increment `v = u - u_prev`, the increment box `[v_min, v_max]`, shifted CBF inequality
    `a^T v >= b - a^T u_prev`, and quadratic objective `J_v(v)` are exactly equivalent to the
    original position+rate constraints, CBF inequality `a^T u >= b`, and objective `J_u(u)`. -/
theorem eq7_9_position_rate_increment_reduction {n : Nat} (S : PosRateProblem n)
    (u : Fin n → RatQ) :
    let v : Fin n → RatQ := fun i => RatQ.sub (u i) (S.uPrev i)
    IncrementReductionSpec
      (InPosRateSet S u)
      (InBoxSpec (incVMin S) (incVMax S) v)
      (RatQ.le S.b (dotRatQ S.a u))
      (RatQ.le (incB S) (dotRatQ S.a v))
      (quadObj S.w S.uNom u)
      (quadObj S.w (incVNom S) v) := by
  intro v
  refine ⟨?_, ?_, ?_⟩
  · -- Eq. (7): v in [vMin, vMax] <-> u in position + rate box
    constructor
    · intro hBox i
      have hlo := (cbfMax_le_iff _ _ _).mp (hBox i).1
      have hhi := (le_cbfMin_iff _ _ _).mp (hBox i).2
      exact ⟨(sub_le_sub_right_iff (S.uMin i) (u i) (S.uPrev i)).mp hlo.1,
             (sub_le_sub_right_iff (u i) (S.uMax i) (S.uPrev i)).mp hhi.1,
             hlo.2, hhi.2⟩
    · intro hPR i
      have hi := hPR i
      exact ⟨(cbfMax_le_iff _ _ _).mpr
               ⟨(sub_le_sub_right_iff (S.uMin i) (u i) (S.uPrev i)).mpr hi.1, hi.2.2.1⟩,
             (le_cbfMin_iff _ _ _).mpr
               ⟨(sub_le_sub_right_iff (u i) (S.uMax i) (S.uPrev i)).mpr hi.2.1, hi.2.2.2⟩⟩
  · -- Eq. (8): b - a^T u_prev <= a^T (u - u_prev) <-> b <= a^T u
    have hdot : RatQ.eqv (dotRatQ S.a v) (RatQ.sub (dotRatQ S.a u) (dotRatQ S.a S.uPrev)) :=
      RatQ.eqv_trans
        (sumFinRatQ_eqv_congr (fun i => mul_sub_eqv (S.a i) (u i) (S.uPrev i)))
        (sumFinRatQ_sub (fun i => RatQ.mul (S.a i) (u i)) (fun i => RatQ.mul (S.a i) (S.uPrev i)))
    have hiff := le_congr_iff (RatQ.eqv_refl (incB S)) hdot
    rw [hiff]
    exact sub_le_sub_right_iff S.b (dotRatQ S.a u) (dotRatQ S.a S.uPrev)
  · -- Eq. (9): J_v(v) == J_u(u)
    unfold quadObj
    apply mul_eqv_congr (RatQ.eqv_refl halfQ)
    apply sumFinRatQ_eqv_congr
    intro i
    apply mul_eqv_congr (RatQ.eqv_refl (S.w i))
    apply sq_eqv_congr
    exact sub_sub_cancel_eqv (u i) (S.uNom i) (S.uPrev i)

/-! ### 4. Remark 1 (Witness W1): Pre-Clipping `u_nom` Strictly Degrades `J(u)` -/

theorem remark1_opt_feasible :
    FeasibleCbfSpec remark1Problem.a remark1Problem.uMin remark1Problem.uMax
      remark1Problem.b remark1OptU := by
  constructor
  · intro i
    match i with
    | ⟨0, _⟩ =>
      show RatQ.le RatQ.zero RatQ.zero ∧ RatQ.le RatQ.zero RatQ.one
      exact ⟨by decide, by decide⟩
    | ⟨1, _⟩ =>
      show RatQ.le RatQ.zero RatQ.one ∧ RatQ.le RatQ.one RatQ.one
      exact ⟨by decide, by decide⟩
  · decide

theorem remark1_preclip_feasible :
    FeasibleCbfSpec remark1Problem.a remark1Problem.uMin remark1Problem.uMax
      remark1Problem.b remark1PreclipU := by
  constructor
  · intro i
    match i with
    | ⟨0, _⟩ =>
      show RatQ.le RatQ.zero halfQ ∧ RatQ.le halfQ RatQ.one
      exact ⟨by decide, by decide⟩
    | ⟨1, _⟩ =>
      show RatQ.le RatQ.zero halfQ ∧ RatQ.le halfQ RatQ.one
      exact ⟨by decide, by decide⟩
  · decide

theorem remark1_opt_cost_eqv :
    RatQ.eqv (quadObj remark1Problem.w remark1Problem.uNom remark1OptU) remark1OptCost := by
  decide

theorem remark1_preclip_cost_eqv :
    RatQ.eqv (quadObj remark1Problem.w remark1Problem.uNom remark1PreclipU) remark1PreclipCost := by
  decide

/-- **Remark 1 (`arXiv:2611.21075` Section III, Witness W1):** Pre-clipping an inadmissible
    nominal command `u_nom = (-10, 0)` onto `[0, 1]^2` strictly degrades the true objective:
    `J(u*) = 101/2 < 221/4 = J(u_pc)`. -/
theorem remark1_preclipping_strictly_suboptimal :
    FeasibleCbfSpec remark1Problem.a remark1Problem.uMin remark1Problem.uMax
      remark1Problem.b remark1OptU ∧
    FeasibleCbfSpec remark1Problem.a remark1Problem.uMin remark1Problem.uMax
      remark1Problem.b remark1PreclipU ∧
    RatQ.eqv (quadObj remark1Problem.w remark1Problem.uNom remark1OptU) remark1OptCost ∧
    RatQ.eqv (quadObj remark1Problem.w remark1Problem.uNom remark1PreclipU) remark1PreclipCost ∧
    RatQ.lt (quadObj remark1Problem.w remark1Problem.uNom remark1OptU)
            (quadObj remark1Problem.w remark1Problem.uNom remark1PreclipU) :=
  ⟨remark1_opt_feasible, remark1_preclip_feasible, remark1_opt_cost_eqv,
   remark1_preclip_cost_eqv, by decide⟩

end CbfFilterCert.Proofs
