/-
  CbfFilterCert.Proofs.SaturationRedistribution — Pillar 4 Proofs:
  - Eq. (17) exact redistribution identity for arbitrary dimension `n`:
      `lambda_new - lambda == (sum_{i in V} a_i (u_tilde_i - u_bar_i)) / (sum_{i in F \ V} a_i^2 / w_i)`.
  - Strict multiplier monotonicity `lambda_new > lambda`, guaranteeing zero actuator release.
  - Proposition 2 (`arXiv:2611.21075` Section IV-A): Full executable soundness, KKT global
    optimality & uniqueness, and `<= n` pass bound of `algo2SaturationRedistribution` for `u_nom in U`.
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import CbfFilterCert.Spec.SaturationRedistribution
import CbfFilterCert.Proofs.BreakpointSweep

namespace CbfFilterCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open CbfFilterCert.Spec
open CbfFilterCert.Core

/-! ### 1. Exact Per-Coordinate Shift Identity & Violation Equivalence -/

private theorem sub_add_cancel_right_eqv (x y : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.sub x y) y) x := by
  unfold RatQ.sub
  exact RatQ.eqv_trans (add_assoc_eqv x (RatQ.neg y) y)
    (RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl x)
      (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg y) y) (add_neg_self_eqv y)))
      (add_zero_eqv x))

private theorem isNonzeroA_true_iff {n : Nat} (P : CbfProblem n) (i : Fin n) :
    isNonzeroA P i = true ↔ ¬ RatQ.eqv (P.a i) RatQ.zero := by
  unfold isNonzeroA
  cases hs : ratSign (P.a i) with
  | zero =>
    have hz := (ratSign_zero_iff (P.a i)).mp hs
    exact ⟨(fun h => by cases h), (fun hne => False.elim (hne hz))⟩
  | pos | neg =>
    have hnz : ¬ RatQ.eqv (P.a i) RatQ.zero := by
      intro hz
      have hsz := (ratSign_zero_iff (P.a i)).mpr hz
      rw [hs] at hsz; cases hsz
    exact ⟨fun _ => hnz, fun _ => rfl⟩

private theorem isNonzeroA_false_iff {n : Nat} (P : CbfProblem n) (i : Fin n) :
    isNonzeroA P i = false ↔ RatQ.eqv (P.a i) RatQ.zero := by
  unfold isNonzeroA
  cases hs : ratSign (P.a i) with
  | zero => exact ⟨fun _ => (ratSign_zero_iff (P.a i)).mp hs, fun _ => rfl⟩
  | pos | neg =>
    have hnz : ¬ RatQ.eqv (P.a i) RatQ.zero := by
      intro hz
      have hsz := (ratSign_zero_iff (P.a i)).mpr hz
      rw [hs] at hsz; cases hsz
    exact ⟨(fun h => by cases h), (fun hz => False.elim (hnz hz))⟩

private theorem coordSlope_pos {n : Nat} (P : CbfProblem n) (i : Fin n)
    (ha : ¬ RatQ.eqv (P.a i) RatQ.zero) : RatQ.lt RatQ.zero (coordSlope P i) := by
  unfold coordSlope
  have hdiv := divRaw_eqv_divPos (RatQ.sq (P.a i)) (P.w i) (P.w_pos i)
  exact lt_congr (RatQ.eqv_refl RatQ.zero) hdiv
    (divRaw_pos_of_pos_pos (sq_pos_of_ne_zero ha) (P.w_pos i))

private theorem coordSlope_nonneg {n : Nat} (P : CbfProblem n) (i : Fin n) :
    RatQ.le RatQ.zero (coordSlope P i) := by
  unfold coordSlope
  have hdiv := divRaw_eqv_divPos (RatQ.sq (P.a i)) (P.w i) (P.w_pos i)
  exact le_congr (RatQ.eqv_refl RatQ.zero) hdiv
    (divRaw_nonneg_of_nonneg_pos (RatQ.ratq_sq_nonneg (P.a i)) (P.w_pos i))

/-- Exact identity: `a_i * (u_tilde_i(lam) - u_nom_i) == coordSlope_i * lam`. -/
private theorem a_mul_shift_sub_nom {n : Nat} (P : CbfProblem n) (lam : RatQ) (i : Fin n) :
    RatQ.eqv (RatQ.mul (P.a i) (RatQ.sub (dualShiftCoord P lam i) (P.uNom i)))
             (RatQ.mul (coordSlope P i) lam) := by
  have hsub : RatQ.eqv (RatQ.sub (dualShiftCoord P lam i) (P.uNom i))
                       (RatQ.divPos (RatQ.mul lam (P.a i)) (P.w i) (P.w_pos i)) := by
    unfold dualShiftCoord RatQ.sub
    have s1 := add_assoc_eqv (P.uNom i) (RatQ.divPos (RatQ.mul lam (P.a i)) (P.w i) (P.w_pos i))
      (RatQ.neg (P.uNom i))
    have s2 := add_eqv_congr (RatQ.eqv_refl (P.uNom i))
      (RatQ.add_comm_eqv (RatQ.divPos (RatQ.mul lam (P.a i)) (P.w i) (P.w_pos i)) (RatQ.neg (P.uNom i)))
    have s3 := RatQ.eqv_symm (add_assoc_eqv (P.uNom i) (RatQ.neg (P.uNom i))
      (RatQ.divPos (RatQ.mul lam (P.a i)) (P.w i) (P.w_pos i)))
    have s4 := add_eqv_congr (add_neg_self_eqv (P.uNom i))
      (RatQ.eqv_refl (RatQ.divPos (RatQ.mul lam (P.a i)) (P.w i) (P.w_pos i)))
    exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 (RatQ.eqv_trans s4 (zero_add_eqv _))))
  have hw_nz : ¬ RatQ.eqv (P.w i) RatQ.zero := fun hz =>
    lt_irrefl RatQ.zero (lt_congr (RatQ.eqv_refl _) hz (P.w_pos i))
  have hc1 : RatQ.eqv
      (RatQ.mul (RatQ.mul (P.a i) (RatQ.divPos (RatQ.mul lam (P.a i)) (P.w i) (P.w_pos i))) (P.w i))
      (RatQ.mul (RatQ.sq (P.a i)) lam) := by
    have s1 := mul_assoc_eqv (P.a i) (RatQ.divPos (RatQ.mul lam (P.a i)) (P.w i) (P.w_pos i)) (P.w i)
    have s2 := mul_eqv_congr (RatQ.eqv_refl (P.a i))
      (divPos_mul_cancel (RatQ.mul lam (P.a i)) (P.w i) (P.w_pos i))
    have s3 := mul_eqv_congr (RatQ.eqv_refl (P.a i)) (RatQ.mul_comm_eqv lam (P.a i))
    have s4 := RatQ.eqv_symm (mul_assoc_eqv (P.a i) (P.a i) lam)
    exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 s4))
  have hc2 : RatQ.eqv
      (RatQ.mul (RatQ.mul (coordSlope P i) lam) (P.w i))
      (RatQ.mul (RatQ.sq (P.a i)) lam) := by
    unfold coordSlope
    have s1 := mul_assoc_eqv (RatQ.divPos (RatQ.sq (P.a i)) (P.w i) (P.w_pos i)) lam (P.w i)
    have s2 := mul_eqv_congr (RatQ.eqv_refl (RatQ.divPos (RatQ.sq (P.a i)) (P.w i) (P.w_pos i)))
      (RatQ.mul_comm_eqv lam (P.w i))
    have s3 := RatQ.eqv_symm (mul_assoc_eqv (RatQ.divPos (RatQ.sq (P.a i)) (P.w i) (P.w_pos i)) (P.w i) lam)
    have s4 := mul_eqv_congr (divPos_mul_cancel (RatQ.sq (P.a i)) (P.w i) (P.w_pos i)) (RatQ.eqv_refl lam)
    exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 s4))
  exact RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl (P.a i)) hsub)
    (eqv_of_mul_right_eqv hw_nz (RatQ.eqv_trans hc1 (RatQ.eqv_symm hc2)))

/-- Key identity connecting Algorithm 2 violation to saturation breakpoint:
    `a_i * (u_tilde_i(lam) - u_bar_i) == coordSlope_i * (lam - lamSat_i)` for `a_i != 0`. -/
theorem prop2_violation_eqv_slope_gap {n : Nat} (P : CbfProblem n) (lam : RatQ) (i : Fin n)
    (ha : ¬ RatQ.eqv (P.a i) RatQ.zero) :
    RatQ.eqv (RatQ.mul (P.a i) (RatQ.sub (dualShiftCoord P lam i) (alignedVec P i)))
             (RatQ.mul (coordSlope P i) (RatQ.sub lam (lamSat P i))) := by
  -- First show a_i * (u_bar_i - u_nom_i) == coordSlope_i * lamSat_i
  have hw_nz : ¬ RatQ.eqv (P.w i) RatQ.zero := fun hz =>
    lt_irrefl RatQ.zero (lt_congr (RatQ.eqv_refl _) hz (P.w_pos i))
  have hbar_gap : RatQ.eqv (RatQ.mul (P.a i) (RatQ.sub (alignedVec P i) (P.uNom i)))
                           (RatQ.mul (coordSlope P i) (lamSat P i)) := by
    -- Multiply both sides by w_i
    have h1 : RatQ.eqv (RatQ.mul (RatQ.mul (P.a i) (RatQ.sub (alignedVec P i) (P.uNom i))) (P.w i))
                       (RatQ.mul (P.a i) (RatQ.mul (P.w i) (RatQ.sub (alignedVec P i) (P.uNom i)))) := by
      have s1 := mul_assoc_eqv (P.a i) (RatQ.sub (alignedVec P i) (P.uNom i)) (P.w i)
      have s2 := mul_eqv_congr (RatQ.eqv_refl (P.a i))
        (RatQ.mul_comm_eqv (RatQ.sub (alignedVec P i) (P.uNom i)) (P.w i))
      exact RatQ.eqv_trans s1 s2
    have h2 : RatQ.eqv (RatQ.mul (RatQ.mul (coordSlope P i) (lamSat P i)) (P.w i))
                       (RatQ.mul (P.a i) (RatQ.mul (P.w i) (RatQ.sub (alignedVec P i) (P.uNom i)))) := by
      unfold coordSlope lamSat
      have s1 := mul_assoc_eqv (RatQ.divPos (RatQ.sq (P.a i)) (P.w i) (P.w_pos i))
        (divRaw (RatQ.mul (P.w i) (RatQ.sub (alignedVec P i) (P.uNom i))) (P.a i)) (P.w i)
      have s2 := mul_eqv_congr (RatQ.eqv_refl (RatQ.divPos (RatQ.sq (P.a i)) (P.w i) (P.w_pos i)))
        (RatQ.mul_comm_eqv (divRaw (RatQ.mul (P.w i) (RatQ.sub (alignedVec P i) (P.uNom i))) (P.a i)) (P.w i))
      have s3 := RatQ.eqv_symm (mul_assoc_eqv (RatQ.divPos (RatQ.sq (P.a i)) (P.w i) (P.w_pos i))
        (P.w i) (divRaw (RatQ.mul (P.w i) (RatQ.sub (alignedVec P i) (P.uNom i))) (P.a i)))
      have s4 := mul_eqv_congr (divPos_mul_cancel (RatQ.sq (P.a i)) (P.w i) (P.w_pos i))
        (RatQ.eqv_refl (divRaw (RatQ.mul (P.w i) (RatQ.sub (alignedVec P i) (P.uNom i))) (P.a i)))
      have s5 := mul_assoc_eqv (P.a i) (P.a i)
        (divRaw (RatQ.mul (P.w i) (RatQ.sub (alignedVec P i) (P.uNom i))) (P.a i))
      have s6 := mul_eqv_congr (RatQ.eqv_refl (P.a i))
        (mul_divRaw_cancel (RatQ.mul (P.w i) (RatQ.sub (alignedVec P i) (P.uNom i))) (P.a i) ha)
      exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3
        (RatQ.eqv_trans s4 (RatQ.eqv_trans s5 s6))))
    exact eqv_of_mul_right_eqv hw_nz (RatQ.eqv_trans h1 (RatQ.eqv_symm h2))
  -- Now u_tilde - u_bar == (u_tilde - u_nom) - (u_bar - u_nom)
  have hsub_split : RatQ.eqv (RatQ.sub (dualShiftCoord P lam i) (alignedVec P i))
      (RatQ.sub (RatQ.sub (dualShiftCoord P lam i) (P.uNom i))
                (RatQ.sub (alignedVec P i) (P.uNom i))) := by
    unfold RatQ.sub
    have hneg := neg_add_eqv (alignedVec P i) (RatQ.neg (P.uNom i))
    have hneg2 := RatQ.eqv_trans hneg
      (add_eqv_congr (RatQ.eqv_refl (RatQ.neg (alignedVec P i))) (neg_neg_eqv (P.uNom i)))
    have g1 := add_eqv_congr (RatQ.eqv_refl (RatQ.add (dualShiftCoord P lam i) (RatQ.neg (P.uNom i)))) hneg2
    have g2 := add_assoc_eqv (dualShiftCoord P lam i) (RatQ.neg (P.uNom i))
      (RatQ.add (RatQ.neg (alignedVec P i)) (P.uNom i))
    have g3 := add_eqv_congr (RatQ.eqv_refl (dualShiftCoord P lam i))
      (RatQ.eqv_symm (add_assoc_eqv (RatQ.neg (P.uNom i)) (RatQ.neg (alignedVec P i)) (P.uNom i)))
    have g4 := add_eqv_congr (RatQ.eqv_refl (dualShiftCoord P lam i))
      (add_eqv_congr (RatQ.add_comm_eqv (RatQ.neg (P.uNom i)) (RatQ.neg (alignedVec P i)))
        (RatQ.eqv_refl (P.uNom i)))
    have g5 := add_eqv_congr (RatQ.eqv_refl (dualShiftCoord P lam i))
      (add_assoc_eqv (RatQ.neg (alignedVec P i)) (RatQ.neg (P.uNom i)) (P.uNom i))
    have g6 := add_eqv_congr (RatQ.eqv_refl (dualShiftCoord P lam i))
      (add_eqv_congr (RatQ.eqv_refl (RatQ.neg (alignedVec P i)))
        (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg (P.uNom i)) (P.uNom i)) (add_neg_self_eqv (P.uNom i))))
    have g7 := add_eqv_congr (RatQ.eqv_refl (dualShiftCoord P lam i))
      (add_zero_eqv (RatQ.neg (alignedVec P i)))
    exact RatQ.eqv_symm (RatQ.eqv_trans g1 (RatQ.eqv_trans g2 (RatQ.eqv_trans g3
      (RatQ.eqv_trans g4 (RatQ.eqv_trans g5 (RatQ.eqv_trans g6 g7))))))
  have t1 := mul_eqv_congr (RatQ.eqv_refl (P.a i)) hsub_split
  have t2 := mul_sub_eqv (P.a i) (RatQ.sub (dualShiftCoord P lam i) (P.uNom i))
    (RatQ.sub (alignedVec P i) (P.uNom i))
  have t3 := sub_eqv_congr (a_mul_shift_sub_nom P lam i) hbar_gap
  have t4 := RatQ.eqv_symm (mul_sub_eqv (coordSlope P i) lam (lamSat P i))
  exact RatQ.eqv_trans t1 (RatQ.eqv_trans t2 (RatQ.eqv_trans t3 t4))

theorem prop2_violation_pos_iff_lamSat_lt {n : Nat} (P : CbfProblem n) (lam : RatQ) (i : Fin n)
    (ha : ¬ RatQ.eqv (P.a i) RatQ.zero) :
    RatQ.lt RatQ.zero (RatQ.mul (P.a i) (RatQ.sub (dualShiftCoord P lam i) (alignedVec P i))) ↔
    RatQ.lt (lamSat P i) lam := by
  rw [lt_congr_iff (RatQ.eqv_refl RatQ.zero) (prop2_violation_eqv_slope_gap P lam i ha)]
  have hsp := coordSlope_pos P i ha
  constructor
  · intro h
    cases hd : RatQ.bltRat (lamSat P i) lam with
    | true => exact (bltRat_true_iff _ _).mp hd
    | false =>
      have hle : RatQ.le lam (lamSat P i) := (bltRat_false_iff _ _).mp hd
      have hsub_le : RatQ.le (RatQ.sub lam (lamSat P i)) RatQ.zero := by
        have h0 := neg_le_neg ((sub_nonneg_iff (lamSat P i) lam).mpr hle)
        have hfl : RatQ.eqv (RatQ.neg (RatQ.sub (lamSat P i) lam)) (RatQ.sub lam (lamSat P i)) := by
          unfold RatQ.sub
          exact RatQ.eqv_trans (neg_add_eqv _ _)
            (RatQ.eqv_trans (RatQ.add_comm_eqv _ _)
              (add_eqv_congr (neg_neg_eqv _) (RatQ.eqv_refl _)))
        exact le_congr hfl (by show (-0 : Int) * 1 = 0 * 1; rfl) h0
      have hm := RatQ.mul_le_mul_of_nonneg_left hsub_le (le_of_lt hsp)
      have hm0 := le_congr (RatQ.eqv_refl _) (mul_zero_eqv (coordSlope P i)) hm
      exact False.elim (not_le_of_lt h hm0)
  · intro hlt
    exact mul_pos hsp ((sub_pos_iff lam (lamSat P i)).mpr hlt)

theorem prop2_violation_nonpos_iff_le_lamSat {n : Nat} (P : CbfProblem n) (lam : RatQ) (i : Fin n)
    (ha : ¬ RatQ.eqv (P.a i) RatQ.zero) :
    RatQ.le (RatQ.mul (P.a i) (RatQ.sub (dualShiftCoord P lam i) (alignedVec P i))) RatQ.zero ↔
    RatQ.le lam (lamSat P i) := by
  constructor
  · intro hle
    cases hd : RatQ.bltRat (lamSat P i) lam with
    | false => exact (bltRat_false_iff _ _).mp hd
    | true =>
      have hpos := (prop2_violation_pos_iff_lamSat_lt P lam i ha).mpr ((bltRat_true_iff _ _).mp hd)
      exact False.elim (not_le_of_lt hpos hle)
  · intro hle
    cases hd : RatQ.bltRat RatQ.zero (RatQ.mul (P.a i) (RatQ.sub (dualShiftCoord P lam i) (alignedVec P i))) with
    | false => exact (bltRat_false_iff _ _).mp hd
    | true =>
      have hlt := (prop2_violation_pos_iff_lamSat_lt P lam i ha).mp ((bltRat_true_iff _ _).mp hd)
      exact False.elim (not_le_of_lt hlt hle)

/-! ### 2. Eq. (17) Exact Redistribution Identity & Strict Multiplier Increase (Arbitrary `n`) -/

/-- **Proposition 2 / Eq. (17) (`arXiv:2611.21075`):**
    For any free set `F` (`satMask`) and violating subset `V subseteq F` (`vMask`),
    setting `S' = S cup V` (`satMask' i = satMask i || vMask i`) with remaining free slope
    `D_{F \ V} > 0`:
      `lambda_new - lambda == (sum_{i in V} a_i (u_tilde_i - u_bar_i)) / D_{F \ V}`. -/
theorem prop2_eq17_redistribution_lambda_identity {n : Nat} (P : CbfProblem n)
    (satMask vMask : Fin n → Bool)
    (hVsubF : ∀ i : Fin n, vMask i = true → isFreeCoord P satMask i = true)
    (hDF_pos : RatQ.lt RatQ.zero (freeSlopeSum P satMask))
    (hDF'_pos : RatQ.lt RatQ.zero (freeSlopeSum P (fun i => satMask i || vMask i))) :
    let satMask' : Fin n → Bool := fun i => satMask i || vMask i
    let lamOld := redistTrialLam P satMask
    let lamNew := redistTrialLam P satMask'
    RatQ.eqv (RatQ.sub lamNew lamOld)
             (divRaw (eq17ViolationExcess P vMask lamOld) (freeSlopeSum P satMask')) := by
  intro satMask' lamOld lamNew
  have hDF_nz : ¬ RatQ.eqv (freeSlopeSum P satMask) RatQ.zero := fun hz =>
    lt_irrefl RatQ.zero (lt_congr (RatQ.eqv_refl _) hz hDF_pos)
  have hDF'_nz : ¬ RatQ.eqv (freeSlopeSum P satMask') RatQ.zero := fun hz =>
    lt_irrefl RatQ.zero (lt_congr (RatQ.eqv_refl _) hz hDF'_pos)
  -- Show (lamNew - lamOld) * D_{F'} == eq17ViolationExcess P vMask lamOld!
  -- First, D_F == D_{F'} + D_V
  let DV := sumFinRatQ (fun i => match vMask i with | true => coordSlope P i | false => RatQ.zero)
  have hD_split : RatQ.eqv (freeSlopeSum P satMask) (RatQ.add (freeSlopeSum P satMask') DV) := by
    unfold freeSlopeSum
    refine RatQ.eqv_trans ?_ (sumFinRatQ_add _ _)
    apply sumFinRatQ_eqv_congr
    intro i
    cases hv : vMask i with
    | false =>
      have heq_f : isFreeCoord P satMask' i = isFreeCoord P satMask i := by
        unfold isFreeCoord; dsimp only [satMask']; rw [hv]
        cases satMask i <;> rfl
      rw [heq_f]
      exact RatQ.eqv_symm (add_zero_eqv _)
    | true =>
      have hf : isFreeCoord P satMask i = true := hVsubF i hv
      have hf' : isFreeCoord P satMask' i = false := by
        unfold isFreeCoord; dsimp only [satMask']; rw [hv]
        cases isNonzeroA P i <;> cases satMask i <;> rfl
      rw [hf, hf']
      exact RatQ.eqv_symm (zero_add_eqv (coordSlope P i))
  -- Second, fixedContrib(S') - fixedContrib(S) == sum_{i in V} a_i * (u_bar_i - u_nom_i)
  have hFC_diff : RatQ.eqv
      (RatQ.sub (fixedContrib P satMask') (fixedContrib P satMask))
      (sumFinRatQ (fun i =>
        match vMask i with
        | true => RatQ.mul (P.a i) (RatQ.sub (alignedVec P i) (P.uNom i))
        | false => RatQ.zero)) := by
    unfold fixedContrib
    refine RatQ.eqv_trans (RatQ.eqv_symm (sumFinRatQ_sub _ _)) ?_
    apply sumFinRatQ_eqv_congr
    intro i
    cases hv : vMask i with
    | false =>
      have hs' : satMask' i = satMask i := by
        dsimp only [satMask']; rw [hv]; cases satMask i <;> rfl
      rw [hs']
      exact sub_self_eqv _
    | true =>
      have hf : isFreeCoord P satMask i = true := hVsubF i hv
      unfold isFreeCoord at hf
      have ha : isNonzeroA P i = true := CertComb.bool_and_left hf
      have hnotS : (!(satMask i)) = true := CertComb.bool_and_right hf
      have hSfalse : satMask i = false := by
        cases hsm : satMask i with
        | false => rfl
        | true => rw [hsm] at hnotS; cases hnotS
      have hS'true : satMask' i = true := by dsimp only [satMask']; rw [hv]; cases satMask i <;> rfl
      rw [ha, hSfalse, hS'true]
      exact RatQ.eqv_symm (mul_sub_eqv (P.a i) (alignedVec P i) (P.uNom i))
  -- Third, (lamOld * D_V) - (fixedContrib(S') - fixedContrib(S)) == eq17ViolationExcess P vMask lamOld!
  have hexcess : RatQ.eqv
      (RatQ.sub (RatQ.mul lamOld DV) (RatQ.sub (fixedContrib P satMask') (fixedContrib P satMask)))
      (eq17ViolationExcess P vMask lamOld) := by
    have hmulV : RatQ.eqv (RatQ.mul lamOld DV)
        (sumFinRatQ (fun i =>
          match vMask i with
          | true => RatQ.mul (coordSlope P i) lamOld
          | false => RatQ.zero)) := by
      have s1 := RatQ.eqv_symm (sumFinRatQ_mul_left lamOld
        (fun i => match vMask i with | true => coordSlope P i | false => RatQ.zero))
      refine RatQ.eqv_trans s1 (sumFinRatQ_eqv_congr (fun i => ?_))
      cases vMask i with
      | true => exact RatQ.mul_comm_eqv lamOld (coordSlope P i)
      | false => exact mul_zero_eqv lamOld
    have s1 := sub_eqv_congr hmulV hFC_diff
    have s2 := RatQ.eqv_symm (sumFinRatQ_sub
      (fun i => match vMask i with | true => RatQ.mul (coordSlope P i) lamOld | false => RatQ.zero)
      (fun i => match vMask i with | true => RatQ.mul (P.a i) (RatQ.sub (alignedVec P i) (P.uNom i)) | false => RatQ.zero))
    refine RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (sumFinRatQ_eqv_congr (fun i => ?_)))
    cases vMask i with
    | false => exact sub_self_eqv RatQ.zero
    | true =>
      -- coordSlope_i * lamOld - a_i*(u_bar_i - u_nom_i)
      -- == a_i*(u_tilde_i - u_nom_i) - a_i*(u_bar_i - u_nom_i) == a_i*(u_tilde_i - u_bar_i)
      have t1 := sub_eqv_congr (RatQ.eqv_symm (a_mul_shift_sub_nom P lamOld i))
        (RatQ.eqv_refl (RatQ.mul (P.a i) (RatQ.sub (alignedVec P i) (P.uNom i))))
      have t2 := RatQ.eqv_symm (mul_sub_eqv (P.a i)
        (RatQ.sub (dualShiftCoord P lamOld i) (P.uNom i))
        (RatQ.sub (alignedVec P i) (P.uNom i)))
      have hcancel : RatQ.eqv
          (RatQ.sub (RatQ.sub (dualShiftCoord P lamOld i) (P.uNom i))
                    (RatQ.sub (alignedVec P i) (P.uNom i)))
          (RatQ.sub (dualShiftCoord P lamOld i) (alignedVec P i)) := by
        unfold RatQ.sub
        have hn := RatQ.eqv_trans (neg_add_eqv (alignedVec P i) (RatQ.neg (P.uNom i)))
          (add_eqv_congr (RatQ.eqv_refl (RatQ.neg (alignedVec P i))) (neg_neg_eqv (P.uNom i)))
        have g1 := add_eqv_congr (RatQ.eqv_refl (RatQ.add (dualShiftCoord P lamOld i) (RatQ.neg (P.uNom i)))) hn
        have g2 := add_assoc_eqv (dualShiftCoord P lamOld i) (RatQ.neg (P.uNom i))
          (RatQ.add (RatQ.neg (alignedVec P i)) (P.uNom i))
        have g3 := add_eqv_congr (RatQ.eqv_refl (dualShiftCoord P lamOld i))
          (RatQ.eqv_symm (add_assoc_eqv (RatQ.neg (P.uNom i)) (RatQ.neg (alignedVec P i)) (P.uNom i)))
        have g4 := add_eqv_congr (RatQ.eqv_refl (dualShiftCoord P lamOld i))
          (add_eqv_congr (RatQ.add_comm_eqv (RatQ.neg (P.uNom i)) (RatQ.neg (alignedVec P i)))
            (RatQ.eqv_refl (P.uNom i)))
        have g5 := add_eqv_congr (RatQ.eqv_refl (dualShiftCoord P lamOld i))
          (add_assoc_eqv (RatQ.neg (alignedVec P i)) (RatQ.neg (P.uNom i)) (P.uNom i))
        have g6 := add_eqv_congr (RatQ.eqv_refl (dualShiftCoord P lamOld i))
          (add_eqv_congr (RatQ.eqv_refl (RatQ.neg (alignedVec P i)))
            (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg (P.uNom i)) (P.uNom i)) (add_neg_self_eqv (P.uNom i))))
        have g7 := add_eqv_congr (RatQ.eqv_refl (dualShiftCoord P lamOld i))
          (add_zero_eqv (RatQ.neg (alignedVec P i)))
        exact RatQ.eqv_trans g1 (RatQ.eqv_trans g2 (RatQ.eqv_trans g3
          (RatQ.eqv_trans g4 (RatQ.eqv_trans g5 (RatQ.eqv_trans g6 g7)))))
      exact RatQ.eqv_trans t1 (RatQ.eqv_trans t2 (mul_eqv_congr (RatQ.eqv_refl (P.a i)) hcancel))
  -- Fourth: (lamNew - lamOld) * D_{F'} == (b - FC') - lamOld * D_{F'}
  -- and lamOld * (D_{F'} + D_V) == b - FC, so lamOld * D_{F'} == (b - FC) - lamOld * D_V
  -- hence (b - FC') - lamOld * D_{F'} == lamOld * D_V - (FC' - FC) == eq17ViolationExcess!
  have hmain : RatQ.eqv
      (RatQ.mul (RatQ.sub lamNew lamOld) (freeSlopeSum P satMask'))
      (eq17ViolationExcess P vMask lamOld) := by
    have hnew := divRaw_mul_cancel (RatQ.sub P.b (fixedContrib P satMask')) (freeSlopeSum P satMask') hDF'_nz
    have hold := divRaw_mul_cancel (RatQ.sub P.b (fixedContrib P satMask)) (freeSlopeSum P satMask) hDF_nz
    have hold_split : RatQ.eqv
        (RatQ.add (RatQ.mul lamOld (freeSlopeSum P satMask')) (RatQ.mul lamOld DV))
        (RatQ.sub P.b (fixedContrib P satMask)) :=
      RatQ.eqv_trans (RatQ.eqv_symm (mul_add_eqv lamOld (freeSlopeSum P satMask') DV))
        (RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl lamOld) (RatQ.eqv_symm hD_split)) hold)
    have hmul_sub := sub_mul_eqv lamNew lamOld (freeSlopeSum P satMask')
    have h1 := RatQ.eqv_trans hmul_sub
      (sub_eqv_congr hnew (RatQ.eqv_refl (RatQ.mul lamOld (freeSlopeSum P satMask'))))
    -- Show (b - FC') - X == Y - (FC' - FC) whenever X + Y == b - FC
    -- Equivalently: ((b - FC') - X) + (FC' - FC) == Y <-> (b - FC) - X == Y
    have hadd_check : RatQ.eqv
        (RatQ.add (RatQ.sub (RatQ.sub P.b (fixedContrib P satMask')) (RatQ.mul lamOld (freeSlopeSum P satMask')))
                  (RatQ.mul lamOld (freeSlopeSum P satMask')))
        (RatQ.add (RatQ.sub (RatQ.mul lamOld DV) (RatQ.sub (fixedContrib P satMask') (fixedContrib P satMask)))
                  (RatQ.mul lamOld (freeSlopeSum P satMask'))) := by
      have hl := sub_add_cancel_right_eqv (RatQ.sub P.b (fixedContrib P satMask'))
        (RatQ.mul lamOld (freeSlopeSum P satMask'))
      -- RHS = (lamOld*DV - (FC' - FC)) + lamOld*D_{F'} = (lamOld*D_{F'} + lamOld*DV) - (FC' - FC)
      --     = (b - FC) - (FC' - FC) = b - FC'
      have hr : RatQ.eqv
          (RatQ.add (RatQ.sub (RatQ.mul lamOld DV) (RatQ.sub (fixedContrib P satMask') (fixedContrib P satMask)))
                    (RatQ.mul lamOld (freeSlopeSum P satMask')))
          (RatQ.sub P.b (fixedContrib P satMask')) := by
        unfold RatQ.sub
        let X := RatQ.mul lamOld (freeSlopeSum P satMask')
        let Y := RatQ.mul lamOld DV
        let FC := fixedContrib P satMask
        let FC' := fixedContrib P satMask'
        -- (Y + -(FC' + -FC)) + X == (X + Y) + -(FC' + -FC)
        have s1 := RatQ.add_comm_eqv (RatQ.add Y (RatQ.neg (RatQ.add FC' (RatQ.neg FC)))) X
        have s2 := RatQ.eqv_symm (add_assoc_eqv X Y (RatQ.neg (RatQ.add FC' (RatQ.neg FC))))
        have s3 := add_eqv_congr hold_split (RatQ.eqv_refl (RatQ.neg (RatQ.add FC' (RatQ.neg FC))))
        -- (b + -FC) + -(FC' + -FC) == (b + -FC) + (-FC' + FC) == b + -FC'
        have hn := RatQ.eqv_trans (neg_add_eqv FC' (RatQ.neg FC))
          (add_eqv_congr (RatQ.eqv_refl (RatQ.neg FC')) (neg_neg_eqv FC))
        have s4 := add_eqv_congr (RatQ.eqv_refl (RatQ.add P.b (RatQ.neg FC))) hn
        have s5 := add_assoc_eqv P.b (RatQ.neg FC) (RatQ.add (RatQ.neg FC') FC)
        have s6 := add_eqv_congr (RatQ.eqv_refl P.b)
          (RatQ.eqv_symm (add_assoc_eqv (RatQ.neg FC) (RatQ.neg FC') FC))
        have s7 := add_eqv_congr (RatQ.eqv_refl P.b)
          (add_eqv_congr (RatQ.add_comm_eqv (RatQ.neg FC) (RatQ.neg FC')) (RatQ.eqv_refl FC))
        have s8 := add_eqv_congr (RatQ.eqv_refl P.b)
          (add_assoc_eqv (RatQ.neg FC') (RatQ.neg FC) FC)
        have s9 := add_eqv_congr (RatQ.eqv_refl P.b)
          (add_eqv_congr (RatQ.eqv_refl (RatQ.neg FC'))
            (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg FC) FC) (add_neg_self_eqv FC)))
        have s10 := add_eqv_congr (RatQ.eqv_refl P.b) (add_zero_eqv (RatQ.neg FC'))
        exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 (RatQ.eqv_trans s4
          (RatQ.eqv_trans s5 (RatQ.eqv_trans s6 (RatQ.eqv_trans s7
            (RatQ.eqv_trans s8 (RatQ.eqv_trans s9 s10))))))))
      exact RatQ.eqv_trans hl (RatQ.eqv_symm hr)
    have hcancel_add : RatQ.eqv
        (RatQ.sub (RatQ.sub P.b (fixedContrib P satMask')) (RatQ.mul lamOld (freeSlopeSum P satMask')))
        (RatQ.sub (RatQ.mul lamOld DV) (RatQ.sub (fixedContrib P satMask') (fixedContrib P satMask))) := by
      -- Subtract X from both sides of hadd_check
      exact RatQ.le_antisymm_eqv
        (add_le_add_left_iff.mp (le_congr (RatQ.add_comm_eqv _ _) (RatQ.add_comm_eqv _ _) (RatQ.le_of_eqv hadd_check)))
        (add_le_add_left_iff.mp (le_congr (RatQ.add_comm_eqv _ _) (RatQ.add_comm_eqv _ _) (RatQ.le_of_eqv (RatQ.eqv_symm hadd_check))))
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans hcancel_add hexcess)
  -- Divide hmain by D_{F'} != 0
  have hdiv_cancel := divRaw_mul_cancel (eq17ViolationExcess P vMask lamOld) (freeSlopeSum P satMask') hDF'_nz
  exact eqv_of_mul_right_eqv hDF'_nz (RatQ.eqv_trans hmain (RatQ.eqv_symm hdiv_cancel))

/-- **Proposition 2 Strict Multiplier Increase:** Whenever `V` is nonempty (every `i in V`
    violates `a_i (u_tilde_i - u_bar_i) > 0`) and `D_{F \ V} > 0`, `lambda_new > lambda_old`. -/
theorem prop2_eq17_strict_lambda_increase {n : Nat} (P : CbfProblem n)
    (satMask : Fin n → Bool)
    (hDF_pos : RatQ.lt RatQ.zero (freeSlopeSum P satMask))
    (i0 : Fin n) (hV0 : isViolatingCoord P satMask (redistTrialLam P satMask) i0 = true)
    (hDF'_pos : RatQ.lt RatQ.zero
      (freeSlopeSum P (fun i => satMask i || isViolatingCoord P satMask (redistTrialLam P satMask) i))) :
    let lamOld := redistTrialLam P satMask
    let satMask' : Fin n → Bool := fun i => satMask i || isViolatingCoord P satMask lamOld i
    RatQ.lt lamOld (redistTrialLam P satMask') := by
  intro lamOld satMask'
  let vMask := isViolatingCoord P satMask lamOld
  have hVsubF : ∀ i : Fin n, vMask i = true → isFreeCoord P satMask i = true := by
    intro i hv
    exact CertComb.bool_and_left hv
  have hid := prop2_eq17_redistribution_lambda_identity P satMask vMask hVsubF hDF_pos hDF'_pos
  -- Show eq17ViolationExcess > 0
  have hex_pos : RatQ.lt RatQ.zero (eq17ViolationExcess P vMask lamOld) := by
    unfold eq17ViolationExcess
    refine sumFinRatQ_pos ?_ i0 ?_
    · intro i
      cases hv : vMask i with
      | false => exact RatQ.le_refl RatQ.zero
      | true => exact le_of_lt ((bltRat_true_iff _ _).mp (CertComb.bool_and_right hv))
    · dsimp only [vMask, lamOld]
      rw [hV0]
      exact (bltRat_true_iff _ _).mp (CertComb.bool_and_right hV0)
  have hdiv_pos : RatQ.lt RatQ.zero (divRaw (eq17ViolationExcess P vMask lamOld) (freeSlopeSum P satMask')) :=
    divRaw_pos_of_pos_pos hex_pos hDF'_pos
  exact (sub_pos_iff (redistTrialLam P satMask') lamOld).mp
    (lt_congr (RatQ.eqv_refl RatQ.zero) (RatQ.eqv_symm hid) hdiv_pos)

/-- **Zero Actuator Release:** Any coordinate already saturated at `lamOld` (`lamSat_i <= lamOld`)
    remains strictly saturated at `lamNew > lamOld` (`u_i(lamNew) == u_bar_i`). -/
theorem prop2_zero_actuator_release {n : Nat} (P : CbfProblem n) (i : Fin n)
    (ha : ¬ RatQ.eqv (P.a i) RatQ.zero) (lamOld lamNew : RatQ)
    (hSatOld : RatQ.le (lamSat P i) lamOld) (hInc : RatQ.lt lamOld lamNew) :
    RatQ.lt (lamSat P i) lamNew ∧ RatQ.eqv (dualCoord P lamNew i) (alignedVec P i) := by
  have hlt := RatQ.lt_of_le_of_lt hSatOld hInc
  exact ⟨hlt, eq11_dualCoord_above_sat P lamNew i ha (le_of_lt hlt)⟩

/-! ### 3. Full Executable Soundness, Optimality & `<= n` Pass Bound of Algorithm 2 -/

private theorem anyFinAux_true_iff {n : Nat} (p : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n),
      anyFinAux p k hk = true ↔ ∃ (j : Nat) (hj : j < k), p ⟨j, Nat.lt_of_lt_of_le hj hk⟩ = true
  | 0, _ => ⟨(fun h => by cases h), (fun ⟨_, hj, _⟩ => False.elim (Nat.not_lt_zero _ hj))⟩
  | k + 1, hk => by
    unfold anyFinAux
    constructor
    · intro h
      cases CertComb.bool_or_cases h with
      | inl hl => exact ⟨k, Nat.lt_succ_self k, hl⟩
      | inr hr =>
        have ⟨j, hj, hpj⟩ := (anyFinAux_true_iff p k (Nat.le_of_succ_le hk)).mp hr
        exact ⟨j, Nat.lt_succ_of_lt hj, hpj⟩
    · intro ⟨j, hj, hpj⟩
      cases hjk : Nat.decEq j k with
      | isTrue heq =>
        subst heq
        rw [hpj]; rfl
      | isFalse hne =>
        have hjlt : j < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hne
        have hr := (anyFinAux_true_iff p k (Nat.le_of_succ_le hk)).mpr ⟨j, hjlt, hpj⟩
        rw [hr]; cases p ⟨k, hk⟩ <;> rfl

private theorem anyFin_true_iff {n : Nat} (p : Fin n → Bool) :
    anyFin p = true ↔ ∃ i : Fin n, p i = true := by
  constructor
  · intro h
    have ⟨j, hj, hpj⟩ := (anyFinAux_true_iff p n (Nat.le_refl n)).mp h
    exact ⟨⟨j, hj⟩, hpj⟩
  · intro ⟨i, hpi⟩
    exact (anyFinAux_true_iff p n (Nat.le_refl n)).mpr ⟨i.val, i.isLt, hpi⟩

private theorem anyFin_false_iff {n : Nat} (p : Fin n → Bool) :
    anyFin p = false ↔ ∀ i : Fin n, p i = false := by
  constructor
  · intro h i
    cases hpi : p i with
    | false => rfl
    | true =>
      have ht := (anyFin_true_iff p).mpr ⟨i, hpi⟩
      rw [h] at ht; cases ht
  · intro hall
    cases ha : anyFin p with
    | false => rfl
    | true =>
      have ⟨i, hpi⟩ := (anyFin_true_iff p).mp ha
      rw [hall i] at hpi; cases hpi

private theorem cbfCountFinAux_le {n : Nat} (p : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), cbfCountFinAux p k hk ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    unfold cbfCountFinAux
    have ih := cbfCountFinAux_le p k (Nat.le_of_succ_le hk)
    cases p ⟨k, hk⟩ with
    | false =>
      show 0 + cbfCountFinAux p k (Nat.le_of_succ_le hk) ≤ k + 1
      rw [Nat.zero_add]
      exact Nat.le_succ_of_le ih
    | true =>
      show 1 + cbfCountFinAux p k (Nat.le_of_succ_le hk) ≤ k + 1
      rw [Nat.add_comm 1 _]
      exact Nat.succ_le_succ ih

private theorem cbfCountFinAux_strict_drop {n : Nat} (p q : Fin n → Bool)
    (himp : ∀ i : Fin n, q i = true → p i = true) :
    ∀ (k : Nat) (hk : k ≤ n),
      cbfCountFinAux q k hk ≤ cbfCountFinAux p k hk ∧
      (∀ (j : Nat) (hj : j < k),
        p ⟨j, Nat.lt_of_lt_of_le hj hk⟩ = true →
        q ⟨j, Nat.lt_of_lt_of_le hj hk⟩ = false →
        cbfCountFinAux q k hk < cbfCountFinAux p k hk) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Nat.le_refl 0, fun _ hj _ _ => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ k ih =>
    intro hk
    have ih' := ih (Nat.le_of_succ_le hk)
    have hstep :
        (match q ⟨k, hk⟩ with | true => 1 | false => 0) ≤
        (match p ⟨k, hk⟩ with | true => 1 | false => 0) := by
      cases hqk : q ⟨k, hk⟩ with
      | false => exact Nat.zero_le _
      | true =>
        rw [himp ⟨k, hk⟩ hqk]
        exact Nat.le_refl 1
    refine ⟨Nat.add_le_add hstep ih'.1, ?_⟩
    intro j hj hpj hqj
    show (match q ⟨k, hk⟩ with | true => 1 | false => 0) + cbfCountFinAux q k (Nat.le_of_succ_le hk) <
         (match p ⟨k, hk⟩ with | true => 1 | false => 0) + cbfCountFinAux p k (Nat.le_of_succ_le hk)
    cases hjk : Nat.decEq j k with
    | isTrue heq =>
      subst heq
      rw [hpj, hqj]
      exact Nat.add_lt_add_of_lt_of_le Nat.zero_lt_one ih'.1
    | isFalse hne =>
      have hjlt : j < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hne
      exact Nat.add_lt_add_of_le_of_lt hstep (ih'.2 j hjlt hpj hqj)

private theorem freeSlopeSum_pos_of_free {n : Nat} (P : CbfProblem n)
    (satMask : Fin n → Bool) (i0 : Fin n) (hf0 : isFreeCoord P satMask i0 = true) :
    RatQ.lt RatQ.zero (freeSlopeSum P satMask) := by
  unfold freeSlopeSum
  refine sumFinRatQ_pos ?_ i0 ?_
  · intro i
    cases isFreeCoord P satMask i with
    | false => exact RatQ.le_refl RatQ.zero
    | true => exact coordSlope_nonneg P i
  · rw [hf0]
    exact coordSlope_pos P i0 ((isNonzeroA_true_iff P i0).mp (CertComb.bool_and_left hf0))

private theorem freeSlopeSum_zero_means_no_free {n : Nat} (P : CbfProblem n)
    (satMask : Fin n → Bool) (hD0 : RatQ.eqv (freeSlopeSum P satMask) RatQ.zero) :
    ∀ i : Fin n, isFreeCoord P satMask i = false := by
  intro i
  cases hf : isFreeCoord P satMask i with
  | false => rfl
  | true =>
    have hpos := freeSlopeSum_pos_of_free P satMask i hf
    exact False.elim (lt_irrefl RatQ.zero (lt_congr (RatQ.eqv_refl _) hD0 hpos))

private theorem freeCount_zero_means_no_free {n : Nat} (P : CbfProblem n)
    (satMask : Fin n → Bool) (h0 : cbfCountFin (isFreeCoord P satMask) = 0) :
    ∀ i : Fin n, isFreeCoord P satMask i = false := by
  have aux : ∀ (k : Nat) (hk : k ≤ n), cbfCountFinAux (isFreeCoord P satMask) k hk = 0 →
      ∀ (j : Nat) (hj : j < k), isFreeCoord P satMask ⟨j, Nat.lt_of_lt_of_le hj hk⟩ = false := by
    intro k
    induction k with
    | zero => intro _ _ _ hj; exact False.elim (Nat.not_lt_zero _ hj)
    | succ k ih =>
      intro hk hcz j hj
      unfold cbfCountFinAux at hcz
      cases hfk : isFreeCoord P satMask ⟨k, hk⟩ with
      | true =>
        rw [hfk] at hcz
        have hcz' : cbfCountFinAux (isFreeCoord P satMask) k (Nat.le_of_succ_le hk) + 1 = 0 := by
          rw [Nat.add_comm _ 1]
          exact hcz
        exact False.elim (Nat.succ_ne_zero _ hcz')
      | false =>
        rw [hfk, Nat.zero_add] at hcz
        cases hjk : Nat.decEq j k with
        | isTrue heq => subst heq; exact hfk
        | isFalse hne =>
          exact ih (Nat.le_of_succ_le hk) hcz j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hne)
  intro i
  exact aux n (Nat.le_refl n) h0 i.val i.isLt

/-- Core impossibility lemma: if `b <= M` and `V != empty` with `D_F > 0`, then `F \ V` MUST
    still be nonempty (`D_{F \ V} > 0`) — otherwise every free coordinate exceeded `u_bar_i`,
    implying `M < b`, contradiction! -/
private theorem remaining_free_nonempty_of_b_le_M {n : Nat} (P : CbfProblem n)
    (satMask : Fin n → Bool)
    (hbM : RatQ.le P.b (maxAuthority P))
    (hDF_pos : RatQ.lt RatQ.zero (freeSlopeSum P satMask))
    (i0 : Fin n) (hV0 : isViolatingCoord P satMask (redistTrialLam P satMask) i0 = true) :
    let lam := redistTrialLam P satMask
    let satMask' : Fin n → Bool := fun i => satMask i || isViolatingCoord P satMask lam i
    ∃ j : Fin n, isFreeCoord P satMask' j = true := by
  intro lam satMask'
  cases hany : anyFin (isFreeCoord P satMask') with
  | true => exact (anyFin_true_iff _).mp hany
  | false =>
    -- Every coordinate in F was in V! Then dot(a, u_bar) < dot(a, u_trial) == b <= M, contradiction!
    have hnoF' := (anyFin_false_iff _).mp hany
    have hDF_nz : ¬ RatQ.eqv (freeSlopeSum P satMask) RatQ.zero := fun hz =>
      lt_irrefl RatQ.zero (lt_congr (RatQ.eqv_refl _) hz hDF_pos)
    -- Show dot(a, u_trial) == b, where u_trial_i = u_bar_i on S, u_tilde_i on F, u_nom_i on a_i=0
    have hdot_trial : RatQ.eqv (dotRatQ P.a (redistCandidateU P satMask lam)) P.b := by
      have hterm : RatQ.eqv (dotRatQ P.a (redistCandidateU P satMask lam))
          (RatQ.add (fixedContrib P satMask) (RatQ.mul lam (freeSlopeSum P satMask))) := by
        have hmul_sum : RatQ.eqv (RatQ.mul lam (freeSlopeSum P satMask))
            (sumFinRatQ (fun i =>
              match isFreeCoord P satMask i with
              | true => RatQ.mul (coordSlope P i) lam
              | false => RatQ.zero)) := by
          refine RatQ.eqv_trans (RatQ.eqv_symm (sumFinRatQ_mul_left lam _)) (sumFinRatQ_eqv_congr (fun i => ?_))
          cases isFreeCoord P satMask i with
          | true => exact RatQ.mul_comm_eqv lam (coordSlope P i)
          | false => exact mul_zero_eqv lam
        refine RatQ.eqv_trans ?_
          (RatQ.eqv_trans (sumFinRatQ_add _ _) (add_eqv_congr (RatQ.eqv_refl _) (RatQ.eqv_symm hmul_sum)))
        apply sumFinRatQ_eqv_congr
        intro i
        unfold redistCandidateU
        cases ha : isNonzeroA P i with
        | false =>
          have haz := (isNonzeroA_false_iff P i).mp ha
          have hf : isFreeCoord P satMask i = false := by unfold isFreeCoord; rw [ha]; rfl
          rw [hf]
          exact RatQ.eqv_trans (RatQ.eqv_trans (mul_eqv_congr haz (RatQ.eqv_refl _)) (zero_mul_eqv _))
            (RatQ.eqv_symm (add_zero_eqv RatQ.zero))
        | true =>
          cases hsm : satMask i with
          | true =>
            have hf : isFreeCoord P satMask i = false := by unfold isFreeCoord; rw [ha, hsm]; rfl
            rw [hf]
            exact RatQ.eqv_symm (add_zero_eqv _)
          | false =>
            have hf : isFreeCoord P satMask i = true := by unfold isFreeCoord; rw [ha, hsm]; rfl
            rw [hf]
            -- a_i * u_tilde_i == a_i * u_nom_i + coordSlope_i * lam
            have h1 := a_mul_shift_sub_nom P lam i
            have h2 := RatQ.eqv_trans (RatQ.eqv_symm (mul_sub_eqv (P.a i) (dualShiftCoord P lam i) (P.uNom i)))
              (RatQ.eqv_refl _)
            have h3 := RatQ.eqv_trans (RatQ.eqv_symm (sub_add_cancel_right_eqv
              (RatQ.mul (P.a i) (dualShiftCoord P lam i)) (RatQ.mul (P.a i) (P.uNom i))))
              (RatQ.add_comm_eqv _ _)
            exact RatQ.eqv_trans h3 (add_eqv_congr (RatQ.eqv_refl _)
              (RatQ.eqv_trans h2 h1))
      have hcancel := divRaw_mul_cancel (RatQ.sub P.b (fixedContrib P satMask)) (freeSlopeSum P satMask) hDF_nz
      have hsum_b := RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl (fixedContrib P satMask)) hcancel)
        (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (sub_add_cancel_right_eqv P.b (fixedContrib P satMask)))
      exact RatQ.eqv_trans hterm hsum_b
    -- Now every i has a_i * u_bar_i <= a_i * u_trial_i, and STRICT at i0!
    have hlt_trial : RatQ.lt (dotRatQ P.a (alignedVec P)) (dotRatQ P.a (redistCandidateU P satMask lam)) := by
      refine sumFinRatQ_lt_sum ?_ i0 ?_
      · intro i
        unfold redistCandidateU
        cases ha : isNonzeroA P i with
        | false =>
          have haz := (isNonzeroA_false_iff P i).mp ha
          exact RatQ.le_of_eqv (RatQ.eqv_trans
            (RatQ.eqv_trans (mul_eqv_congr haz (RatQ.eqv_refl _)) (zero_mul_eqv _))
            (RatQ.eqv_symm (RatQ.eqv_trans (mul_eqv_congr haz (RatQ.eqv_refl _)) (zero_mul_eqv _))))
        | true =>
          cases hsm : satMask i with
          | true => exact RatQ.le_refl _
          | false =>
            -- Must be violating since not free in satMask'!
            have hvi : isViolatingCoord P satMask lam i = true := by
              cases hv : isViolatingCoord P satMask lam i with
              | true => rfl
              | false =>
                have hf' := hnoF' i
                unfold isFreeCoord at hf'; dsimp only [satMask'] at hf'
                rw [ha, hsm, hv] at hf'; cases hf'
            have hpos := (bltRat_true_iff _ _).mp (CertComb.bool_and_right hvi)
            have hdiff := lt_congr (RatQ.eqv_refl RatQ.zero)
              (mul_sub_eqv (P.a i) (dualShiftCoord P lam i) (alignedVec P i)) hpos
            exact le_of_lt ((sub_pos_iff _ _).mp hdiff)
      · have hf0 : isFreeCoord P satMask i0 = true := CertComb.bool_and_left hV0
        unfold isFreeCoord at hf0
        have ha0 : isNonzeroA P i0 = true := CertComb.bool_and_left hf0
        have hns0 : (!(satMask i0)) = true := CertComb.bool_and_right hf0
        have hsm0 : satMask i0 = false := by
          cases hm : satMask i0 with
          | false => rfl
          | true => rw [hm] at hns0; cases hns0
        unfold redistCandidateU
        rw [ha0, hsm0]
        have hpos := (bltRat_true_iff _ _).mp (CertComb.bool_and_right hV0)
        have hdiff := lt_congr (RatQ.eqv_refl RatQ.zero)
          (mul_sub_eqv (P.a i0) (dualShiftCoord P lam i0) (alignedVec P i0)) hpos
        exact (sub_pos_iff _ _).mp hdiff
    have hM_lt_b : RatQ.lt (maxAuthority P) P.b :=
      lt_congr (prop1_aligned_dot_eqv_M P) hdot_trial hlt_trial
    exact False.elim (not_le_of_lt hM_lt_b hbM)

/-- Loop invariant for Algorithm 2 (`algo2Loop`):
    - `u_nom in U`, `b <= M`
    - `freeCount <= fuel`
    - `passesDone + freeCount <= n`
    - `0 < freeSlopeSum` (at least one free coordinate)
    - `0 <= redistTrialLam` (nonnegative multiplier)
    - Zero-release invariant: every `i` with `satMask i = true` has `a_i != 0` and `lamSat_i <= redistTrialLam`! -/
private theorem algo2Loop_sound {n : Nat} (P : CbfProblem n)
    (hadm : InBoxSpec P.uMin P.uMax P.uNom)
    (hbM : RatQ.le P.b (maxAuthority P)) :
    ∀ (fuel : Nat) (satMask : Fin n → Bool) (passesDone : Nat),
      cbfCountFin (isFreeCoord P satMask) ≤ fuel →
      passesDone + cbfCountFin (isFreeCoord P satMask) ≤ n →
      RatQ.lt RatQ.zero (freeSlopeSum P satMask) →
      RatQ.le RatQ.zero (redistTrialLam P satMask) →
      (∀ i : Fin n, satMask i = true →
        ¬ RatQ.eqv (P.a i) RatQ.zero ∧ RatQ.le (lamSat P i) (redistTrialLam P satMask)) →
      (algo2Loop P fuel satMask passesDone).feasible = true ∧
      GlobalOptUniqueSpec P.a P.uMin P.uMax P.b (quadObj P.w P.uNom)
        (algo2Loop P fuel satMask passesDone).u ∧
      (algo2Loop P fuel satMask passesDone).passes ≤ n
  | 0, satMask, _, hle_fuel, _, hDF_pos, _, _ => by
    have hcz : cbfCountFin (isFreeCoord P satMask) = 0 := Nat.eq_zero_of_le_zero hle_fuel
    have hno := freeCount_zero_means_no_free P satMask hcz
    have hD0 : RatQ.eqv (freeSlopeSum P satMask) RatQ.zero := by
      unfold freeSlopeSum
      refine RatQ.eqv_trans (sumFinRatQ_eqv_congr (fun i => ?_)) sumFinRatQ_zero
      rw [hno i]; exact RatQ.eqv_refl RatQ.zero
    exact False.elim (lt_irrefl RatQ.zero (lt_congr (RatQ.eqv_refl _) hD0 hDF_pos))
  | fuel + 1, satMask, passesDone, hle_fuel, hpass_bound, hDF_pos, hlam_nn, hSatInv => by
    have hDF_nz : ¬ RatQ.eqv (freeSlopeSum P satMask) RatQ.zero := fun hz =>
      lt_irrefl RatQ.zero (lt_congr (RatQ.eqv_refl _) hz hDF_pos)
    unfold algo2Loop
    dsimp only
    cases hDF_beq : RatQ.beqRat (freeSlopeSum P satMask) RatQ.zero with
    | true =>
      exact False.elim (hDF_nz ((beqRat_true_iff _ _).mp hDF_beq))
    | false =>
      let lam := redistTrialLam P satMask
      let vMask := isViolatingCoord P satMask lam
      cases hany : anyFin (isViolatingCoord P satMask (redistTrialLam P satMask)) with
    | false =>
      -- V = empty! Prove redistCandidateU == dualVec P lam and dot(a, u) == b!
      have hnoV : ∀ i : Fin n, vMask i = false := (anyFin_false_iff vMask).mp hany
      have hu_eq_dual : ∀ i : Fin n, RatQ.eqv (redistCandidateU P satMask lam i) (dualCoord P lam i) := by
        intro i
        unfold redistCandidateU
        cases ha : isNonzeroA P i with
        | false =>
          have haz := (isNonzeroA_false_iff P i).mp ha
          -- a_i == 0, so dualShiftCoord = u_nom_i + 0 == u_nom_i, and u_nom_i in [uMin, uMax]
          have hshift : RatQ.eqv (dualShiftCoord P lam i) (P.uNom i) := by
            unfold dualShiftCoord
            have hm0 : RatQ.eqv (RatQ.mul lam (P.a i)) RatQ.zero :=
              RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl lam) haz) (mul_zero_eqv lam)
            have hdiv0 : RatQ.eqv (RatQ.divPos (RatQ.mul lam (P.a i)) (P.w i) (P.w_pos i)) RatQ.zero := by
              have hd := RatQ.eqv_symm (divRaw_eqv_divPos (RatQ.mul lam (P.a i)) (P.w i) (P.w_pos i))
              have hwnz : ¬ RatQ.eqv (P.w i) RatQ.zero := fun hz =>
                lt_irrefl RatQ.zero (lt_congr (RatQ.eqv_refl _) hz (P.w_pos i))
              have hmul := RatQ.eqv_trans (divPos_mul_cancel (RatQ.mul lam (P.a i)) (P.w i) (P.w_pos i)) hm0
              exact eqv_of_mul_right_eqv hwnz (RatQ.eqv_trans hmul (RatQ.eqv_symm (zero_mul_eqv (P.w i))))
            exact RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl (P.uNom i)) hdiv0) (add_zero_eqv (P.uNom i))
          have hclip_eq : RatQ.eqv (dualCoord P lam i) (cbfClip (P.uNom i) (P.uMin i) (P.uMax i)) :=
            RatQ.le_antisymm_eqv
              (cbfClip_monotone (RatQ.le_of_eqv hshift))
              (cbfClip_monotone (RatQ.le_of_eqv (RatQ.eqv_symm hshift)))
          exact RatQ.eqv_symm (RatQ.eqv_trans hclip_eq (cbfClip_eqv_self (hadm i).1 (hadm i).2))
        | true =>
          have hanz := (isNonzeroA_true_iff P i).mp ha
          cases hsm : satMask i with
          | true =>
            exact RatQ.eqv_symm (eq11_dualCoord_above_sat P lam i hanz (hSatInv i hsm).2)
          | false =>
            have hfi : isFreeCoord P satMask i = true := by unfold isFreeCoord; rw [ha, hsm]; rfl
            have hnv : vMask i = false := hnoV i
            unfold vMask isViolatingCoord at hnv
            rw [hfi] at hnv
            have hnonpos : RatQ.le (RatQ.mul (P.a i) (RatQ.sub (dualShiftCoord P lam i) (alignedVec P i)))
                                   RatQ.zero := (bltRat_false_iff _ _).mp hnv
            have hle_sat : RatQ.le lam (lamSat P i) :=
              (prop2_violation_nonpos_iff_le_lamSat P lam i hanz).mp hnonpos
            have hrel_le : RatQ.le (lamRel P i) lam :=
              RatQ.le_trans (eq12_admissible_breakpoint_signs P i (hadm i).1 (hadm i).2 hanz).1 hlam_nn
            exact RatQ.eqv_symm (eq11_dualCoord_free P lam i hanz hrel_le hle_sat)
      -- Show dualPhi P lam == P.b
      have hdot_u : RatQ.eqv (dotRatQ P.a (redistCandidateU P satMask lam)) P.b := by
        have hterm : RatQ.eqv (dotRatQ P.a (redistCandidateU P satMask lam))
            (RatQ.add (fixedContrib P satMask) (RatQ.mul lam (freeSlopeSum P satMask))) := by
          have hmul_sum : RatQ.eqv (RatQ.mul lam (freeSlopeSum P satMask))
              (sumFinRatQ (fun i =>
                match isFreeCoord P satMask i with
                | true => RatQ.mul (coordSlope P i) lam
                | false => RatQ.zero)) := by
            refine RatQ.eqv_trans (RatQ.eqv_symm (sumFinRatQ_mul_left lam _)) (sumFinRatQ_eqv_congr (fun i => ?_))
            cases isFreeCoord P satMask i with
            | true => exact RatQ.mul_comm_eqv lam (coordSlope P i)
            | false => exact mul_zero_eqv lam
          refine RatQ.eqv_trans ?_
            (RatQ.eqv_trans (sumFinRatQ_add _ _) (add_eqv_congr (RatQ.eqv_refl _) (RatQ.eqv_symm hmul_sum)))
          apply sumFinRatQ_eqv_congr
          intro i
          unfold redistCandidateU
          cases ha : isNonzeroA P i with
          | false =>
            have haz := (isNonzeroA_false_iff P i).mp ha
            have hf : isFreeCoord P satMask i = false := by unfold isFreeCoord; rw [ha]; rfl
            rw [hf]
            exact RatQ.eqv_trans (RatQ.eqv_trans (mul_eqv_congr haz (RatQ.eqv_refl _)) (zero_mul_eqv _))
              (RatQ.eqv_symm (add_zero_eqv RatQ.zero))
          | true =>
            cases hsm : satMask i with
            | true =>
              have hf : isFreeCoord P satMask i = false := by unfold isFreeCoord; rw [ha, hsm]; rfl
              rw [hf]
              exact RatQ.eqv_symm (add_zero_eqv _)
            | false =>
              have hf : isFreeCoord P satMask i = true := by unfold isFreeCoord; rw [ha, hsm]; rfl
              rw [hf]
              have h1 := a_mul_shift_sub_nom P lam i
              have h2 := RatQ.eqv_symm (mul_sub_eqv (P.a i) (dualShiftCoord P lam i) (P.uNom i))
              have h3 := RatQ.eqv_trans (RatQ.eqv_symm (sub_add_cancel_right_eqv
                (RatQ.mul (P.a i) (dualShiftCoord P lam i)) (RatQ.mul (P.a i) (P.uNom i))))
                (RatQ.add_comm_eqv _ _)
              exact RatQ.eqv_trans h3 (add_eqv_congr (RatQ.eqv_refl _) (RatQ.eqv_trans h2 h1))
        have hcancel := divRaw_mul_cancel (RatQ.sub P.b (fixedContrib P satMask)) (freeSlopeSum P satMask) hDF_nz
        exact RatQ.eqv_trans hterm
          (RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) hcancel)
            (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (sub_add_cancel_right_eqv P.b (fixedContrib P satMask))))
      have hphi_eq_b : RatQ.eqv (dualPhi P lam) P.b :=
        RatQ.eqv_trans
          (sumFinRatQ_eqv_congr (fun i => mul_eqv_congr (RatQ.eqv_refl (P.a i)) (RatQ.eqv_symm (hu_eq_dual i))))
          hdot_u
      have hopt_dual := thm1_kkt_global_optimality_and_uniqueness P lam hlam_nn hphi_eq_b
      -- Transfer GlobalOptUniqueSpec from dualVec P lam to redistCandidateU P satMask lam via hu_eq_dual
      have hobj_eq : RatQ.eqv (quadObj P.w P.uNom (redistCandidateU P satMask lam))
                              (quadObj P.w P.uNom (dualVec P lam)) := by
        unfold quadObj
        apply mul_eqv_congr (RatQ.eqv_refl halfQ)
        apply sumFinRatQ_eqv_congr
        intro i
        exact mul_eqv_congr (RatQ.eqv_refl (P.w i))
          (sq_eqv_congr (sub_eqv_congr (hu_eq_dual i) (RatQ.eqv_refl (P.uNom i))))
      have hfeas_cand : FeasibleCbfSpec P.a P.uMin P.uMax P.b (redistCandidateU P satMask lam) := by
        refine ⟨fun i => ?_, RatQ.le_of_eqv (RatQ.eqv_symm hdot_u)⟩
        have hb := hopt_dual.1.1 i
        exact ⟨le_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (hu_eq_dual i)) hb.1,
               le_congr (RatQ.eqv_symm (hu_eq_dual i)) (RatQ.eqv_refl _) hb.2⟩
      -- passesDone + 1 <= n because cbfCountFin (isFreeCoord P satMask) >= 1 (since D_F > 0)
      have hcnt_pos : 1 ≤ cbfCountFin (isFreeCoord P satMask) := by
        cases hcz : cbfCountFin (isFreeCoord P satMask) with
        | zero =>
          have hno := freeCount_zero_means_no_free P satMask hcz
          have hD0 : RatQ.eqv (freeSlopeSum P satMask) RatQ.zero := by
            unfold freeSlopeSum
            refine RatQ.eqv_trans (sumFinRatQ_eqv_congr (fun i => ?_)) sumFinRatQ_zero
            rw [hno i]; exact RatQ.eqv_refl RatQ.zero
          exact False.elim (lt_irrefl RatQ.zero (lt_congr (RatQ.eqv_refl _) hD0 hDF_pos))
        | succ m => exact Nat.succ_le_succ (Nat.zero_le m)
      refine ⟨rfl, ⟨hfeas_cand, fun v hv => ?_⟩, Nat.le_trans (Nat.add_le_add_left hcnt_pos passesDone) hpass_bound⟩
      have hoptv := hopt_dual.2 v hv
      refine ⟨le_congr (RatQ.eqv_symm hobj_eq) (RatQ.eqv_refl _) hoptv.1, ?_⟩
      intro ⟨i0, hne⟩
      have hne' : ¬ RatQ.eqv (v i0) (dualVec P lam i0) :=
        fun heq => hne (RatQ.eqv_trans heq (RatQ.eqv_symm (hu_eq_dual i0)))
      exact lt_congr (RatQ.eqv_symm hobj_eq) (RatQ.eqv_refl _) (hoptv.2 ⟨i0, hne'⟩)
    | true =>
      -- V != empty! Extract witness i0 in V, show remaining free set nonempty, strict drop, strict lam increase!
      have ⟨i0, hV0⟩ := (anyFin_true_iff vMask).mp hany
      let satMask' : Fin n → Bool := fun i => satMask i || vMask i
      have ⟨j0, hF'0⟩ := remaining_free_nonempty_of_b_le_M P satMask hbM hDF_pos i0 hV0
      have hDF'_pos : RatQ.lt RatQ.zero (freeSlopeSum P satMask') :=
        freeSlopeSum_pos_of_free P satMask' j0 hF'0
      have hlam_inc : RatQ.lt lam (redistTrialLam P satMask') :=
        prop2_eq17_strict_lambda_increase P satMask hDF_pos i0 hV0 hDF'_pos
      have hlam'_nn : RatQ.le RatQ.zero (redistTrialLam P satMask') :=
        RatQ.le_trans hlam_nn (le_of_lt hlam_inc)
      -- Count strictly drops!
      have himp : ∀ i : Fin n, isFreeCoord P satMask' i = true → isFreeCoord P satMask i = true := by
        intro i hf'
        unfold isFreeCoord at hf' ⊢
        have ha := CertComb.bool_and_left hf'
        have hns' := CertComb.bool_and_right hf'
        dsimp only [satMask'] at hns'
        cases hsm : satMask i with
        | false => rw [ha]; rfl
        | true => rw [hsm] at hns'; cases hns'
      have hf_i0 : isFreeCoord P satMask i0 = true := CertComb.bool_and_left hV0
      have hf'_i0 : isFreeCoord P satMask' i0 = false := by
        unfold isFreeCoord; dsimp only [satMask']; rw [hV0]
        cases isNonzeroA P i0 <;> cases satMask i0 <;> rfl
      have hdrop : cbfCountFin (isFreeCoord P satMask') < cbfCountFin (isFreeCoord P satMask) :=
        (cbfCountFinAux_strict_drop (isFreeCoord P satMask) (isFreeCoord P satMask') himp n (Nat.le_refl n)).2
          i0.val i0.isLt hf_i0 hf'_i0
      have hle_fuel' : cbfCountFin (isFreeCoord P satMask') ≤ fuel :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hdrop hle_fuel)
      have hpass_bound' : (passesDone + 1) + cbfCountFin (isFreeCoord P satMask') ≤ n := by
        have h1 : (passesDone + 1) + cbfCountFin (isFreeCoord P satMask') =
                  passesDone + (cbfCountFin (isFreeCoord P satMask') + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1 _]
        rw [h1]
        exact Nat.le_trans (Nat.add_le_add_left hdrop passesDone) hpass_bound
      -- Zero-release invariant propagates to satMask' = satMask || vMask!
      have hSatInv' : ∀ i : Fin n, satMask' i = true →
          ¬ RatQ.eqv (P.a i) RatQ.zero ∧ RatQ.le (lamSat P i) (redistTrialLam P satMask') := by
        intro i hs'
        cases CertComb.bool_or_cases hs' with
        | inl hsm =>
          have ⟨hanz, hsat_old⟩ := hSatInv i hsm
          exact ⟨hanz, le_of_lt (RatQ.lt_of_le_of_lt hsat_old hlam_inc)⟩
        | inr hv =>
          have hfi := CertComb.bool_and_left hv
          have hanz := (isNonzeroA_true_iff P i).mp (CertComb.bool_and_left hfi)
          have hpos := (bltRat_true_iff _ _).mp (CertComb.bool_and_right hv)
          have hsat_lt := (prop2_violation_pos_iff_lamSat_lt P lam i hanz).mp hpos
          exact ⟨hanz, le_of_lt (lt_trans hsat_lt hlam_inc)⟩
      exact algo2Loop_sound P hadm hbM fuel satMask' (passesDone + 1)
        hle_fuel' hpass_bound' hDF'_pos hlam'_nn hSatInv'

/-- **Proposition 2 (`arXiv:2611.21075` Section IV-A, complete executable soundness):**
    For any admissible nominal command `u_nom in U`:
    1. `algo2SaturationRedistribution P` decides feasibility iff `b <= M`,
    2. when `b <= M`, returns the unique global minimizer `u*` of (4), and
    3. terminates within at most `n` redistribution passes (`passes <= n`). -/
theorem prop2_algo2_soundness_optimality_and_pass_bound {n : Nat} (P : CbfProblem n)
    (hadm : InBoxSpec P.uMin P.uMax P.uNom) :
    let sol := algo2SaturationRedistribution P
    (sol.feasible = true ↔ RatQ.le P.b (maxAuthority P)) ∧
    (RatQ.le P.b (maxAuthority P) →
      GlobalOptUniqueSpec P.a P.uMin P.uMax P.b (quadObj P.w P.uNom) sol.u) ∧
    sol.passes ≤ n := by
  unfold algo2SaturationRedistribution
  dsimp only
  cases h0 : RatQ.bleRat P.b (dotRatQ P.a P.uNom) with
  | true =>
    have hb0 : RatQ.le P.b (dotRatQ P.a P.uNom) := (bleRat_true_iff _ _).mp h0
    have hbM : RatQ.le P.b (maxAuthority P) := RatQ.le_trans hb0 (prop1_dot_le_M P P.uNom hadm)
    -- u_nom == dualVec P 0 because u_nom in U!
    have hunom_eq_u0 : ∀ i : Fin n, RatQ.eqv (P.uNom i) (dualVec P RatQ.zero i) := fun i =>
      RatQ.eqv_symm (RatQ.eqv_trans (dualCoord_zero_eqv_clip P i) (cbfClip_eqv_self (hadm i).1 (hadm i).2))
    have hphi0_eq : RatQ.eqv (dotRatQ P.a P.uNom) (dualPhi P RatQ.zero) :=
      sumFinRatQ_eqv_congr (fun i => mul_eqv_congr (RatQ.eqv_refl (P.a i)) (hunom_eq_u0 i))
    have hopt0 := thm1_unconstrained_clip_optimal P
      (le_congr (RatQ.eqv_refl P.b) hphi0_eq hb0)
    have hobj_eq : RatQ.eqv (quadObj P.w P.uNom P.uNom) (quadObj P.w P.uNom (dualVec P RatQ.zero)) := by
      unfold quadObj
      apply mul_eqv_congr (RatQ.eqv_refl halfQ)
      apply sumFinRatQ_eqv_congr
      intro i
      exact mul_eqv_congr (RatQ.eqv_refl (P.w i))
        (sq_eqv_congr (sub_eqv_congr (hunom_eq_u0 i) (RatQ.eqv_refl (P.uNom i))))
    refine ⟨⟨fun _ => hbM, fun _ => rfl⟩, fun _ => ⟨⟨hadm, hb0⟩, fun v hv => ?_⟩, Nat.zero_le n⟩
    have hoptv := hopt0.2 v hv
    refine ⟨le_congr (RatQ.eqv_symm hobj_eq) (RatQ.eqv_refl _) hoptv.1, ?_⟩
    intro ⟨i0, hne⟩
    have hne' : ¬ RatQ.eqv (v i0) (dualVec P RatQ.zero i0) :=
      fun heq => hne (RatQ.eqv_trans heq (RatQ.eqv_symm (hunom_eq_u0 i0)))
    exact lt_congr (RatQ.eqv_symm hobj_eq) (RatQ.eqv_refl _) (hoptv.2 ⟨i0, hne'⟩)
  | false =>
    have hnom_lt : RatQ.lt (dotRatQ P.a P.uNom) P.b := (bleRat_false_iff _ _).mp h0
    cases hM : RatQ.bltRat (maxAuthority P) P.b with
    | true =>
      have hM_lt := (bltRat_true_iff _ _).mp hM
      exact ⟨⟨(fun hf => by cases hf), (fun hbM => False.elim (not_le_of_lt hM_lt hbM))⟩,
             fun hbM => False.elim (not_le_of_lt hM_lt hbM), Nat.zero_le n⟩
    | false =>
      have hbM : RatQ.le P.b (maxAuthority P) := (bltRat_false_iff _ _).mp hM
      -- At least one coordinate has a_i != 0 (otherwise dot(a, uNom) == 0 == M, contradicting dot < b <= M)
      have hDF0_pos : RatQ.lt RatQ.zero (freeSlopeSum P (fun _ => false)) := by
        cases hany : anyFin (isFreeCoord P (fun _ => false)) with
        | true =>
          have ⟨i0, hf0⟩ := (anyFin_true_iff _).mp hany
          exact freeSlopeSum_pos_of_free P (fun _ => false) i0 hf0
        | false =>
          have hno := (anyFin_false_iff _).mp hany
          have hall0 : ∀ i : Fin n, RatQ.eqv (P.a i) RatQ.zero := by
            intro i
            have hf := hno i
            unfold isFreeCoord at hf
            have ha : isNonzeroA P i = false := by
              cases hz : isNonzeroA P i with
              | false => rfl
              | true => rw [hz] at hf; cases hf
            exact (isNonzeroA_false_iff P i).mp ha
          have hnom0 : RatQ.eqv (dotRatQ P.a P.uNom) RatQ.zero :=
            RatQ.eqv_trans (sumFinRatQ_eqv_congr (fun i =>
              RatQ.eqv_trans (mul_eqv_congr (hall0 i) (RatQ.eqv_refl _)) (zero_mul_eqv _)))
              sumFinRatQ_zero
          have hM0 := prop1_zero_a_M_eqv_zero P hall0
          have hlt0 := lt_congr hnom0 (RatQ.eqv_refl P.b) hnom_lt
          have hle0 := le_congr (RatQ.eqv_refl P.b) hM0 hbM
          exact False.elim (not_le_of_lt hlt0 hle0)
      -- fixedContrib (fun _ => false) == dotRatQ P.a P.uNom
      have hFC0 : RatQ.eqv (fixedContrib P (fun _ => false)) (dotRatQ P.a P.uNom) := by
        unfold fixedContrib dotRatQ
        apply sumFinRatQ_eqv_congr
        intro i
        cases ha : isNonzeroA P i with
        | true => exact RatQ.eqv_refl _
        | false =>
          have haz := (isNonzeroA_false_iff P i).mp ha
          exact RatQ.eqv_symm (RatQ.eqv_trans (mul_eqv_congr haz (RatQ.eqv_refl _)) (zero_mul_eqv _))
      have hlam0_nn : RatQ.le RatQ.zero (redistTrialLam P (fun _ => false)) := by
        unfold redistTrialLam
        have hnum_pos : RatQ.lt RatQ.zero (RatQ.sub P.b (fixedContrib P (fun _ => false))) :=
          (sub_pos_iff P.b (fixedContrib P (fun _ => false))).mpr
            (lt_congr (RatQ.eqv_symm hFC0) (RatQ.eqv_refl P.b) hnom_lt)
        exact le_of_lt (divRaw_pos_of_pos_pos hnum_pos hDF0_pos)
      have hcnt_le : cbfCountFin (isFreeCoord P (fun _ => false)) ≤ n :=
        cbfCountFinAux_le _ n (Nat.le_refl n)
      have hloop := algo2Loop_sound P hadm hbM n (fun _ => false) 0
        hcnt_le (by rw [Nat.zero_add]; exact hcnt_le) hDF0_pos hlam0_nn
        (fun _ h => by cases h)
      exact ⟨⟨fun _ => hbM, fun _ => hloop.1⟩, fun _ => hloop.2.1, hloop.2.2⟩

/-- **Tier-1 `MonotoneRedistributionSpec` Certificate:** Packages Eq. (17) strict multiplier
    increase together with the Algorithm 2 `<= n` pass cap. -/
theorem prop2_monotone_redistribution_spec {n : Nat} (P : CbfProblem n)
    (hadm : InBoxSpec P.uMin P.uMax P.uNom)
    (satMask : Fin n → Bool)
    (hDF_pos : RatQ.lt RatQ.zero (freeSlopeSum P satMask))
    (i0 : Fin n) (hV0 : isViolatingCoord P satMask (redistTrialLam P satMask) i0 = true)
    (hDF'_pos : RatQ.lt RatQ.zero
      (freeSlopeSum P (fun i => satMask i || isViolatingCoord P satMask (redistTrialLam P satMask) i))) :
    let lamOld := redistTrialLam P satMask
    let satMask' : Fin n → Bool := fun i => satMask i || isViolatingCoord P satMask lamOld i
    MonotoneRedistributionSpec lamOld (redistTrialLam P satMask')
      (algo2SaturationRedistribution P).passes n :=
  ⟨prop2_eq17_strict_lambda_increase P satMask hDF_pos i0 hV0 hDF'_pos,
   (prop2_algo2_soundness_optimality_and_pass_bound P hadm).2.2⟩

end CbfFilterCert.Proofs
