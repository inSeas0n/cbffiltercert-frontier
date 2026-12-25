/-
  CbfFilterCert.Proofs.ScalarDualPath — Pillar 2 Proofs:
  - Eq. (12) & Lemma 2: `lamRel < lamSat` for `a_i != 0`; `lamRel <= 0 <= lamSat` for `u_nom in U`;
    executable event count `<= 2n` (`<= n`, all saturation, when `u_nom in U`).
  - Eq. (11) & Eq. (13): 3-region characterization of `u_i(lambda)` and exact piecewise-affine
    identity `phi(mu) = phi(l1) + phi'_+(l1) * (mu - l1)` on any breakpoint-free interval `[l1, l2]`.
  - Lemma 1: Exact strong-convexity Lagrangian optimality excess `L(v, lam) >= L(u(lam), lam) + quadGap(v, u(lam))`
    and nondecreasing monotonicity `MonotoneDualPathSpec (dualPhi P)`.
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import CbfFilterCert.Spec.ScalarDualPath

namespace CbfFilterCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open CbfFilterCert.Spec
open CbfFilterCert.Core

/-! ### 1. Exact Breakpoint Ordering & Sign Characterization (Eq. 12) -/

private theorem ratQ_half_two_eqv : RatQ.eqv (RatQ.mul halfQ twoQ) RatQ.one := by
  decide

private theorem add_sub_cancel_eqv (x y : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.sub x y) y) x := by
  unfold RatQ.sub
  have s1 := add_assoc_eqv x (RatQ.neg y) y
  have s2 := add_eqv_congr (RatQ.eqv_refl x)
    (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg y) y) (add_neg_self_eqv y))
  exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (add_zero_eqv x))

private theorem divRaw_neg_num_div_neg {num den : RatQ}
    (hnum : RatQ.lt num RatQ.zero) (hden : RatQ.lt den RatQ.zero) :
    RatQ.lt RatQ.zero (divRaw num den) := by
  have hnn : num.num < (0 : Int) := (lt_zero_iff num).mp hnum
  have hdn : den.num < (0 : Int) := (lt_zero_iff den).mp hden
  rw [zero_lt_iff]
  unfold divRaw
  cases h : den.num with
  | ofNat n =>
    rw [h] at hdn
    exact False.elim (Int.not_lt.mpr (Int.natCast_nonneg n) hdn)
  | negSucc k =>
    show (0 : Int) < -(num.num * (den.den : Int))
    have hprod_neg : num.num * (den.den : Int) < 0 := by
      have hnpos : (0 : Int) < -num.num := Int.neg_pos_of_neg hnn
      have hp := RatQ.int_mul_pos hnpos (RatQ.den_int_pos den)
      rw [Int.neg_mul] at hp
      exact Int.neg_pos.mp hp
    exact Int.neg_pos_of_neg hprod_neg

private theorem divRaw_le_zero_of_nonpos_pos {num den : RatQ}
    (hnum : RatQ.le num RatQ.zero) (hden : RatQ.lt RatQ.zero den) :
    RatQ.le (divRaw num den) RatQ.zero := by
  have hnn : num.num ≤ (0 : Int) := (le_zero_iff num).mp hnum
  have hdn : (0 : Int) < den.num := (zero_lt_iff den).mp hden
  rw [le_zero_iff]
  unfold divRaw
  cases h : den.num with
  | ofNat n =>
    cases n with
    | zero => rw [h] at hdn; exact False.elim (Int.lt_irrefl 0 hdn)
    | succ k =>
      show num.num * (den.den : Int) ≤ (0 : Int)
      have hnp : (0 : Int) ≤ -num.num := Int.neg_nonneg_of_nonpos hnn
      have hp := RatQ.int_mul_nonneg hnp (RatQ.den_int_nonneg den)
      rw [Int.neg_mul] at hp
      exact Int.neg_nonneg.mp hp
  | negSucc k =>
    rw [h] at hdn
    exact False.elim (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero k)) hdn)

private theorem divRaw_le_zero_of_nonneg_neg {num den : RatQ}
    (hnum : RatQ.le RatQ.zero num) (hden : RatQ.lt den RatQ.zero) :
    RatQ.le (divRaw num den) RatQ.zero := by
  have hnn : (0 : Int) ≤ num.num := (RatQ.zero_le_iff num).mp hnum
  have hdn : den.num < (0 : Int) := (lt_zero_iff den).mp hden
  rw [le_zero_iff]
  unfold divRaw
  cases h : den.num with
  | ofNat n =>
    rw [h] at hdn
    exact False.elim (Int.not_lt.mpr (Int.natCast_nonneg n) hdn)
  | negSucc k =>
    show -(num.num * (den.den : Int)) ≤ (0 : Int)
    have hp := RatQ.int_mul_nonneg hnn (RatQ.den_int_nonneg den)
    exact Int.neg_nonpos_of_nonneg hp

private theorem divRaw_nonneg_of_nonpos_neg {num den : RatQ}
    (hnum : RatQ.le num RatQ.zero) (hden : RatQ.lt den RatQ.zero) :
    RatQ.le RatQ.zero (divRaw num den) := by
  have hnn : num.num ≤ (0 : Int) := (le_zero_iff num).mp hnum
  have hdn : den.num < (0 : Int) := (lt_zero_iff den).mp hden
  rw [RatQ.zero_le_iff]
  unfold divRaw
  cases h : den.num with
  | ofNat n =>
    rw [h] at hdn
    exact False.elim (Int.not_lt.mpr (Int.natCast_nonneg n) hdn)
  | negSucc k =>
    show (0 : Int) ≤ -(num.num * (den.den : Int))
    have hnp : (0 : Int) ≤ -num.num := Int.neg_nonneg_of_nonpos hnn
    have hp := RatQ.int_mul_nonneg hnp (RatQ.den_int_nonneg den)
    rw [Int.neg_mul] at hp
    exact hp

/-- **Eq. (12) strict breakpoint ordering:** For every coordinate with `a_i != 0`,
    `lambda_i^rel < lambda_i^sat`. -/
theorem eq12_lamRel_lt_lamSat {n : Nat} (P : CbfProblem n) (i : Fin n)
    (ha : ¬ RatQ.eqv (P.a i) RatQ.zero) :
    RatQ.lt (lamRel P i) (lamSat P i) := by
  have hdiff : RatQ.eqv (RatQ.sub (lamSat P i) (lamRel P i))
                        (divRaw (RatQ.mul (P.w i) (RatQ.sub (alignedVec P i) (opposedVec P i)))
                                (P.a i)) := by
    unfold lamSat lamRel
    have h1 := divRaw_sub_eqv (a := RatQ.mul (P.w i) (RatQ.sub (alignedVec P i) (P.uNom i)))
                              (b := RatQ.mul (P.w i) (RatQ.sub (opposedVec P i) (P.uNom i))) ha
    -- Simplify numerator: w*(ubar - unom) - w*(ucheck - unom) == w*(ubar - ucheck)
    have hnum : RatQ.eqv
        (RatQ.sub (RatQ.mul (P.w i) (RatQ.sub (alignedVec P i) (P.uNom i)))
                  (RatQ.mul (P.w i) (RatQ.sub (opposedVec P i) (P.uNom i))))
        (RatQ.mul (P.w i) (RatQ.sub (alignedVec P i) (opposedVec P i))) := by
      have hf := RatQ.eqv_symm (mul_sub_eqv (P.w i)
        (RatQ.sub (alignedVec P i) (P.uNom i))
        (RatQ.sub (opposedVec P i) (P.uNom i)))
      have hsub : RatQ.eqv
          (RatQ.sub (RatQ.sub (alignedVec P i) (P.uNom i))
                    (RatQ.sub (opposedVec P i) (P.uNom i)))
          (RatQ.sub (alignedVec P i) (opposedVec P i)) := by
        unfold RatQ.sub
        have hneg : RatQ.eqv (RatQ.neg (RatQ.add (opposedVec P i) (RatQ.neg (P.uNom i))))
                             (RatQ.add (RatQ.neg (opposedVec P i)) (P.uNom i)) :=
          RatQ.eqv_trans (neg_add_eqv _ _)
            (add_eqv_congr (RatQ.eqv_refl _) (neg_neg_eqv (P.uNom i)))
        have g1 := add_eqv_congr (RatQ.eqv_refl (RatQ.add (alignedVec P i) (RatQ.neg (P.uNom i)))) hneg
        have g2 := add_assoc_eqv (alignedVec P i) (RatQ.neg (P.uNom i))
          (RatQ.add (RatQ.neg (opposedVec P i)) (P.uNom i))
        have g3 := add_eqv_congr (RatQ.eqv_refl (alignedVec P i))
          (RatQ.eqv_symm (add_assoc_eqv (RatQ.neg (P.uNom i)) (RatQ.neg (opposedVec P i)) (P.uNom i)))
        have g4 := add_eqv_congr (RatQ.eqv_refl (alignedVec P i))
          (add_eqv_congr (RatQ.add_comm_eqv (RatQ.neg (P.uNom i)) (RatQ.neg (opposedVec P i)))
            (RatQ.eqv_refl (P.uNom i)))
        have g5 := add_eqv_congr (RatQ.eqv_refl (alignedVec P i))
          (add_assoc_eqv (RatQ.neg (opposedVec P i)) (RatQ.neg (P.uNom i)) (P.uNom i))
        have g6 := add_eqv_congr (RatQ.eqv_refl (alignedVec P i))
          (add_eqv_congr (RatQ.eqv_refl (RatQ.neg (opposedVec P i)))
            (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg (P.uNom i)) (P.uNom i))
              (add_neg_self_eqv (P.uNom i))))
        have g7 := add_eqv_congr (RatQ.eqv_refl (alignedVec P i))
          (add_zero_eqv (RatQ.neg (opposedVec P i)))
        exact RatQ.eqv_trans g1 (RatQ.eqv_trans g2 (RatQ.eqv_trans g3
          (RatQ.eqv_trans g4 (RatQ.eqv_trans g5 (RatQ.eqv_trans g6 g7)))))
      exact RatQ.eqv_trans hf (mul_eqv_congr (RatQ.eqv_refl (P.w i)) hsub)
    -- Transfer eqv through divRaw
    exact RatQ.eqv_trans h1 (divRaw_eqv_congr hnum (RatQ.eqv_refl (P.a i)) ha)
  -- Now show the quotient is strictly positive by sign of P.a i
  have hpos_diff : RatQ.lt RatQ.zero
      (divRaw (RatQ.mul (P.w i) (RatQ.sub (alignedVec P i) (opposedVec P i))) (P.a i)) := by
    unfold alignedVec opposedVec alignedBoundCoord opposedBoundCoord
    cases hs : ratSign (P.a i) with
    | zero => exact False.elim (ha ((ratSign_zero_iff (P.a i)).mp hs))
    | pos =>
      have hapos : RatQ.lt RatQ.zero (P.a i) := (ratSign_pos_iff (P.a i)).mp hs
      have hgap : RatQ.lt RatQ.zero (RatQ.sub (P.uMax i) (P.uMin i)) :=
        (sub_pos_iff (P.uMax i) (P.uMin i)).mpr (P.box_valid i)
      exact divRaw_pos_of_pos_pos (mul_pos (P.w_pos i) hgap) hapos
    | neg =>
      have haneg : RatQ.lt (P.a i) RatQ.zero := (ratSign_neg_iff (P.a i)).mp hs
      have hgap_pos : RatQ.lt RatQ.zero (RatQ.sub (P.uMax i) (P.uMin i)) :=
        (sub_pos_iff (P.uMax i) (P.uMin i)).mpr (P.box_valid i)
      have hgap_neg : RatQ.lt (RatQ.sub (P.uMin i) (P.uMax i)) RatQ.zero := by
        have hfl : RatQ.eqv (RatQ.neg (RatQ.sub (P.uMax i) (P.uMin i)))
                            (RatQ.sub (P.uMin i) (P.uMax i)) := by
          unfold RatQ.sub
          exact RatQ.eqv_trans (neg_add_eqv _ _)
            (RatQ.eqv_trans (RatQ.add_comm_eqv _ _)
              (add_eqv_congr (neg_neg_eqv _) (RatQ.eqv_refl _)))
        have h0 := neg_lt_neg hgap_pos
        exact lt_congr hfl (by show (-0 : Int) * 1 = 0 * 1; rfl) h0
      have hnum_neg : RatQ.lt (RatQ.mul (P.w i) (RatQ.sub (P.uMin i) (P.uMax i))) RatQ.zero :=
        lt_congr (RatQ.eqv_refl _) (mul_zero_eqv (P.w i))
          (mul_lt_mul_of_pos_left hgap_neg (P.w_pos i))
      exact divRaw_neg_num_div_neg hnum_neg haneg
  exact (sub_pos_iff (lamSat P i) (lamRel P i)).mp
    (lt_congr (RatQ.eqv_refl RatQ.zero) (RatQ.eqv_symm hdiff) hpos_diff)

/-- **Lemma 2 sign property:** If `u_nom_i in [u_min_i, u_max_i]` and `a_i != 0`, then
    `lambda_i^rel <= 0 <= lambda_i^sat`. -/
theorem eq12_admissible_breakpoint_signs {n : Nat} (P : CbfProblem n) (i : Fin n)
    (hlo : RatQ.le (P.uMin i) (P.uNom i)) (hhi : RatQ.le (P.uNom i) (P.uMax i))
    (ha : ¬ RatQ.eqv (P.a i) RatQ.zero) :
    RatQ.le (lamRel P i) RatQ.zero ∧ RatQ.le RatQ.zero (lamSat P i) := by
  unfold lamRel lamSat alignedVec opposedVec alignedBoundCoord opposedBoundCoord
  cases hs : ratSign (P.a i) with
  | zero => exact False.elim (ha ((ratSign_zero_iff (P.a i)).mp hs))
  | pos =>
    have hapos : RatQ.lt RatQ.zero (P.a i) := (ratSign_pos_iff (P.a i)).mp hs
    have hrel_num : RatQ.le (RatQ.mul (P.w i) (RatQ.sub (P.uMin i) (P.uNom i))) RatQ.zero := by
      have hsub : RatQ.le (RatQ.sub (P.uMin i) (P.uNom i)) RatQ.zero := by
        have h0 := neg_le_neg ((sub_nonneg_iff (P.uNom i) (P.uMin i)).mpr hlo)
        have hfl : RatQ.eqv (RatQ.neg (RatQ.sub (P.uNom i) (P.uMin i)))
                            (RatQ.sub (P.uMin i) (P.uNom i)) := by
          unfold RatQ.sub
          exact RatQ.eqv_trans (neg_add_eqv _ _)
            (RatQ.eqv_trans (RatQ.add_comm_eqv _ _)
              (add_eqv_congr (neg_neg_eqv _) (RatQ.eqv_refl _)))
        exact le_congr hfl (by show (-0 : Int) * 1 = 0 * 1; rfl) h0
      exact le_congr (RatQ.eqv_refl _) (mul_zero_eqv (P.w i))
        (RatQ.mul_le_mul_of_nonneg_left hsub (le_of_lt (P.w_pos i)))
    have hsat_num : RatQ.le RatQ.zero (RatQ.mul (P.w i) (RatQ.sub (P.uMax i) (P.uNom i))) :=
      RatQ.mul_nonneg (le_of_lt (P.w_pos i)) ((sub_nonneg_iff (P.uMax i) (P.uNom i)).mpr hhi)
    exact ⟨divRaw_le_zero_of_nonpos_pos hrel_num hapos,
           divRaw_nonneg_of_nonneg_pos hsat_num hapos⟩
  | neg =>
    have haneg : RatQ.lt (P.a i) RatQ.zero := (ratSign_neg_iff (P.a i)).mp hs
    have hrel_num : RatQ.le RatQ.zero (RatQ.mul (P.w i) (RatQ.sub (P.uMax i) (P.uNom i))) :=
      RatQ.mul_nonneg (le_of_lt (P.w_pos i)) ((sub_nonneg_iff (P.uMax i) (P.uNom i)).mpr hhi)
    have hsat_num : RatQ.le (RatQ.mul (P.w i) (RatQ.sub (P.uMin i) (P.uNom i))) RatQ.zero := by
      have hsub : RatQ.le (RatQ.sub (P.uMin i) (P.uNom i)) RatQ.zero := by
        have h0 := neg_le_neg ((sub_nonneg_iff (P.uNom i) (P.uMin i)).mpr hlo)
        have hfl : RatQ.eqv (RatQ.neg (RatQ.sub (P.uNom i) (P.uMin i)))
                            (RatQ.sub (P.uMin i) (P.uNom i)) := by
          unfold RatQ.sub
          exact RatQ.eqv_trans (neg_add_eqv _ _)
            (RatQ.eqv_trans (RatQ.add_comm_eqv _ _)
              (add_eqv_congr (neg_neg_eqv _) (RatQ.eqv_refl _)))
        exact le_congr hfl (by show (-0 : Int) * 1 = 0 * 1; rfl) h0
      exact le_congr (RatQ.eqv_refl _) (mul_zero_eqv (P.w i))
        (RatQ.mul_le_mul_of_nonneg_left hsub (le_of_lt (P.w_pos i)))
    exact ⟨divRaw_le_zero_of_nonneg_neg hrel_num haneg,
           divRaw_nonneg_of_nonpos_neg hsat_num haneg⟩

/-! ### 2. Three-Region Characterization of `u_i(lambda)` & Piecewise-Affine `phi` (Eqs. 11 & 13) -/

/-- Exact relation between `lam * a_i / w_i` and `b_val - u_nom_i` via breakpoint `w_i (b_val - u_nom_i) / a_i`. -/
private theorem shift_le_bound_iff_pos {w a lam nom bnd : RatQ}
    (hw : RatQ.lt RatQ.zero w) (ha : RatQ.lt RatQ.zero a) :
    RatQ.le (RatQ.add nom (RatQ.divPos (RatQ.mul lam a) w hw)) bnd ↔
    RatQ.le lam (divRaw (RatQ.mul w (RatQ.sub bnd nom)) a) := by
  have h1 : RatQ.le (RatQ.add nom (RatQ.divPos (RatQ.mul lam a) w hw)) bnd ↔
            RatQ.le (RatQ.divPos (RatQ.mul lam a) w hw) (RatQ.sub bnd nom) := by
    have heq : RatQ.eqv (RatQ.add nom (RatQ.sub bnd nom)) bnd :=
      RatQ.eqv_trans (RatQ.add_comm_eqv nom _) (add_sub_cancel_eqv bnd nom)
    exact Iff.trans (le_congr_iff (RatQ.eqv_refl _) (RatQ.eqv_symm heq)) add_le_add_left_iff
  have h2 : RatQ.le (RatQ.divPos (RatQ.mul lam a) w hw) (RatQ.sub bnd nom) ↔
            RatQ.le (RatQ.mul lam a) (RatQ.mul w (RatQ.sub bnd nom)) := by
    have hdiv := RatQ.eqv_symm (divRaw_eqv_divPos (RatQ.mul lam a) w hw)
    rw [le_congr_iff hdiv (RatQ.eqv_refl _)]
    rw [divRaw_le_iff_of_pos hw]
    exact le_congr_iff (RatQ.eqv_refl _) (RatQ.mul_comm_eqv _ _)
  exact Iff.trans h1 (Iff.trans h2 (Iff.symm (le_divRaw_iff_of_pos ha)))

private theorem bound_le_shift_iff_pos {w a lam nom bnd : RatQ}
    (hw : RatQ.lt RatQ.zero w) (ha : RatQ.lt RatQ.zero a) :
    RatQ.le bnd (RatQ.add nom (RatQ.divPos (RatQ.mul lam a) w hw)) ↔
    RatQ.le (divRaw (RatQ.mul w (RatQ.sub bnd nom)) a) lam := by
  have h1 : RatQ.le bnd (RatQ.add nom (RatQ.divPos (RatQ.mul lam a) w hw)) ↔
            RatQ.le (RatQ.sub bnd nom) (RatQ.divPos (RatQ.mul lam a) w hw) := by
    have heq : RatQ.eqv (RatQ.add nom (RatQ.sub bnd nom)) bnd :=
      RatQ.eqv_trans (RatQ.add_comm_eqv nom _) (add_sub_cancel_eqv bnd nom)
    exact Iff.trans (le_congr_iff (RatQ.eqv_symm heq) (RatQ.eqv_refl _)) add_le_add_left_iff
  have h2 : RatQ.le (RatQ.sub bnd nom) (RatQ.divPos (RatQ.mul lam a) w hw) ↔
            RatQ.le (RatQ.mul w (RatQ.sub bnd nom)) (RatQ.mul lam a) := by
    have hdiv := RatQ.eqv_symm (divRaw_eqv_divPos (RatQ.mul lam a) w hw)
    rw [le_congr_iff (RatQ.eqv_refl _) hdiv]
    rw [le_divRaw_iff_of_pos hw]
    exact le_congr_iff (RatQ.mul_comm_eqv _ _) (RatQ.eqv_refl _)
  exact Iff.trans h1 (Iff.trans h2 (Iff.symm (divRaw_le_iff_of_pos ha)))

private theorem divRaw_neg_den_eqv (num den : RatQ) (hden : RatQ.lt den RatQ.zero) :
    RatQ.eqv (divRaw num den) (divRaw (RatQ.neg num) (RatQ.neg den)) := by
  have hdn : den.num < (0 : Int) := (lt_zero_iff den).mp hden
  have hpos : RatQ.lt RatQ.zero (RatQ.neg den) :=
    lt_congr (by show (-0 : Int) * 1 = 0 * 1; rfl) (RatQ.eqv_refl _) (neg_lt_neg hden)
  have hnz : ¬ RatQ.eqv den RatQ.zero := fun hz =>
    lt_irrefl RatQ.zero (lt_congr hz (RatQ.eqv_refl _) hden)
  have hnnz : ¬ RatQ.eqv (RatQ.neg den) RatQ.zero := fun hz =>
    lt_irrefl RatQ.zero (lt_congr (RatQ.eqv_refl _) hz hpos)
  have hm1 := divRaw_mul_cancel num den hnz
  have hm2 := divRaw_mul_cancel (RatQ.neg num) (RatQ.neg den) hnnz
  have hm2' : RatQ.eqv (RatQ.mul (divRaw (RatQ.neg num) (RatQ.neg den)) den) num := by
    have hneg := neg_eqv_congr hm2
    have hl : RatQ.eqv (RatQ.neg (RatQ.mul (divRaw (RatQ.neg num) (RatQ.neg den)) (RatQ.neg den)))
                       (RatQ.mul (divRaw (RatQ.neg num) (RatQ.neg den)) den) :=
      RatQ.eqv_trans (neg_eqv_congr (mul_neg_eqv _ _)) (neg_neg_eqv _)
    exact RatQ.eqv_trans (RatQ.eqv_symm hl) (RatQ.eqv_trans hneg (neg_neg_eqv num))
  have hmul := RatQ.eqv_trans hm1 (RatQ.eqv_symm hm2')
  have hprod_nz : den.num * (den.den : Int) ≠ 0 := fun hz =>
    match Int.mul_eq_zero.mp hz with
    | Or.inl h => Int.ne_of_lt hdn h
    | Or.inr h => Int.ne_of_gt (RatQ.den_int_pos den) h
  have hraw :
      ((divRaw num den).num * ((divRaw (RatQ.neg num) (RatQ.neg den)).den : Int)) *
        (den.num * (den.den : Int)) =
      ((divRaw (RatQ.neg num) (RatQ.neg den)).num * ((divRaw num den).den : Int)) *
        (den.num * (den.den : Int)) := by
    have hm' :
        ((divRaw num den).num * den.num) *
          (((divRaw (RatQ.neg num) (RatQ.neg den)).den * den.den : Nat) : Int) =
        ((divRaw (RatQ.neg num) (RatQ.neg den)).num * den.num) *
          (((divRaw num den).den * den.den : Nat) : Int) := hmul
    rw [Int.natCast_mul, Int.natCast_mul] at hm'
    rw [RatQ.int_mul4 _ den.num _ (den.den : Int)] at hm'
    rw [RatQ.int_mul4 _ den.num _ (den.den : Int)] at hm'
    exact hm'
  exact Int.eq_of_mul_eq_mul_right hprod_nz hraw

private theorem shift_le_bound_iff_neg {w a lam nom bnd : RatQ}
    (hw : RatQ.lt RatQ.zero w) (ha : RatQ.lt a RatQ.zero) :
    RatQ.le (RatQ.add nom (RatQ.divPos (RatQ.mul lam a) w hw)) bnd ↔
    RatQ.le (divRaw (RatQ.mul w (RatQ.sub bnd nom)) a) lam := by
  have hna : RatQ.lt RatQ.zero (RatQ.neg a) :=
    lt_congr (by show (-0 : Int) * 1 = 0 * 1; rfl) (RatQ.eqv_refl _) (neg_lt_neg ha)
  have h1 : RatQ.le (RatQ.add nom (RatQ.divPos (RatQ.mul lam a) w hw)) bnd ↔
            RatQ.le (RatQ.divPos (RatQ.mul lam a) w hw) (RatQ.sub bnd nom) := by
    have heq : RatQ.eqv (RatQ.add nom (RatQ.sub bnd nom)) bnd :=
      RatQ.eqv_trans (RatQ.add_comm_eqv nom _) (add_sub_cancel_eqv bnd nom)
    exact Iff.trans (le_congr_iff (RatQ.eqv_refl _) (RatQ.eqv_symm heq)) add_le_add_left_iff
  have h2 : RatQ.le (RatQ.divPos (RatQ.mul lam a) w hw) (RatQ.sub bnd nom) ↔
            RatQ.le (RatQ.mul lam a) (RatQ.mul w (RatQ.sub bnd nom)) := by
    have hdiv := RatQ.eqv_symm (divRaw_eqv_divPos (RatQ.mul lam a) w hw)
    rw [le_congr_iff hdiv (RatQ.eqv_refl _)]
    rw [divRaw_le_iff_of_pos hw]
    exact le_congr_iff (RatQ.eqv_refl _) (RatQ.mul_comm_eqv _ _)
  have h3 : RatQ.le (RatQ.mul lam a) (RatQ.mul w (RatQ.sub bnd nom)) ↔
            RatQ.le (RatQ.neg (RatQ.mul w (RatQ.sub bnd nom))) (RatQ.mul lam (RatQ.neg a)) := by
    constructor
    · intro h
      exact le_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (mul_neg_eqv lam a)) (neg_le_neg h)
    · intro h
      have h' := neg_le_neg (le_congr (RatQ.eqv_refl _) (mul_neg_eqv lam a) h)
      exact le_congr (neg_neg_eqv _) (neg_neg_eqv _) h'
  have h4 := Iff.symm (divRaw_le_iff_of_pos (a := RatQ.neg (RatQ.mul w (RatQ.sub bnd nom)))
    (b := RatQ.neg a) (c := lam) hna)
  have h5 := le_congr_iff (RatQ.eqv_symm (divRaw_neg_den_eqv (RatQ.mul w (RatQ.sub bnd nom)) a ha))
    (RatQ.eqv_refl lam)
  exact Iff.trans h1 (Iff.trans h2 (Iff.trans h3 (Iff.trans h4 h5)))

private theorem bound_le_shift_iff_neg {w a lam nom bnd : RatQ}
    (hw : RatQ.lt RatQ.zero w) (ha : RatQ.lt a RatQ.zero) :
    RatQ.le bnd (RatQ.add nom (RatQ.divPos (RatQ.mul lam a) w hw)) ↔
    RatQ.le lam (divRaw (RatQ.mul w (RatQ.sub bnd nom)) a) := by
  have hna : RatQ.lt RatQ.zero (RatQ.neg a) :=
    lt_congr (by show (-0 : Int) * 1 = 0 * 1; rfl) (RatQ.eqv_refl _) (neg_lt_neg ha)
  have h1 : RatQ.le bnd (RatQ.add nom (RatQ.divPos (RatQ.mul lam a) w hw)) ↔
            RatQ.le (RatQ.sub bnd nom) (RatQ.divPos (RatQ.mul lam a) w hw) := by
    have heq : RatQ.eqv (RatQ.add nom (RatQ.sub bnd nom)) bnd :=
      RatQ.eqv_trans (RatQ.add_comm_eqv nom _) (add_sub_cancel_eqv bnd nom)
    exact Iff.trans (le_congr_iff (RatQ.eqv_symm heq) (RatQ.eqv_refl _)) add_le_add_left_iff
  have h2 : RatQ.le (RatQ.sub bnd nom) (RatQ.divPos (RatQ.mul lam a) w hw) ↔
            RatQ.le (RatQ.mul w (RatQ.sub bnd nom)) (RatQ.mul lam a) := by
    have hdiv := RatQ.eqv_symm (divRaw_eqv_divPos (RatQ.mul lam a) w hw)
    rw [le_congr_iff (RatQ.eqv_refl _) hdiv]
    rw [le_divRaw_iff_of_pos hw]
    exact le_congr_iff (RatQ.mul_comm_eqv _ _) (RatQ.eqv_refl _)
  have h3 : RatQ.le (RatQ.mul w (RatQ.sub bnd nom)) (RatQ.mul lam a) ↔
            RatQ.le (RatQ.mul lam (RatQ.neg a)) (RatQ.neg (RatQ.mul w (RatQ.sub bnd nom))) := by
    constructor
    · intro h
      exact le_congr (RatQ.eqv_symm (mul_neg_eqv lam a)) (RatQ.eqv_refl _) (neg_le_neg h)
    · intro h
      have h' := neg_le_neg (le_congr (mul_neg_eqv lam a) (RatQ.eqv_refl _) h)
      exact le_congr (neg_neg_eqv _) (neg_neg_eqv _) h'
  have h4 := Iff.symm (le_divRaw_iff_of_pos (a := RatQ.neg (RatQ.mul w (RatQ.sub bnd nom)))
    (b := RatQ.neg a) (c := lam) hna)
  have h5 := le_congr_iff (RatQ.eqv_refl lam)
    (RatQ.eqv_symm (divRaw_neg_den_eqv (RatQ.mul w (RatQ.sub bnd nom)) a ha))
  exact Iff.trans h1 (Iff.trans h2 (Iff.trans h3 (Iff.trans h4 h5)))

/-- Region 1 (`lambda <= lamRel_i`): coordinate `i` sits at its opposed bound `u_check_i`. -/
theorem eq11_dualCoord_below_rel {n : Nat} (P : CbfProblem n) (lam : RatQ) (i : Fin n)
    (ha : ¬ RatQ.eqv (P.a i) RatQ.zero) (hlam : RatQ.le lam (lamRel P i)) :
    RatQ.eqv (dualCoord P lam i) (opposedVec P i) := by
  have hlr := le_of_lt (P.box_valid i)
  unfold dualCoord dualShiftCoord opposedVec opposedBoundCoord
  unfold lamRel opposedVec opposedBoundCoord at hlam
  cases hs : ratSign (P.a i) with
  | zero => exact False.elim (ha ((ratSign_zero_iff (P.a i)).mp hs))
  | pos =>
    rw [hs] at hlam
    have hapos := (ratSign_pos_iff (P.a i)).mp hs
    have hshift : RatQ.le (RatQ.add (P.uNom i) (RatQ.divPos (RatQ.mul lam (P.a i)) (P.w i) (P.w_pos i)))
                          (P.uMin i) :=
      (shift_le_bound_iff_pos (P.w_pos i) hapos).mpr hlam
    exact cbfClip_eqv_left hlr hshift
  | neg =>
    rw [hs] at hlam
    have haneg := (ratSign_neg_iff (P.a i)).mp hs
    have hshift : RatQ.le (P.uMax i)
                          (RatQ.add (P.uNom i) (RatQ.divPos (RatQ.mul lam (P.a i)) (P.w i) (P.w_pos i))) :=
      (bound_le_shift_iff_neg (P.w_pos i) haneg).mpr hlam
    exact cbfClip_eqv_right hlr hshift

/-- Region 2 (`lamRel_i <= lambda <= lamSat_i`): coordinate `i` is free (`u_nom_i + lambda a_i / w_i`). -/
theorem eq11_dualCoord_free {n : Nat} (P : CbfProblem n) (lam : RatQ) (i : Fin n)
    (ha : ¬ RatQ.eqv (P.a i) RatQ.zero)
    (hrel : RatQ.le (lamRel P i) lam) (hsat : RatQ.le lam (lamSat P i)) :
    RatQ.eqv (dualCoord P lam i) (dualShiftCoord P lam i) := by
  unfold dualCoord dualShiftCoord
  unfold lamRel opposedVec opposedBoundCoord at hrel
  unfold lamSat alignedVec alignedBoundCoord at hsat
  cases hs : ratSign (P.a i) with
  | zero => exact False.elim (ha ((ratSign_zero_iff (P.a i)).mp hs))
  | pos =>
    rw [hs] at hrel hsat
    have hapos := (ratSign_pos_iff (P.a i)).mp hs
    have hlo := (bound_le_shift_iff_pos (P.w_pos i) hapos).mpr hrel
    have hhi := (shift_le_bound_iff_pos (P.w_pos i) hapos).mpr hsat
    exact cbfClip_eqv_self hlo hhi
  | neg =>
    rw [hs] at hrel hsat
    have haneg := (ratSign_neg_iff (P.a i)).mp hs
    have hhi := (shift_le_bound_iff_neg (P.w_pos i) haneg).mpr hrel
    have hlo := (bound_le_shift_iff_neg (P.w_pos i) haneg).mpr hsat
    exact cbfClip_eqv_self hlo hhi

/-- Region 3 (`lamSat_i <= lambda`): coordinate `i` sits at its aligned bound `u_bar_i`. -/
theorem eq11_dualCoord_above_sat {n : Nat} (P : CbfProblem n) (lam : RatQ) (i : Fin n)
    (ha : ¬ RatQ.eqv (P.a i) RatQ.zero) (hlam : RatQ.le (lamSat P i) lam) :
    RatQ.eqv (dualCoord P lam i) (alignedVec P i) := by
  have hlr := le_of_lt (P.box_valid i)
  unfold dualCoord dualShiftCoord alignedVec alignedBoundCoord
  unfold lamSat alignedVec alignedBoundCoord at hlam
  cases hs : ratSign (P.a i) with
  | zero => exact False.elim (ha ((ratSign_zero_iff (P.a i)).mp hs))
  | pos =>
    rw [hs] at hlam
    have hapos := (ratSign_pos_iff (P.a i)).mp hs
    have hshift := (bound_le_shift_iff_pos (P.w_pos i) hapos).mpr hlam
    exact cbfClip_eqv_right hlr hshift
  | neg =>
    rw [hs] at hlam
    have haneg := (ratSign_neg_iff (P.a i)).mp hs
    have hshift := (shift_le_bound_iff_neg (P.w_pos i) haneg).mpr hlam
    exact cbfClip_eqv_left hlr hshift

/-- Every `u(lambda)` lies inside the box `U`. -/
theorem dualVec_in_box {n : Nat} (P : CbfProblem n) (lam : RatQ) :
    InBoxSpec P.uMin P.uMax (dualVec P lam) :=
  fun i => cbfClip_in_box _ _ _ (le_of_lt (P.box_valid i))

/-- At `lambda = 0`, `u_i(0) == clip(u_nom_i, u_min_i, u_max_i)`. -/
theorem dualCoord_zero_eqv_clip {n : Nat} (P : CbfProblem n) (i : Fin n) :
    RatQ.eqv (dualCoord P RatQ.zero i) (cbfClip (P.uNom i) (P.uMin i) (P.uMax i)) := by
  have hshift : RatQ.eqv (dualShiftCoord P RatQ.zero i) (P.uNom i) := by
    unfold dualShiftCoord
    have hzm : RatQ.eqv (RatQ.mul RatQ.zero (P.a i)) RatQ.zero := zero_mul_eqv (P.a i)
    have hzd : RatQ.eqv (RatQ.divPos (RatQ.mul RatQ.zero (P.a i)) (P.w i) (P.w_pos i)) RatQ.zero := by
      show (0 * (P.a i).num * ((P.w i).den : Int)) * ((1 : Nat) : Int) =
           0 * (((1 * (P.a i).den) * (P.w i).num.toNat : Nat) : Int)
      rw [Int.zero_mul, Int.zero_mul, Int.zero_mul, Int.zero_mul]
    exact RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl (P.uNom i)) hzd) (add_zero_eqv (P.uNom i))
  have hlr := le_of_lt (P.box_valid i)
  exact RatQ.le_antisymm_eqv
    (cbfClip_monotone (RatQ.le_of_eqv hshift))
    (cbfClip_monotone (RatQ.le_of_eqv (RatQ.eqv_symm hshift)))

/-- **Piecewise-affine dual path identity (Lemma 1 & Eq. 13):**
    On any interval `[l1, l2]` containing no breakpoint strictly inside `(l1, l2)`,
    `phi(mu) == phi(l1) + phi'_+(l1) * (mu - l1)` for every `mu in [l1, l2]`. -/
theorem lemma1_phi_affine_on_breakpoint_free_interval {n : Nat} (P : CbfProblem n)
    (l1 l2 mu : RatQ) (h12 : RatQ.le l1 l2)
    (hNoBP : NoBreakpointInOpenInterval P l1 l2)
    (h1mu : RatQ.le l1 mu) (hmu2 : RatQ.le mu l2) :
    RatQ.eqv (dualPhi P mu)
             (RatQ.add (dualPhi P l1) (RatQ.mul (rightDeriv P l1) (RatQ.sub mu l1))) := by
  -- Express RHS as a single sumFinRatQ and match term-by-term!
  have hrhs : RatQ.eqv
      (RatQ.add (dualPhi P l1) (RatQ.mul (rightDeriv P l1) (RatQ.sub mu l1)))
      (sumFinRatQ (fun i =>
        RatQ.add (RatQ.mul (P.a i) (dualCoord P l1 i))
          (RatQ.mul (match isActiveAt P l1 i with | true => coordSlope P i | false => RatQ.zero)
                    (RatQ.sub mu l1)))) := by
    have hmul : RatQ.eqv (RatQ.mul (rightDeriv P l1) (RatQ.sub mu l1))
                         (sumFinRatQ (fun i =>
                           RatQ.mul (match isActiveAt P l1 i with
                                     | true => coordSlope P i
                                     | false => RatQ.zero)
                                    (RatQ.sub mu l1))) := by
      have hcomm := RatQ.mul_comm_eqv (rightDeriv P l1) (RatQ.sub mu l1)
      have hdist := RatQ.eqv_symm (sumFinRatQ_mul_left (RatQ.sub mu l1)
        (fun i => match isActiveAt P l1 i with | true => coordSlope P i | false => RatQ.zero))
      have hterm := sumFinRatQ_eqv_congr (fun i : Fin n =>
        RatQ.mul_comm_eqv (RatQ.sub mu l1)
          (match isActiveAt P l1 i with | true => coordSlope P i | false => RatQ.zero))
      exact RatQ.eqv_trans hcomm (RatQ.eqv_trans hdist hterm)
    exact RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) hmul) (RatQ.eqv_symm (sumFinRatQ_add _ _))
  refine RatQ.eqv_trans ?_ (RatQ.eqv_symm hrhs)
  apply sumFinRatQ_eqv_congr
  intro i
  -- Check if l1 == l2 first (degenerate point interval)
  cases hpt : RatQ.beqRat l1 l2 with
  | true =>
    have h12eq : RatQ.eqv l1 l2 := (beqRat_true_iff l1 l2).mp hpt
    have hmueq : RatQ.eqv mu l1 :=
      RatQ.le_antisymm_eqv (RatQ.le_trans hmu2 (RatQ.le_of_eqv (RatQ.eqv_symm h12eq))) h1mu
    have hsub0 : RatQ.eqv (RatQ.sub mu l1) RatQ.zero := (sub_eqv_zero_iff mu l1).mpr hmueq
    have hu_eq : RatQ.eqv (dualCoord P mu i) (dualCoord P l1 i) := by
      have hs_eq : RatQ.eqv (dualShiftCoord P mu i) (dualShiftCoord P l1 i) := by
        unfold dualShiftCoord
        apply add_eqv_congr (RatQ.eqv_refl _)
        exact divPos_eqv_congr (mul_eqv_congr hmueq (RatQ.eqv_refl _)) (RatQ.eqv_refl _)
          (P.w_pos i) (P.w_pos i)
      exact RatQ.le_antisymm_eqv (cbfClip_monotone (RatQ.le_of_eqv hs_eq))
        (cbfClip_monotone (RatQ.le_of_eqv (RatQ.eqv_symm hs_eq)))
    have hterm0 : RatQ.eqv
        (RatQ.mul (match isActiveAt P l1 i with | true => coordSlope P i | false => RatQ.zero)
                  (RatQ.sub mu l1)) RatQ.zero :=
      RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl _) hsub0) (mul_zero_eqv _)
    exact RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl (P.a i)) hu_eq)
      (RatQ.eqv_symm (RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) hterm0) (add_zero_eqv _)))
  | false =>
    have h12lt : RatQ.lt l1 l2 := lt_of_le_and_ne h12 ((beqRat_false_iff l1 l2).mp hpt)
    cases hs : ratSign (P.a i) with
    | zero =>
      have haz : RatQ.eqv (P.a i) RatQ.zero := (ratSign_zero_iff (P.a i)).mp hs
      have hact : isActiveAt P l1 i = false := by unfold isActiveAt; rw [hs]
      rw [hact]
      have hl : RatQ.eqv (RatQ.mul (P.a i) (dualCoord P mu i)) RatQ.zero :=
        RatQ.eqv_trans (mul_eqv_congr haz (RatQ.eqv_refl _)) (zero_mul_eqv _)
      have hr1 : RatQ.eqv (RatQ.mul (P.a i) (dualCoord P l1 i)) RatQ.zero :=
        RatQ.eqv_trans (mul_eqv_congr haz (RatQ.eqv_refl _)) (zero_mul_eqv _)
      have hr2 : RatQ.eqv (RatQ.mul RatQ.zero (RatQ.sub mu l1)) RatQ.zero := zero_mul_eqv _
      exact RatQ.eqv_trans hl (RatQ.eqv_symm
        (RatQ.eqv_trans (add_eqv_congr hr1 hr2) (add_zero_eqv RatQ.zero)))
    | pos | neg =>
      have hanz : ¬ RatQ.eqv (P.a i) RatQ.zero := by
        intro hz
        have hsz := (ratSign_zero_iff (P.a i)).mpr hz
        rw [hs] at hsz; cases hsz
      have hno := hNoBP i hanz
      -- Since lamRel_i is not in (l1, l2), either lamRel_i <= l1 or l2 <= lamRel_i
      cases hrel_dec : RatQ.bleRat (lamRel P i) l1 with
      | false =>
        -- l1 < lamRel_i, so l2 <= lamRel_i
        have hlt_rel : RatQ.lt l1 (lamRel P i) := (bleRat_false_iff _ _).mp hrel_dec
        have h2_le_rel : RatQ.le l2 (lamRel P i) := by
          cases hd2 : RatQ.bltRat (lamRel P i) l2 with
          | true => exact False.elim (hno.1 ⟨hlt_rel, (bltRat_true_iff _ _).mp hd2⟩)
          | false => exact (bltRat_false_iff _ _).mp hd2
        have hact : isActiveAt P l1 i = false := by
          unfold isActiveAt; rw [hs, hrel_dec]; rfl
        rw [hact]
        have hu_mu := eq11_dualCoord_below_rel P mu i hanz (RatQ.le_trans hmu2 h2_le_rel)
        have hu_l1 := eq11_dualCoord_below_rel P l1 i hanz (le_of_lt hlt_rel)
        have hsame := mul_eqv_congr (RatQ.eqv_refl (P.a i))
          (RatQ.eqv_trans hu_mu (RatQ.eqv_symm hu_l1))
        exact RatQ.eqv_trans hsame (RatQ.eqv_symm
          (RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) (zero_mul_eqv _)) (add_zero_eqv _)))
      | true =>
        have hrel_le1 : RatQ.le (lamRel P i) l1 := (bleRat_true_iff _ _).mp hrel_dec
        -- Check whether l1 < lamSat_i
        cases hsat_dec : RatQ.bltRat l1 (lamSat P i) with
        | false =>
          -- lamSat_i <= l1 <= mu
          have hsat_le1 : RatQ.le (lamSat P i) l1 := (bltRat_false_iff _ _).mp hsat_dec
          have hact : isActiveAt P l1 i = false := by
            unfold isActiveAt; rw [hs, hrel_dec, hsat_dec]; rfl
          rw [hact]
          have hu_mu := eq11_dualCoord_above_sat P mu i hanz (RatQ.le_trans hsat_le1 h1mu)
          have hu_l1 := eq11_dualCoord_above_sat P l1 i hanz hsat_le1
          have hsame := mul_eqv_congr (RatQ.eqv_refl (P.a i))
            (RatQ.eqv_trans hu_mu (RatQ.eqv_symm hu_l1))
          exact RatQ.eqv_trans hsame (RatQ.eqv_symm
            (RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) (zero_mul_eqv _)) (add_zero_eqv _)))
        | true =>
          -- lamRel_i <= l1 < lamSat_i and lamSat_i not in (l1, l2), so l2 <= lamSat_i!
          have h1_lt_sat : RatQ.lt l1 (lamSat P i) := (bltRat_true_iff _ _).mp hsat_dec
          have h2_le_sat : RatQ.le l2 (lamSat P i) := by
            cases hd2 : RatQ.bltRat (lamSat P i) l2 with
            | true => exact False.elim (hno.2 ⟨h1_lt_sat, (bltRat_true_iff _ _).mp hd2⟩)
            | false => exact (bltRat_false_iff _ _).mp hd2
          have hact : isActiveAt P l1 i = true := by
            unfold isActiveAt; rw [hs, hrel_dec, hsat_dec]; rfl
          rw [hact]
          have hu_mu := eq11_dualCoord_free P mu i hanz
            (RatQ.le_trans hrel_le1 h1mu) (RatQ.le_trans hmu2 h2_le_sat)
          have hu_l1 := eq11_dualCoord_free P l1 i hanz hrel_le1 (le_of_lt h1_lt_sat)
          -- Algebra: a_i * (uNom_i + mu*a_i/w_i) == a_i * (uNom_i + l1*a_i/w_i) + (a_i^2 / w_i)*(mu - l1)
          have hlhs := mul_eqv_congr (RatQ.eqv_refl (P.a i)) hu_mu
          have hrhs1 := mul_eqv_congr (RatQ.eqv_refl (P.a i)) hu_l1
          -- Prove equality of the affine expressions by multiplying by w_i > 0
          have hw_nz : ¬ RatQ.eqv (P.w i) RatQ.zero := fun hz =>
            lt_irrefl RatQ.zero (lt_congr (RatQ.eqv_refl _) hz (P.w_pos i))
          have hshift_eq : RatQ.eqv
              (RatQ.mul (P.a i) (dualShiftCoord P mu i))
              (RatQ.add (RatQ.mul (P.a i) (dualShiftCoord P l1 i))
                        (RatQ.mul (coordSlope P i) (RatQ.sub mu l1))) := by
            -- Both sides equal a_i * uNom_i + (mu * a_i^2) / w_i
            have hexp : ∀ t : RatQ,
                RatQ.eqv (RatQ.mul (P.a i) (dualShiftCoord P t i))
                         (RatQ.add (RatQ.mul (P.a i) (P.uNom i))
                                   (RatQ.mul (coordSlope P i) t)) := by
              intro t
              unfold dualShiftCoord coordSlope
              have d1 := mul_add_eqv (P.a i) (P.uNom i)
                (RatQ.divPos (RatQ.mul t (P.a i)) (P.w i) (P.w_pos i))
              -- a * ((t * a) / w) == (a^2 / w) * t  (check via multiplying by w)
              have d2 : RatQ.eqv
                  (RatQ.mul (P.a i) (RatQ.divPos (RatQ.mul t (P.a i)) (P.w i) (P.w_pos i)))
                  (RatQ.mul (RatQ.divPos (RatQ.sq (P.a i)) (P.w i) (P.w_pos i)) t) := by
                have hc1 : RatQ.eqv
                    (RatQ.mul (RatQ.mul (P.a i)
                      (RatQ.divPos (RatQ.mul t (P.a i)) (P.w i) (P.w_pos i))) (P.w i))
                    (RatQ.mul (RatQ.sq (P.a i)) t) := by
                  have s1 := mul_assoc_eqv (P.a i)
                    (RatQ.divPos (RatQ.mul t (P.a i)) (P.w i) (P.w_pos i)) (P.w i)
                  have s2 := mul_eqv_congr (RatQ.eqv_refl (P.a i))
                    (divPos_mul_cancel (RatQ.mul t (P.a i)) (P.w i) (P.w_pos i))
                  have s3 := mul_eqv_congr (RatQ.eqv_refl (P.a i)) (RatQ.mul_comm_eqv t (P.a i))
                  have s4 := RatQ.eqv_symm (mul_assoc_eqv (P.a i) (P.a i) t)
                  exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 s4))
                have hc2 : RatQ.eqv
                    (RatQ.mul (RatQ.mul (RatQ.divPos (RatQ.sq (P.a i)) (P.w i) (P.w_pos i)) t) (P.w i))
                    (RatQ.mul (RatQ.sq (P.a i)) t) := by
                  have s1 := mul_assoc_eqv (RatQ.divPos (RatQ.sq (P.a i)) (P.w i) (P.w_pos i)) t (P.w i)
                  have s2 := mul_eqv_congr
                    (RatQ.eqv_refl (RatQ.divPos (RatQ.sq (P.a i)) (P.w i) (P.w_pos i)))
                    (RatQ.mul_comm_eqv t (P.w i))
                  have s3 := RatQ.eqv_symm (mul_assoc_eqv
                    (RatQ.divPos (RatQ.sq (P.a i)) (P.w i) (P.w_pos i)) (P.w i) t)
                  have s4 := mul_eqv_congr (divPos_mul_cancel (RatQ.sq (P.a i)) (P.w i) (P.w_pos i))
                    (RatQ.eqv_refl t)
                  exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 s4))
                exact eqv_of_mul_right_eqv hw_nz (RatQ.eqv_trans hc1 (RatQ.eqv_symm hc2))
              exact RatQ.eqv_trans d1 (add_eqv_congr (RatQ.eqv_refl _) d2)
            have e_mu := hexp mu
            have e_l1 := hexp l1
            -- (a*unom + slope*l1) + slope*(mu - l1) == a*unom + slope*(l1 + (mu - l1)) == a*unom + slope*mu
            have r1 := add_eqv_congr e_l1 (RatQ.eqv_refl (RatQ.mul (coordSlope P i) (RatQ.sub mu l1)))
            have r2 := add_assoc_eqv (RatQ.mul (P.a i) (P.uNom i))
              (RatQ.mul (coordSlope P i) l1) (RatQ.mul (coordSlope P i) (RatQ.sub mu l1))
            have r3 := add_eqv_congr (RatQ.eqv_refl (RatQ.mul (P.a i) (P.uNom i)))
              (RatQ.eqv_symm (mul_add_eqv (coordSlope P i) l1 (RatQ.sub mu l1)))
            have r4 := add_eqv_congr (RatQ.eqv_refl (RatQ.mul (P.a i) (P.uNom i)))
              (mul_eqv_congr (RatQ.eqv_refl (coordSlope P i))
                (RatQ.eqv_trans (RatQ.add_comm_eqv l1 (RatQ.sub mu l1)) (add_sub_cancel_eqv mu l1)))
            exact RatQ.eqv_trans e_mu
              (RatQ.eqv_symm (RatQ.eqv_trans r1 (RatQ.eqv_trans r2 (RatQ.eqv_trans r3 r4))))
          exact RatQ.eqv_trans hlhs
            (RatQ.eqv_trans hshift_eq
              (add_eqv_congr (RatQ.eqv_symm hrhs1) (RatQ.eqv_refl _)))

/-! ### 3. Lemma 1: Exact Strong-Convexity Lagrangian Optimality & Monotone Dual Path -/

/-- Pure algebraic 1D identity:
    `((1/2) w (v - unom)^2 - lam a v) - ((1/2) w (u - unom)^2 - lam a u)`
    `== (1/2) w (v - u)^2 + w (u - (unom + lam a / w)) (v - u)`. -/
private theorem coord_lagrangian_excess_eqv (w a unom lam u v : RatQ) (hw : RatQ.lt RatQ.zero w) :
    let z := RatQ.add unom (RatQ.divPos (RatQ.mul lam a) w hw)
    RatQ.eqv
      (RatQ.sub
        (RatQ.sub (RatQ.mul halfQ (RatQ.mul w (RatQ.sq (RatQ.sub v unom)))) (RatQ.mul lam (RatQ.mul a v)))
        (RatQ.sub (RatQ.mul halfQ (RatQ.mul w (RatQ.sq (RatQ.sub u unom)))) (RatQ.mul lam (RatQ.mul a u))))
      (RatQ.add
        (RatQ.mul halfQ (RatQ.mul w (RatQ.sq (RatQ.sub v u))))
        (RatQ.mul w (RatQ.mul (RatQ.sub u z) (RatQ.sub v u)))) := by
  intro z
  -- Step A: (v - unom)^2 == (v - u)^2 + 2*(u - unom)*(v - u) + (u - unom)^2
  have hvu : RatQ.eqv (RatQ.sub v unom) (RatQ.add (RatQ.sub v u) (RatQ.sub u unom)) := by
    unfold RatQ.sub
    have s1 := add_assoc_eqv v (RatQ.neg u) (RatQ.add u (RatQ.neg unom))
    have s2 := add_eqv_congr (RatQ.eqv_refl v)
      (RatQ.eqv_symm (add_assoc_eqv (RatQ.neg u) u (RatQ.neg unom)))
    have s3 := add_eqv_congr (RatQ.eqv_refl v)
      (add_eqv_congr (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg u) u) (add_neg_self_eqv u))
        (RatQ.eqv_refl (RatQ.neg unom)))
    have s4 := add_eqv_congr (RatQ.eqv_refl v) (zero_add_eqv (RatQ.neg unom))
    exact RatQ.eqv_symm (RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 s4)))
  have hsq_exp : ∀ x y : RatQ,
      RatQ.eqv (RatQ.sq (RatQ.add x y))
               (RatQ.add (RatQ.add (RatQ.sq x) (RatQ.mul twoQ (RatQ.mul y x))) (RatQ.sq y)) := by
    intro x y
    unfold RatQ.sq
    have e1 := add_mul_eqv x y (RatQ.add x y)
    have e2 := add_eqv_congr (mul_add_eqv x x y) (mul_add_eqv y x y)
    -- (x*x + x*y) + (y*x + y*y) == (x*x + (y*x + y*x)) + y*y
    have e3 := add_assoc_eqv (RatQ.mul x x) (RatQ.mul x y) (RatQ.add (RatQ.mul y x) (RatQ.mul y y))
    have e4 := add_eqv_congr (RatQ.eqv_refl (RatQ.mul x x))
      (RatQ.eqv_symm (add_assoc_eqv (RatQ.mul x y) (RatQ.mul y x) (RatQ.mul y y)))
    have h2yx : RatQ.eqv (RatQ.add (RatQ.mul x y) (RatQ.mul y x))
                         (RatQ.mul twoQ (RatQ.mul y x)) := by
      have h11 : RatQ.eqv twoQ (RatQ.add RatQ.one RatQ.one) := by decide
      have g1 := mul_eqv_congr h11 (RatQ.eqv_refl (RatQ.mul y x))
      have g2 := add_mul_eqv RatQ.one RatQ.one (RatQ.mul y x)
      have g3 := add_eqv_congr (one_mul_eqv (RatQ.mul y x)) (one_mul_eqv (RatQ.mul y x))
      have g4 := add_eqv_congr (RatQ.mul_comm_eqv x y) (RatQ.eqv_refl (RatQ.mul y x))
      exact RatQ.eqv_trans g4 (RatQ.eqv_symm (RatQ.eqv_trans g1 (RatQ.eqv_trans g2 g3)))
    have e5 := add_eqv_congr (RatQ.eqv_refl (RatQ.mul x x))
      (add_eqv_congr h2yx (RatQ.eqv_refl (RatQ.mul y y)))
    have e6 := RatQ.eqv_symm (add_assoc_eqv (RatQ.mul x x)
      (RatQ.mul twoQ (RatQ.mul y x)) (RatQ.mul y y))
    exact RatQ.eqv_trans e1 (RatQ.eqv_trans e2
      (RatQ.eqv_trans e3 (RatQ.eqv_trans e4 (RatQ.eqv_trans e5 e6))))
  -- Step B: half * w * ((v-unom)^2 - (u-unom)^2) == half*w*(v-u)^2 + w*(u-unom)*(v-u)
  have hdiff_sq : RatQ.eqv
      (RatQ.sub (RatQ.mul halfQ (RatQ.mul w (RatQ.sq (RatQ.sub v unom))))
                (RatQ.mul halfQ (RatQ.mul w (RatQ.sq (RatQ.sub u unom)))))
      (RatQ.add (RatQ.mul halfQ (RatQ.mul w (RatQ.sq (RatQ.sub v u))))
                (RatQ.mul w (RatQ.mul (RatQ.sub u unom) (RatQ.sub v u)))) := by
    have hsq1 := RatQ.eqv_trans (sq_eqv_congr hvu) (hsq_exp (RatQ.sub v u) (RatQ.sub u unom))
    -- Multiply hsq1 by halfQ * w and subtract halfQ * w * (u - unom)^2
    let c := RatQ.mul halfQ w
    have hmw : ∀ q : RatQ, RatQ.eqv (RatQ.mul halfQ (RatQ.mul w q)) (RatQ.mul c q) :=
      fun q => RatQ.eqv_symm (mul_assoc_eqv halfQ w q)
    have hsub_c := sub_eqv_congr (hmw (RatQ.sq (RatQ.sub v unom))) (hmw (RatQ.sq (RatQ.sub u unom)))
    have hsub_sq := RatQ.eqv_trans (RatQ.eqv_symm (mul_sub_eqv c _ _))
      (mul_eqv_congr (RatQ.eqv_refl c)
        (sub_eqv_congr hsq1 (RatQ.eqv_refl (RatQ.sq (RatQ.sub u unom)))))
    -- ((A + B) + C) - C == A + B
    have hcancel_C : ∀ A B C : RatQ, RatQ.eqv (RatQ.sub (RatQ.add (RatQ.add A B) C) C) (RatQ.add A B) := by
      intro A B C
      unfold RatQ.sub
      exact RatQ.eqv_trans (add_assoc_eqv (RatQ.add A B) C (RatQ.neg C))
        (RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) (add_neg_self_eqv C)) (add_zero_eqv _))
    have hred := mul_eqv_congr (RatQ.eqv_refl c)
      (hcancel_C (RatQ.sq (RatQ.sub v u))
        (RatQ.mul twoQ (RatQ.mul (RatQ.sub u unom) (RatQ.sub v u)))
        (RatQ.sq (RatQ.sub u unom)))
    have hdist := mul_add_eqv c (RatQ.sq (RatQ.sub v u))
      (RatQ.mul twoQ (RatQ.mul (RatQ.sub u unom) (RatQ.sub v u)))
    -- c * (twoQ * p) = (halfQ * w) * (twoQ * p) == w * p
    have h2cancel : ∀ p : RatQ, RatQ.eqv (RatQ.mul c (RatQ.mul twoQ p)) (RatQ.mul w p) := by
      intro p
      have k1 := RatQ.eqv_symm (mul_assoc_eqv c twoQ p)
      have k2 : RatQ.eqv (RatQ.mul c twoQ) w := by
        have m1 := mul_assoc_eqv halfQ w twoQ
        have m2 := mul_eqv_congr (RatQ.eqv_refl halfQ) (RatQ.mul_comm_eqv w twoQ)
        have m3 := RatQ.eqv_symm (mul_assoc_eqv halfQ twoQ w)
        have m4 := mul_eqv_congr ratQ_half_two_eqv (RatQ.eqv_refl w)
        exact RatQ.eqv_trans m1 (RatQ.eqv_trans m2 (RatQ.eqv_trans m3 (RatQ.eqv_trans m4 (one_mul_eqv w))))
      exact RatQ.eqv_trans k1 (mul_eqv_congr k2 (RatQ.eqv_refl p))
    exact RatQ.eqv_trans hsub_c
      (RatQ.eqv_trans hsub_sq
        (RatQ.eqv_trans hred
          (RatQ.eqv_trans hdist
            (add_eqv_congr (RatQ.eqv_symm (hmw _)) (h2cancel _)))))
  -- Step C: (A1 - B1) - (A2 - B2) == (A1 - A2) - (B1 - B2)
  have hrearr_sub : ∀ A1 B1 A2 B2 : RatQ,
      RatQ.eqv (RatQ.sub (RatQ.sub A1 B1) (RatQ.sub A2 B2))
               (RatQ.sub (RatQ.sub A1 A2) (RatQ.sub B1 B2)) := by
    intro A1 B1 A2 B2
    unfold RatQ.sub
    have hneg1 := add_eqv_congr (RatQ.eqv_refl (RatQ.add A1 (RatQ.neg B1))) (neg_add_eqv A2 (RatQ.neg B2))
    have hneg2 := add_eqv_congr (RatQ.eqv_refl (RatQ.add A1 (RatQ.neg B1)))
      (add_eqv_congr (RatQ.eqv_refl (RatQ.neg A2)) (neg_neg_eqv B2))
    have hrneg1 := add_eqv_congr (RatQ.eqv_refl (RatQ.add A1 (RatQ.neg A2))) (neg_add_eqv B1 (RatQ.neg B2))
    have hrneg2 := add_eqv_congr (RatQ.eqv_refl (RatQ.add A1 (RatQ.neg A2)))
      (add_eqv_congr (RatQ.eqv_refl (RatQ.neg B1)) (neg_neg_eqv B2))
    -- (A1 + -B1) + (-A2 + B2) == (A1 + -A2) + (-B1 + B2)
    have swap4 : ∀ p q r s : RatQ,
        RatQ.eqv (RatQ.add (RatQ.add p q) (RatQ.add r s))
                 (RatQ.add (RatQ.add p r) (RatQ.add q s)) := by
      intro p q r s
      exact RatQ.eqv_trans (add_assoc_eqv p q (RatQ.add r s))
        (RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl p) (RatQ.eqv_symm (add_assoc_eqv q r s)))
          (RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl p)
            (add_eqv_congr (RatQ.add_comm_eqv q r) (RatQ.eqv_refl s)))
            (RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl p) (add_assoc_eqv r q s))
              (RatQ.eqv_symm (add_assoc_eqv p r (RatQ.add q s))))))
    exact RatQ.eqv_trans hneg1 (RatQ.eqv_trans hneg2
      (RatQ.eqv_trans (swap4 A1 (RatQ.neg B1) (RatQ.neg A2) B2)
        (RatQ.eqv_symm (RatQ.eqv_trans hrneg1 hrneg2))))
  -- Step D: lam*(a*v) - lam*(a*u) == w * ((lam*a)/w) * (v - u)
  have hlin : RatQ.eqv
      (RatQ.sub (RatQ.mul lam (RatQ.mul a v)) (RatQ.mul lam (RatQ.mul a u)))
      (RatQ.mul w (RatQ.mul (RatQ.divPos (RatQ.mul lam a) w hw) (RatQ.sub v u))) := by
    have s1 := RatQ.eqv_symm (mul_sub_eqv lam (RatQ.mul a v) (RatQ.mul a u))
    have s2 := mul_eqv_congr (RatQ.eqv_refl lam) (RatQ.eqv_symm (mul_sub_eqv a v u))
    have s3 := RatQ.eqv_symm (mul_assoc_eqv lam a (RatQ.sub v u))
    have s4 := mul_eqv_congr (RatQ.eqv_symm (mul_divPos_cancel (RatQ.mul lam a) w hw))
      (RatQ.eqv_refl (RatQ.sub v u))
    have s5 := mul_assoc_eqv w (RatQ.divPos (RatQ.mul lam a) w hw) (RatQ.sub v u)
    exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 (RatQ.eqv_trans s4 s5)))
  -- Step E: w*(u - unom)*(v - u) - w*((lam*a)/w)*(v - u) == w*(u - z)*(v - u)
  have hcomb : RatQ.eqv
      (RatQ.sub (RatQ.mul w (RatQ.mul (RatQ.sub u unom) (RatQ.sub v u)))
                (RatQ.mul w (RatQ.mul (RatQ.divPos (RatQ.mul lam a) w hw) (RatQ.sub v u))))
      (RatQ.mul w (RatQ.mul (RatQ.sub u z) (RatQ.sub v u))) := by
    have t1 := RatQ.eqv_symm (mul_sub_eqv w
      (RatQ.mul (RatQ.sub u unom) (RatQ.sub v u))
      (RatQ.mul (RatQ.divPos (RatQ.mul lam a) w hw) (RatQ.sub v u)))
    have t2 := mul_eqv_congr (RatQ.eqv_refl w)
      (RatQ.eqv_symm (sub_mul_eqv (RatQ.sub u unom) (RatQ.divPos (RatQ.mul lam a) w hw) (RatQ.sub v u)))
    have t3 : RatQ.eqv (RatQ.sub (RatQ.sub u unom) (RatQ.divPos (RatQ.mul lam a) w hw))
                       (RatQ.sub u z) := by
      unfold RatQ.sub
      exact RatQ.eqv_trans (add_assoc_eqv u (RatQ.neg unom) _)
        (add_eqv_congr (RatQ.eqv_refl u) (RatQ.eqv_symm (neg_add_eqv unom _)))
    exact RatQ.eqv_trans t1 (RatQ.eqv_trans t2
      (mul_eqv_congr (RatQ.eqv_refl w) (mul_eqv_congr t3 (RatQ.eqv_refl (RatQ.sub v u)))))
  -- Combine Steps B, C, D, E: (Q + L1) - L2 == Q + (L1 - L2) == Q + w*(u - z)*(v - u)
  have hstep1 := hrearr_sub
    (RatQ.mul halfQ (RatQ.mul w (RatQ.sq (RatQ.sub v unom))))
    (RatQ.mul lam (RatQ.mul a v))
    (RatQ.mul halfQ (RatQ.mul w (RatQ.sq (RatQ.sub u unom))))
    (RatQ.mul lam (RatQ.mul a u))
  have hstep2 := sub_eqv_congr hdiff_sq hlin
  have hstep3 : RatQ.eqv
      (RatQ.sub (RatQ.add (RatQ.mul halfQ (RatQ.mul w (RatQ.sq (RatQ.sub v u))))
                          (RatQ.mul w (RatQ.mul (RatQ.sub u unom) (RatQ.sub v u))))
                (RatQ.mul w (RatQ.mul (RatQ.divPos (RatQ.mul lam a) w hw) (RatQ.sub v u))))
      (RatQ.add (RatQ.mul halfQ (RatQ.mul w (RatQ.sq (RatQ.sub v u))))
                (RatQ.sub (RatQ.mul w (RatQ.mul (RatQ.sub u unom) (RatQ.sub v u)))
                          (RatQ.mul w (RatQ.mul (RatQ.divPos (RatQ.mul lam a) w hw) (RatQ.sub v u))))) := by
    unfold RatQ.sub
    exact add_assoc_eqv _ _ _
  exact RatQ.eqv_trans hstep1
    (RatQ.eqv_trans hstep2
      (RatQ.eqv_trans hstep3 (add_eqv_congr (RatQ.eqv_refl _) hcomb)))

/-- **Exact Strong-Convexity Lagrangian Optimality (Eq. 10 & Eq. 14 foundation):**
    For every `lam : RatQ` and every `v in U`,
    `L(u(lam), lam) + (1/2) sum_i w_i (v_i - u_i(lam))^2 <= L(v, lam)`. -/
theorem lemma1_dual_lagrangian_excess {n : Nat} (P : CbfProblem n) (lam : RatQ)
    (v : Fin n → RatQ) (hv : InBoxSpec P.uMin P.uMax v) :
    RatQ.le (RatQ.add (dualLagrangian P lam (dualVec P lam)) (quadGap P v (dualVec P lam)))
            (dualLagrangian P lam v) := by
  -- Rewrite L(v) - L(u) as sumFinRatQ of per-coordinate differences
  have hL_sum : ∀ u : Fin n → RatQ,
      RatQ.eqv (dualLagrangian P lam u)
               (sumFinRatQ (fun i =>
                 RatQ.sub (RatQ.mul halfQ (RatQ.mul (P.w i) (RatQ.sq (RatQ.sub (u i) (P.uNom i)))))
                          (RatQ.mul lam (RatQ.mul (P.a i) (u i))))) := by
    intro u
    unfold dualLagrangian quadObj dotRatQ
    exact RatQ.eqv_trans
      (sub_eqv_congr (RatQ.eqv_symm (sumFinRatQ_mul_left halfQ _))
                     (RatQ.eqv_symm (sumFinRatQ_mul_left lam _)))
      (RatQ.eqv_symm (sumFinRatQ_sub _ _))
  have hdiff_eq : RatQ.eqv
      (RatQ.sub (dualLagrangian P lam v) (dualLagrangian P lam (dualVec P lam)))
      (sumFinRatQ (fun i =>
        RatQ.add (RatQ.mul halfQ (RatQ.mul (P.w i) (RatQ.sq (RatQ.sub (v i) (dualCoord P lam i)))))
                 (RatQ.mul (P.w i) (RatQ.mul (RatQ.sub (dualCoord P lam i) (dualShiftCoord P lam i))
                                             (RatQ.sub (v i) (dualCoord P lam i)))))) := by
    have s1 := sub_eqv_congr (hL_sum v) (hL_sum (dualVec P lam))
    have s2 := RatQ.eqv_symm (sumFinRatQ_sub
      (fun i => RatQ.sub (RatQ.mul halfQ (RatQ.mul (P.w i) (RatQ.sq (RatQ.sub (v i) (P.uNom i)))))
                         (RatQ.mul lam (RatQ.mul (P.a i) (v i))))
      (fun i => RatQ.sub (RatQ.mul halfQ (RatQ.mul (P.w i) (RatQ.sq (RatQ.sub (dualVec P lam i) (P.uNom i)))))
                         (RatQ.mul lam (RatQ.mul (P.a i) (dualVec P lam i)))))
    have s3 := sumFinRatQ_eqv_congr (fun i =>
      coord_lagrangian_excess_eqv (P.w i) (P.a i) (P.uNom i) lam (dualCoord P lam i) (v i) (P.w_pos i))
    exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 s3)
  have hsplit : RatQ.eqv
      (sumFinRatQ (fun i =>
        RatQ.add (RatQ.mul halfQ (RatQ.mul (P.w i) (RatQ.sq (RatQ.sub (v i) (dualCoord P lam i)))))
                 (RatQ.mul (P.w i) (RatQ.mul (RatQ.sub (dualCoord P lam i) (dualShiftCoord P lam i))
                                             (RatQ.sub (v i) (dualCoord P lam i))))))
      (RatQ.add (quadGap P v (dualVec P lam))
        (sumFinRatQ (fun i =>
          RatQ.mul (P.w i) (RatQ.mul (RatQ.sub (dualCoord P lam i) (dualShiftCoord P lam i))
                                     (RatQ.sub (v i) (dualCoord P lam i)))))) := by
    have hadd := sumFinRatQ_add
      (fun i => RatQ.mul halfQ (RatQ.mul (P.w i) (RatQ.sq (RatQ.sub (v i) (dualCoord P lam i)))))
      (fun i => RatQ.mul (P.w i) (RatQ.mul (RatQ.sub (dualCoord P lam i) (dualShiftCoord P lam i))
                                           (RatQ.sub (v i) (dualCoord P lam i))))
    have hqg : RatQ.eqv
        (sumFinRatQ (fun i => RatQ.mul halfQ (RatQ.mul (P.w i) (RatQ.sq (RatQ.sub (v i) (dualCoord P lam i))))))
        (quadGap P v (dualVec P lam)) :=
      sumFinRatQ_mul_left halfQ _
    exact RatQ.eqv_trans hadd (add_eqv_congr hqg (RatQ.eqv_refl _))
  -- Variational sum is >= 0 by cbfClip_variational_nonneg
  have hvar_nn : RatQ.le RatQ.zero
      (sumFinRatQ (fun i =>
        RatQ.mul (P.w i) (RatQ.mul (RatQ.sub (dualCoord P lam i) (dualShiftCoord P lam i))
                                   (RatQ.sub (v i) (dualCoord P lam i))))) := by
    apply sumFinRatQ_nonneg
    intro i
    exact RatQ.mul_nonneg (le_of_lt (P.w_pos i))
      (cbfClip_variational_nonneg (dualShiftCoord P lam i) (P.uMin i) (P.uMax i) (v i)
        (le_of_lt (P.box_valid i)) (hv i).1 (hv i).2)
  have hgap_le_diff : RatQ.le (quadGap P v (dualVec P lam))
      (RatQ.sub (dualLagrangian P lam v) (dualLagrangian P lam (dualVec P lam))) := by
    have h1 : RatQ.le (RatQ.add (quadGap P v (dualVec P lam)) RatQ.zero)
                      (RatQ.add (quadGap P v (dualVec P lam)) _) :=
      RatQ.add_le_add (RatQ.le_refl _) hvar_nn
    exact le_congr (add_zero_eqv _) (RatQ.eqv_symm (RatQ.eqv_trans hdiff_eq hsplit)) h1
  -- Add L(u(lam), lam) to both sides
  have haddL := RatQ.add_le_add (RatQ.le_refl (dualLagrangian P lam (dualVec P lam))) hgap_le_diff
  have hrhs_cancel : RatQ.eqv
      (RatQ.add (dualLagrangian P lam (dualVec P lam))
                (RatQ.sub (dualLagrangian P lam v) (dualLagrangian P lam (dualVec P lam))))
      (dualLagrangian P lam v) :=
    RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (add_sub_cancel_eqv _ _)
  exact le_congr (RatQ.eqv_refl _) hrhs_cancel haddL

/-- `quadGap P v u >= 0` always. -/
theorem quadGap_nonneg {n : Nat} (P : CbfProblem n) (v u : Fin n → RatQ) :
    RatQ.le RatQ.zero (quadGap P v u) := by
  unfold quadGap
  exact RatQ.mul_nonneg (by decide)
    (sumFinRatQ_nonneg (fun i => RatQ.mul_nonneg (le_of_lt (P.w_pos i)) (RatQ.ratq_sq_nonneg _)))

/-- `quadGap P v u > 0` whenever `v` and `u` differ at any coordinate `i`. -/
theorem quadGap_pos_of_ne {n : Nat} (P : CbfProblem n) (v u : Fin n → RatQ)
    (i0 : Fin n) (hne : ¬ RatQ.eqv (v i0) (u i0)) :
    RatQ.lt RatQ.zero (quadGap P v u) := by
  unfold quadGap
  have hsub_nz : ¬ RatQ.eqv (RatQ.sub (v i0) (u i0)) RatQ.zero :=
    fun hz => hne ((sub_eqv_zero_iff (v i0) (u i0)).mp hz)
  have hterm_pos : RatQ.lt RatQ.zero (RatQ.mul (P.w i0) (RatQ.sq (RatQ.sub (v i0) (u i0)))) :=
    mul_pos (P.w_pos i0) (sq_pos_of_ne_zero hsub_nz)
  have hsum_pos : RatQ.lt RatQ.zero
      (sumFinRatQ (fun i => RatQ.mul (P.w i) (RatQ.sq (RatQ.sub (v i) (u i))))) :=
    sumFinRatQ_pos
      (fun i => RatQ.mul_nonneg (le_of_lt (P.w_pos i)) (RatQ.ratq_sq_nonneg _))
      i0 hterm_pos
  exact mul_pos (by decide) hsum_pos

/-- **Lemma 1 (Eq. 10 Lagrangian optimality):** `u(lambda)` minimizes `J(u) - lambda a^T u` over `U`. -/
theorem lemma1_dual_minimizes_lagrangian {n : Nat} (P : CbfProblem n) (lam : RatQ)
    (v : Fin n → RatQ) (hv : InBoxSpec P.uMin P.uMax v) :
    RatQ.le (dualLagrangian P lam (dualVec P lam)) (dualLagrangian P lam v) := by
  have hex := lemma1_dual_lagrangian_excess P lam v hv
  have hnn := quadGap_nonneg P v (dualVec P lam)
  have h1 : RatQ.le (dualLagrangian P lam (dualVec P lam))
                    (RatQ.add (dualLagrangian P lam (dualVec P lam)) (quadGap P v (dualVec P lam))) :=
    le_congr (add_zero_eqv _) (RatQ.eqv_refl _)
      (RatQ.add_le_add (RatQ.le_refl _) hnn)
  exact RatQ.le_trans h1 hex

/-- **Lemma 1 (Monotone dual path):** For each coordinate `i`, `a_i * u_i(lambda)` is nondecreasing. -/
theorem lemma1_dualCoord_monotone {n : Nat} (P : CbfProblem n) (i : Fin n)
    (l1 l2 : RatQ) (h12 : RatQ.le l1 l2) :
    RatQ.le (RatQ.mul (P.a i) (dualCoord P l1 i)) (RatQ.mul (P.a i) (dualCoord P l2 i)) := by
  cases hs : ratSign (P.a i) with
  | zero =>
    have haz := (ratSign_zero_iff (P.a i)).mp hs
    have h1 := RatQ.eqv_trans (mul_eqv_congr haz (RatQ.eqv_refl (dualCoord P l1 i)))
      (zero_mul_eqv (dualCoord P l1 i))
    have h2 := RatQ.eqv_trans (mul_eqv_congr haz (RatQ.eqv_refl (dualCoord P l2 i)))
      (zero_mul_eqv (dualCoord P l2 i))
    exact RatQ.le_of_eqv (RatQ.eqv_trans h1 (RatQ.eqv_symm h2))
  | pos =>
    have hapos := (ratSign_pos_iff (P.a i)).mp hs
    have hmul : RatQ.le (RatQ.mul l1 (P.a i)) (RatQ.mul l2 (P.a i)) :=
      RatQ.mul_le_mul_of_nonneg_right h12 (le_of_lt hapos)
    have hdiv : RatQ.le (RatQ.divPos (RatQ.mul l1 (P.a i)) (P.w i) (P.w_pos i))
                        (RatQ.divPos (RatQ.mul l2 (P.a i)) (P.w i) (P.w_pos i)) := by
      have d1 := RatQ.eqv_symm (divRaw_eqv_divPos (RatQ.mul l1 (P.a i)) (P.w i) (P.w_pos i))
      have d2 := RatQ.eqv_symm (divRaw_eqv_divPos (RatQ.mul l2 (P.a i)) (P.w i) (P.w_pos i))
      rw [le_congr_iff d1 d2, divRaw_le_iff_of_pos (P.w_pos i)]
      have hwnz : ¬ RatQ.eqv (P.w i) RatQ.zero := fun hz =>
        lt_irrefl RatQ.zero (lt_congr (RatQ.eqv_refl _) hz (P.w_pos i))
      exact le_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (divRaw_mul_cancel _ _ hwnz)) hmul
    have hshift : RatQ.le (dualShiftCoord P l1 i) (dualShiftCoord P l2 i) :=
      RatQ.add_le_add (RatQ.le_refl (P.uNom i)) hdiv
    exact RatQ.mul_le_mul_of_nonneg_left (cbfClip_monotone hshift) (le_of_lt hapos)
  | neg =>
    have haneg := (ratSign_neg_iff (P.a i)).mp hs
    have hmul : RatQ.le (RatQ.mul l2 (P.a i)) (RatQ.mul l1 (P.a i)) :=
      le_congr (RatQ.mul_comm_eqv _ _) (RatQ.mul_comm_eqv _ _)
        (mul_le_mul_of_nonpos_left h12 (le_of_lt haneg))
    have hdiv : RatQ.le (RatQ.divPos (RatQ.mul l2 (P.a i)) (P.w i) (P.w_pos i))
                        (RatQ.divPos (RatQ.mul l1 (P.a i)) (P.w i) (P.w_pos i)) := by
      have d1 := RatQ.eqv_symm (divRaw_eqv_divPos (RatQ.mul l2 (P.a i)) (P.w i) (P.w_pos i))
      have d2 := RatQ.eqv_symm (divRaw_eqv_divPos (RatQ.mul l1 (P.a i)) (P.w i) (P.w_pos i))
      rw [le_congr_iff d1 d2, divRaw_le_iff_of_pos (P.w_pos i)]
      have hwnz : ¬ RatQ.eqv (P.w i) RatQ.zero := fun hz =>
        lt_irrefl RatQ.zero (lt_congr (RatQ.eqv_refl _) hz (P.w_pos i))
      exact le_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (divRaw_mul_cancel _ _ hwnz)) hmul
    have hshift : RatQ.le (dualShiftCoord P l2 i) (dualShiftCoord P l1 i) :=
      RatQ.add_le_add (RatQ.le_refl (P.uNom i)) hdiv
    exact mul_le_mul_of_nonpos_left (cbfClip_monotone hshift) (le_of_lt haneg)

/-- **Lemma 1 (`arXiv:2611.21075` Eq. 11):** `phi(lambda) = a^T u(lambda)` is nondecreasing
    on `[0, infinity)` (`MonotoneDualPathSpec (dualPhi P)`). -/
theorem lemma1_phi_nondecreasing {n : Nat} (P : CbfProblem n) :
    MonotoneDualPathSpec (dualPhi P) := by
  intro l1 l2 _ h12
  exact sumFinRatQ_le_sum (fun i => lemma1_dualCoord_monotone P i l1 l2 h12)

/-! ### 4. Lemma 2: Finite Positive Breakpoint Event Bounds (`<= 2n` general, `<= n` admissible) -/

theorem coordPosEvents_le_two {n : Nat} (P : CbfProblem n) (i : Fin n) :
    (coordPosEvents P i).length ≤ 2 := by
  unfold coordPosEvents
  cases ratSign (P.a i) with
  | zero => exact Nat.zero_le 2
  | pos | neg =>
    cases RatQ.bltRat RatQ.zero (lamRel P i) <;>
    cases RatQ.bltRat RatQ.zero (lamSat P i)
    · exact Nat.zero_le 2
    · exact Nat.le_succ 1
    · exact Nat.le_succ 1
    · exact Nat.le_refl 2

theorem coordPosEvents_admissible_le_one {n : Nat} (P : CbfProblem n) (i : Fin n)
    (hlo : RatQ.le (P.uMin i) (P.uNom i)) (hhi : RatQ.le (P.uNom i) (P.uMax i)) :
    (coordPosEvents P i).length ≤ 1 ∧
    ∀ e, e ∈ coordPosEvents P i → e.kind = EventKind.saturate := by
  unfold coordPosEvents
  cases hs : ratSign (P.a i) with
  | zero =>
    exact ⟨Nat.zero_le 1, fun _ h => by cases h⟩
  | pos | neg =>
    have hanz : ¬ RatQ.eqv (P.a i) RatQ.zero := by
      intro hz
      have hsz := (ratSign_zero_iff (P.a i)).mpr hz
      rw [hs] at hsz; cases hsz
    have hrel_le0 := (eq12_admissible_breakpoint_signs P i hlo hhi hanz).1
    have hrel_false : RatQ.bltRat RatQ.zero (lamRel P i) = false :=
      (bltRat_false_iff RatQ.zero (lamRel P i)).mpr hrel_le0
    rw [hrel_false]
    cases RatQ.bltRat RatQ.zero (lamSat P i) with
    | false =>
      exact ⟨Nat.zero_le 1, fun _ h => by cases h⟩
    | true =>
      refine ⟨Nat.le_refl 1, ?_⟩
      intro e he
      cases he with
      | head => rfl
      | tail _ ht => cases ht

theorem isAdmissibleNominalAux_sound {n : Nat} (P : CbfProblem n) :
    ∀ (k : Nat) (hk : k ≤ n), isAdmissibleNominalAux P k hk = true →
    ∀ (j : Nat) (hj : j < k),
      RatQ.le (P.uMin ⟨j, Nat.lt_of_lt_of_le hj hk⟩) (P.uNom ⟨j, Nat.lt_of_lt_of_le hj hk⟩) ∧
      RatQ.le (P.uNom ⟨j, Nat.lt_of_lt_of_le hj hk⟩) (P.uMax ⟨j, Nat.lt_of_lt_of_le hj hk⟩)
  | 0, _, _, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | k + 1, hk, h, j, hj => by
    unfold isAdmissibleNominalAux at h
    have h12 := CertComb.bool_and_left h
    have htail := CertComb.bool_and_right h
    have hlo := (bleRat_true_iff _ _).mp (CertComb.bool_and_left h12)
    have hhi := (bleRat_true_iff _ _).mp (CertComb.bool_and_right h12)
    cases hjk : Nat.decEq j k with
    | isTrue heq =>
      subst heq
      exact ⟨hlo, hhi⟩
    | isFalse hne =>
      have hjlt : j < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hne
      exact isAdmissibleNominalAux_sound P k (Nat.le_of_succ_le hk) htail j hjlt

theorem isAdmissibleNominal_sound {n : Nat} (P : CbfProblem n)
    (h : isAdmissibleNominal P = true) :
    InBoxSpec P.uMin P.uMax P.uNom :=
  fun i => isAdmissibleNominalAux_sound P n (Nat.le_refl n) h i.val i.isLt

private theorem collectPosEventsAux_le_2k {n : Nat} (P : CbfProblem n) :
    ∀ (k : Nat) (hk : k ≤ n), (collectPosEventsAux P k hk).length ≤ 2 * k
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    unfold collectPosEventsAux
    rw [List.length_append]
    have h1 := collectPosEventsAux_le_2k P k (Nat.le_of_succ_le hk)
    have h2 := coordPosEvents_le_two P ⟨k, hk⟩
    have h3 : (collectPosEventsAux P k (Nat.le_of_succ_le hk)).length +
              (coordPosEvents P ⟨k, hk⟩).length ≤ 2 * k + 2 := Nat.add_le_add h1 h2
    exact h3

private theorem mem_append_elim {α : Type u} {x : α} :
    ∀ {xs ys : List α}, x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys
  | [], _, h => Or.inr h
  | a :: as, ys, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head as)
    | tail _ htl =>
      cases mem_append_elim htl with
      | inl hl => exact Or.inl (List.Mem.tail a hl)
      | inr hr => exact Or.inr hr

private theorem collectPosEventsAux_admissible_le_k {n : Nat} (P : CbfProblem n)
    (hadm : InBoxSpec P.uMin P.uMax P.uNom) :
    ∀ (k : Nat) (hk : k ≤ n),
      (collectPosEventsAux P k hk).length ≤ k ∧
      ∀ e, e ∈ collectPosEventsAux P k hk → e.kind = EventKind.saturate
  | 0, _ => ⟨Nat.le_refl 0, fun _ h => by cases h⟩
  | k + 1, hk =>
    let ih := collectPosEventsAux_admissible_le_k P hadm k (Nat.le_of_succ_le hk)
    let hc := coordPosEvents_admissible_le_one P ⟨k, hk⟩ (hadm ⟨k, hk⟩).1 (hadm ⟨k, hk⟩).2
    ⟨by
        show (collectPosEventsAux P k (Nat.le_of_succ_le hk) ++ coordPosEvents P ⟨k, hk⟩).length ≤ k + 1
        rw [List.length_append]
        exact Nat.add_le_add ih.1 hc.1,
     fun e he =>
        match mem_append_elim he with
        | Or.inl hl => ih.2 e hl
        | Or.inr hr => hc.2 e hr⟩

/-- **Lemma 2 (`arXiv:2611.21075` general bound):** At most `2n` strictly positive events. -/
theorem lemma2_positive_events_le_2n {n : Nat} (P : CbfProblem n) :
    (collectPosEvents P).length ≤ 2 * n :=
  collectPosEventsAux_le_2k P n (Nat.le_refl n)

/-- **Lemma 2 (`arXiv:2611.21075` admissible bound):** When `u_nom in U`, at most `n` strictly
    positive events exist and all of them are saturation events. -/
theorem lemma2_admissible_events_le_n {n : Nat} (P : CbfProblem n)
    (hadm : InBoxSpec P.uMin P.uMax P.uNom) :
    (collectPosEvents P).length ≤ n ∧
    ∀ e, e ∈ collectPosEvents P → e.kind = EventKind.saturate :=
  collectPosEventsAux_admissible_le_k P hadm n (Nat.le_refl n)

/-- **Lemma 2 Tier-1 Spec Certificate (`FiniteEventsCapSpec`):** Unified `<= 2n` / `<= n` event cap. -/
theorem lemma2_finite_events_cap_spec {n : Nat} (P : CbfProblem n) :
    FiniteEventsCapSpec n (collectPosEvents P).length (isAdmissibleNominal P) := by
  cases hadm : isAdmissibleNominal P with
  | false => exact Or.inl ⟨rfl, lemma2_positive_events_le_2n P⟩
  | true =>
    exact Or.inr ⟨rfl, (lemma2_admissible_events_le_n P (isAdmissibleNominal_sound P hadm)).1⟩

end CbfFilterCert.Proofs
