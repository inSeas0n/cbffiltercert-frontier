/-
  CbfFilterCert.Proofs.BreakpointSweep — Pillar 3 Proofs:
  - Theorem 1 (Eq. 14): Exact KKT global optimality and strict uniqueness for arbitrary `n`.
  - Unconstrained nominal optimality (`phi(0) >= b`).
  - Terminal feasible boundary (`b == M` => unique global minimizer `u* = u_bar`).
  - Full executable soundness, optimality, uniqueness, and `<= 2n`/`<= n` event cap of
    `algo1BreakpointSweep` (Algorithm 1) including coincident breakpoint tie-storms.
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import CbfFilterCert.Spec.BreakpointSweep
import CbfFilterCert.Proofs.PointwiseFeasibility
import CbfFilterCert.Proofs.ScalarDualPath

namespace CbfFilterCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open CbfFilterCert.Spec
open CbfFilterCert.Core

/-! ### 1. Theorem 1 KKT Global Optimality & Strict Uniqueness (Eq. 14) -/

private theorem sub_add_cancel_right_eqv (x y : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.sub x y) y) x := by
  unfold RatQ.sub
  exact RatQ.eqv_trans (add_assoc_eqv x (RatQ.neg y) y)
    (RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl x)
      (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg y) y) (add_neg_self_eqv y)))
      (add_zero_eqv x))

/-- Core KKT excess inequality: if `lamStar >= 0` and `phi(lamStar) == b` (or `lamStar == 0`),
    then for every feasible `v`, `J(u(lamStar)) + quadGap(v, u(lamStar)) <= J(v)`. -/
theorem thm1_kkt_objective_excess {n : Nat} (P : CbfProblem n) (lamStar : RatQ)
    (hlamNN : RatQ.le RatQ.zero lamStar)
    (hComp : ∀ v : Fin n → RatQ, FeasibleCbfSpec P.a P.uMin P.uMax P.b v →
      RatQ.le (RatQ.mul lamStar (dualPhi P lamStar)) (RatQ.mul lamStar (dotRatQ P.a v)))
    (v : Fin n → RatQ) (hv : FeasibleCbfSpec P.a P.uMin P.uMax P.b v) :
    RatQ.le (RatQ.add (quadObj P.w P.uNom (dualVec P lamStar)) (quadGap P v (dualVec P lamStar)))
            (quadObj P.w P.uNom v) := by
  have _ := hlamNN
  have hex := lemma1_dual_lagrangian_excess P lamStar v hv.1
  have hcomp := hComp v hv
  -- Add lamStar * phi(lamStar) <= lamStar * (a^T v) to hex:
  -- (J(u*) - lam*phi(u*) + gap) + lam*phi(u*) <= (J(v) - lam*a^T v) + lam*a^T v
  have hsum := RatQ.add_le_add hex hcomp
  have hlhs : RatQ.eqv
      (RatQ.add (RatQ.add (dualLagrangian P lamStar (dualVec P lamStar))
                          (quadGap P v (dualVec P lamStar)))
                (RatQ.mul lamStar (dualPhi P lamStar)))
      (RatQ.add (quadObj P.w P.uNom (dualVec P lamStar)) (quadGap P v (dualVec P lamStar))) := by
    unfold dualLagrangian
    have s1 := add_assoc_eqv
      (RatQ.sub (quadObj P.w P.uNom (dualVec P lamStar)) (RatQ.mul lamStar (dualPhi P lamStar)))
      (quadGap P v (dualVec P lamStar))
      (RatQ.mul lamStar (dualPhi P lamStar))
    have s2 := add_eqv_congr
      (RatQ.eqv_refl (RatQ.sub (quadObj P.w P.uNom (dualVec P lamStar)) (RatQ.mul lamStar (dualPhi P lamStar))))
      (RatQ.add_comm_eqv (quadGap P v (dualVec P lamStar)) (RatQ.mul lamStar (dualPhi P lamStar)))
    have s3 := RatQ.eqv_symm (add_assoc_eqv
      (RatQ.sub (quadObj P.w P.uNom (dualVec P lamStar)) (RatQ.mul lamStar (dualPhi P lamStar)))
      (RatQ.mul lamStar (dualPhi P lamStar))
      (quadGap P v (dualVec P lamStar)))
    have s4 := add_eqv_congr
      (sub_add_cancel_right_eqv (quadObj P.w P.uNom (dualVec P lamStar)) (RatQ.mul lamStar (dualPhi P lamStar)))
      (RatQ.eqv_refl (quadGap P v (dualVec P lamStar)))
    exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 s4))
  have hrhs : RatQ.eqv
      (RatQ.add (dualLagrangian P lamStar v) (RatQ.mul lamStar (dotRatQ P.a v)))
      (quadObj P.w P.uNom v) := by
    unfold dualLagrangian
    exact sub_add_cancel_right_eqv _ _
  exact le_congr hlhs hrhs hsum

/-- **Theorem 1 (Eq. 14 KKT Optimality & Strict Uniqueness):**
    If `lamStar >= 0` and `phi(lamStar) == b`, then `u* = u(lamStar)` is the unique global
    minimizer of (4) over all feasible `v in U` with `a^T v >= b`. -/
theorem thm1_kkt_global_optimality_and_uniqueness {n : Nat} (P : CbfProblem n)
    (lamStar : RatQ) (hlamNN : RatQ.le RatQ.zero lamStar)
    (hPhiEq : RatQ.eqv (dualPhi P lamStar) P.b) :
    GlobalOptUniqueSpec P.a P.uMin P.uMax P.b (quadObj P.w P.uNom) (dualVec P lamStar) := by
  refine ⟨⟨dualVec_in_box P lamStar, RatQ.le_of_eqv (RatQ.eqv_symm hPhiEq)⟩, ?_⟩
  intro v hv
  have hcomp : ∀ w : Fin n → RatQ, FeasibleCbfSpec P.a P.uMin P.uMax P.b w →
      RatQ.le (RatQ.mul lamStar (dualPhi P lamStar)) (RatQ.mul lamStar (dotRatQ P.a w)) := by
    intro w hw
    have hle : RatQ.le (dualPhi P lamStar) (dotRatQ P.a w) :=
      le_congr (RatQ.eqv_symm hPhiEq) (RatQ.eqv_refl _) hw.2
    exact RatQ.mul_le_mul_of_nonneg_left hle hlamNN
  have hex := thm1_kkt_objective_excess P lamStar hlamNN hcomp v hv
  refine ⟨?_, ?_⟩
  · have hnn := quadGap_nonneg P v (dualVec P lamStar)
    have h0 : RatQ.le (quadObj P.w P.uNom (dualVec P lamStar))
                      (RatQ.add (quadObj P.w P.uNom (dualVec P lamStar))
                                (quadGap P v (dualVec P lamStar))) :=
      le_congr (add_zero_eqv _) (RatQ.eqv_refl _) (RatQ.add_le_add (RatQ.le_refl _) hnn)
    exact RatQ.le_trans h0 hex
  · intro ⟨i0, hne⟩
    have hpos := quadGap_pos_of_ne P v (dualVec P lamStar) i0 hne
    exact RatQ.lt_of_lt_of_le (RatQ.lt_add_of_pos_right _ _ hpos) hex

/-- **Theorem 1 Unconstrained Case (`phi(0) >= b`):** When the box-clipped nominal command
    already satisfies the CBF constraint, `u(0) = clip(u_nom)` is the unique global minimizer. -/
theorem thm1_unconstrained_clip_optimal {n : Nat} (P : CbfProblem n)
    (hFeas0 : RatQ.le P.b (dualPhi P RatQ.zero)) :
    GlobalOptUniqueSpec P.a P.uMin P.uMax P.b (quadObj P.w P.uNom) (dualVec P RatQ.zero) := by
  refine ⟨⟨dualVec_in_box P RatQ.zero, hFeas0⟩, ?_⟩
  intro v hv
  have hcomp : ∀ w : Fin n → RatQ, FeasibleCbfSpec P.a P.uMin P.uMax P.b w →
      RatQ.le (RatQ.mul RatQ.zero (dualPhi P RatQ.zero)) (RatQ.mul RatQ.zero (dotRatQ P.a w)) :=
    fun w _ => RatQ.le_of_eqv (RatQ.eqv_trans (zero_mul_eqv _) (RatQ.eqv_symm (zero_mul_eqv _)))
  have hex := thm1_kkt_objective_excess P RatQ.zero (RatQ.le_refl RatQ.zero) hcomp v hv
  refine ⟨?_, ?_⟩
  · have hnn := quadGap_nonneg P v (dualVec P RatQ.zero)
    have h0 : RatQ.le (quadObj P.w P.uNom (dualVec P RatQ.zero))
                      (RatQ.add (quadObj P.w P.uNom (dualVec P RatQ.zero))
                                (quadGap P v (dualVec P RatQ.zero))) :=
      le_congr (add_zero_eqv _) (RatQ.eqv_refl _) (RatQ.add_le_add (RatQ.le_refl _) hnn)
    exact RatQ.le_trans h0 hex
  · intro ⟨i0, hne⟩
    have hpos := quadGap_pos_of_ne P v (dualVec P RatQ.zero) i0 hne
    exact RatQ.lt_of_lt_of_le (RatQ.lt_add_of_pos_right _ _ hpos) hex

/-! ### 2. Theorem 1 Terminal Feasible Boundary (`b == M`) -/

/-- At the terminal boundary `b == M`, every feasible command must match `u_bar_i` on every
    coordinate with `a_i != 0`. -/
theorem thm1_terminal_boundary_forces_aligned {n : Nat} (P : CbfProblem n)
    (hbM : RatQ.eqv P.b (maxAuthority P))
    (v : Fin n → RatQ) (hv : FeasibleCbfSpec P.a P.uMin P.uMax P.b v)
    (i : Fin n) (ha : ¬ RatQ.eqv (P.a i) RatQ.zero) :
    RatQ.eqv (v i) (alignedVec P i) := by
  -- If v i != u_bar i, then a_i * v_i < max(a_i uMin_i, a_i uMax_i), so a^T v < M == b!
  cases hdec : RatQ.beqRat (v i) (alignedVec P i) with
  | true => exact (beqRat_true_iff _ _).mp hdec
  | false =>
    have hne : ¬ RatQ.eqv (v i) (alignedVec P i) := (beqRat_false_iff _ _).mp hdec
    have hstrict_i : RatQ.lt (RatQ.mul (P.a i) (v i))
        (cbfMax (RatQ.mul (P.a i) (P.uMin i)) (RatQ.mul (P.a i) (P.uMax i))) := by
      have hbar_eq := prop1_aligned_coord_eqv_max P i
      refine lt_congr (RatQ.eqv_refl _) hbar_eq ?_
      unfold alignedVec alignedBoundCoord at hne ⊢
      cases hs : ratSign (P.a i) with
      | zero => exact False.elim (ha ((ratSign_zero_iff (P.a i)).mp hs))
      | pos =>
        rw [hs] at hne
        have hapos := (ratSign_pos_iff (P.a i)).mp hs
        have hlt : RatQ.lt (v i) (P.uMax i) := lt_of_le_and_ne (hv.1 i).2 hne
        exact mul_lt_mul_of_pos_left hlt hapos
      | neg =>
        rw [hs] at hne
        have haneg := (ratSign_neg_iff (P.a i)).mp hs
        have hlt : RatQ.lt (P.uMin i) (v i) :=
          lt_of_le_and_ne (hv.1 i).1 (fun h => hne (RatQ.eqv_symm h))
        exact mul_lt_mul_of_neg_left hlt haneg
    have hltM : RatQ.lt (dotRatQ P.a v) (maxAuthority P) :=
      sumFinRatQ_lt_sum (fun j => prop1_coord_le_max P v hv.1 j) i hstrict_i
    have hltb : RatQ.lt (dotRatQ P.a v) P.b :=
      lt_congr (RatQ.eqv_refl _) (RatQ.eqv_symm hbM) hltM
    exact False.elim (not_le_of_lt hltb hv.2)

/-- **Theorem 1 Terminal Boundary (`b == M`):** The aligned maximizer `u_bar` is the unique
    global minimizer of (4) at `b == M` (covering both `a_i != 0` and `a_i == 0` coordinates). -/
theorem thm1_terminal_boundary_b_eq_M_unique {n : Nat} (P : CbfProblem n)
    (hbM : RatQ.eqv P.b (maxAuthority P)) :
    GlobalOptUniqueSpec P.a P.uMin P.uMax P.b (quadObj P.w P.uNom) (alignedVec P) := by
  have hfeasBar : FeasibleCbfSpec P.a P.uMin P.uMax P.b (alignedVec P) :=
    ⟨prop1_aligned_in_box P,
     le_congr (RatQ.eqv_refl P.b) (RatQ.eqv_symm (prop1_aligned_dot_eqv_M P)) (RatQ.le_of_eqv hbM)⟩
  refine ⟨hfeasBar, ?_⟩
  intro v hv
  -- Coordinate-wise: for a_i != 0, v_i == u_bar_i so term_i(v) == term_i(u_bar) + 0;
  -- for a_i == 0, u_bar_i = clip(uNom_i) = dualCoord P 0 i so term_i(v) >= term_i(u_bar) + (1/2)w_i(v_i - u_bar_i)^2!
  have hcoord : ∀ i : Fin n,
      RatQ.le
        (RatQ.add (RatQ.mul halfQ (RatQ.mul (P.w i) (RatQ.sq (RatQ.sub (alignedVec P i) (P.uNom i)))))
                  (RatQ.mul halfQ (RatQ.mul (P.w i) (RatQ.sq (RatQ.sub (v i) (alignedVec P i))))))
        (RatQ.mul halfQ (RatQ.mul (P.w i) (RatQ.sq (RatQ.sub (v i) (P.uNom i))))) := by
    intro i
    cases hs : ratSign (P.a i) with
    | pos | neg =>
      have hanz : ¬ RatQ.eqv (P.a i) RatQ.zero := by
        intro hz
        have hsz := (ratSign_zero_iff (P.a i)).mpr hz
        rw [hs] at hsz; cases hsz
      have hveq := thm1_terminal_boundary_forces_aligned P hbM v hv i hanz
      have hsub0 : RatQ.eqv (RatQ.sub (v i) (alignedVec P i)) RatQ.zero :=
        (sub_eqv_zero_iff _ _).mpr hveq
      have hsq0 : RatQ.eqv (RatQ.sq (RatQ.sub (v i) (alignedVec P i))) RatQ.zero :=
        RatQ.eqv_trans (sq_eqv_congr hsub0) (mul_zero_eqv RatQ.zero)
      have hgap0 : RatQ.eqv
          (RatQ.mul halfQ (RatQ.mul (P.w i) (RatQ.sq (RatQ.sub (v i) (alignedVec P i)))))
          RatQ.zero :=
        RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl halfQ)
          (RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl (P.w i)) hsq0) (mul_zero_eqv _)))
          (mul_zero_eqv halfQ)
      have hsame := mul_eqv_congr (RatQ.eqv_refl halfQ)
        (mul_eqv_congr (RatQ.eqv_refl (P.w i))
          (sq_eqv_congr (sub_eqv_congr (RatQ.eqv_symm hveq) (RatQ.eqv_refl (P.uNom i)))))
      exact RatQ.le_of_eqv (RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) hgap0)
        (RatQ.eqv_trans (add_zero_eqv _) hsame))
    | zero =>
      -- u_bar_i = clip(uNom_i) = dualCoord P 0 i
      have hbar_clip : alignedVec P i = cbfClip (P.uNom i) (P.uMin i) (P.uMax i) := by
        unfold alignedVec alignedBoundCoord; rw [hs]
      rw [hbar_clip]
      -- Use 1D variational inequality directly:
      -- (v - uNom)^2 - (u - uNom)^2 == (v - u)^2 + 2*(u - uNom)*(v - u)
      have hvar := cbfClip_variational_nonneg (P.uNom i) (P.uMin i) (P.uMax i) (v i)
        (le_of_lt (P.box_valid i)) (hv.1 i).1 (hv.1 i).2
      have h1d : RatQ.le
          (RatQ.add (RatQ.mul halfQ (RatQ.mul (P.w i)
                      (RatQ.sq (RatQ.sub (cbfClip (P.uNom i) (P.uMin i) (P.uMax i)) (P.uNom i)))))
                    (RatQ.mul halfQ (RatQ.mul (P.w i)
                      (RatQ.sq (RatQ.sub (v i) (cbfClip (P.uNom i) (P.uMin i) (P.uMax i)))))))
          (RatQ.mul halfQ (RatQ.mul (P.w i) (RatQ.sq (RatQ.sub (v i) (P.uNom i))))) := by
        -- Build 1-coordinate problem or directly apply lemma1_dual_lagrangian_excess at n=1, lam=0!
        let P1 : CbfProblem 1 := {
          a := fun _ => RatQ.zero,
          b := RatQ.zero,
          uMin := fun _ => P.uMin i,
          uMax := fun _ => P.uMax i,
          uNom := fun _ => P.uNom i,
          w := fun _ => P.w i,
          box_valid := fun _ => P.box_valid i,
          w_pos := fun _ => P.w_pos i
        }
        have hv1 : InBoxSpec P1.uMin P1.uMax (fun _ => v i) := fun _ => hv.1 i
        have hex1 := lemma1_dual_lagrangian_excess P1 RatQ.zero (fun _ => v i) hv1
        have hu0 : RatQ.eqv (dualCoord P1 RatQ.zero ⟨0, Nat.zero_lt_one⟩)
                            (cbfClip (P.uNom i) (P.uMin i) (P.uMax i)) :=
          dualCoord_zero_eqv_clip P1 ⟨0, Nat.zero_lt_one⟩
        have hzero_term : ∀ (q : RatQ) (u1 : Fin 1 → RatQ),
            RatQ.eqv (RatQ.sub q (RatQ.mul RatQ.zero (dotRatQ P1.a u1))) q := by
          intro q u1
          unfold RatQ.sub
          have hzm : RatQ.eqv (RatQ.neg (RatQ.mul RatQ.zero (dotRatQ P1.a u1))) RatQ.zero :=
            RatQ.eqv_trans (neg_eqv_congr (zero_mul_eqv (dotRatQ P1.a u1)))
              (by show (-0 : Int) * 1 = 0 * 1; rfl)
          exact RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl q) hzm) (add_zero_eqv q)
        have hsum1 : ∀ f : Fin 1 → RatQ, RatQ.eqv (sumFinRatQ f) (f ⟨0, Nat.zero_lt_one⟩) :=
          fun f => zero_add_eqv (f ⟨0, Nat.zero_lt_one⟩)
        have hl1 : RatQ.eqv (dualLagrangian P1 RatQ.zero (dualVec P1 RatQ.zero))
            (RatQ.mul halfQ (RatQ.mul (P.w i)
              (RatQ.sq (RatQ.sub (cbfClip (P.uNom i) (P.uMin i) (P.uMax i)) (P.uNom i))))) := by
          unfold dualLagrangian quadObj
          have t1 : RatQ.eqv (RatQ.sub _ (RatQ.mul RatQ.zero (dotRatQ P1.a (dualVec P1 RatQ.zero))))
                             (RatQ.mul halfQ (sumFinRatQ (fun j =>
                               RatQ.mul (P1.w j) (RatQ.sq (RatQ.sub (dualVec P1 RatQ.zero j) (P1.uNom j)))))) :=
            hzero_term _ (dualVec P1 RatQ.zero)
          have t2 := mul_eqv_congr (RatQ.eqv_refl halfQ)
            (hsum1 (fun j => RatQ.mul (P1.w j) (RatQ.sq (RatQ.sub (dualVec P1 RatQ.zero j) (P1.uNom j)))))
          have t3 := mul_eqv_congr (RatQ.eqv_refl halfQ)
            (mul_eqv_congr (RatQ.eqv_refl (P.w i))
              (sq_eqv_congr (sub_eqv_congr hu0 (RatQ.eqv_refl (P.uNom i)))))
          exact RatQ.eqv_trans t1 (RatQ.eqv_trans t2 t3)
        have hl2 : RatQ.eqv (quadGap P1 (fun _ => v i) (dualVec P1 RatQ.zero))
            (RatQ.mul halfQ (RatQ.mul (P.w i)
              (RatQ.sq (RatQ.sub (v i) (cbfClip (P.uNom i) (P.uMin i) (P.uMax i)))))) := by
          unfold quadGap
          have t2 := mul_eqv_congr (RatQ.eqv_refl halfQ)
            (hsum1 (fun j => RatQ.mul (P1.w j) (RatQ.sq (RatQ.sub (v i) (dualVec P1 RatQ.zero j)))))
          have t3 := mul_eqv_congr (RatQ.eqv_refl halfQ)
            (mul_eqv_congr (RatQ.eqv_refl (P.w i))
              (sq_eqv_congr (sub_eqv_congr (RatQ.eqv_refl (v i)) hu0)))
          exact RatQ.eqv_trans t2 t3
        have hr1 : RatQ.eqv (dualLagrangian P1 RatQ.zero (fun _ => v i))
            (RatQ.mul halfQ (RatQ.mul (P.w i) (RatQ.sq (RatQ.sub (v i) (P.uNom i))))) := by
          unfold dualLagrangian quadObj
          have t1 : RatQ.eqv (RatQ.sub _ (RatQ.mul RatQ.zero (dotRatQ P1.a (fun _ => v i))))
                             (RatQ.mul halfQ (sumFinRatQ (fun j =>
                               RatQ.mul (P1.w j) (RatQ.sq (RatQ.sub (v i) (P1.uNom j)))))) :=
            hzero_term _ (fun _ => v i)
          exact RatQ.eqv_trans t1 (mul_eqv_congr (RatQ.eqv_refl halfQ)
            (hsum1 (fun j => RatQ.mul (P1.w j) (RatQ.sq (RatQ.sub (v i) (P1.uNom j))))))
        exact le_congr (add_eqv_congr hl1 hl2) hr1 hex1
      exact h1d
  -- Sum hcoord over all i : Fin n
  have hsum := sumFinRatQ_le_sum hcoord
  have hlhs_eq : RatQ.eqv
      (sumFinRatQ (fun i =>
        RatQ.add (RatQ.mul halfQ (RatQ.mul (P.w i) (RatQ.sq (RatQ.sub (alignedVec P i) (P.uNom i)))))
                 (RatQ.mul halfQ (RatQ.mul (P.w i) (RatQ.sq (RatQ.sub (v i) (alignedVec P i)))))))
      (RatQ.add (quadObj P.w P.uNom (alignedVec P)) (quadGap P v (alignedVec P))) := by
    unfold quadObj quadGap
    exact RatQ.eqv_trans (sumFinRatQ_add _ _)
      (add_eqv_congr (sumFinRatQ_mul_left halfQ _) (sumFinRatQ_mul_left halfQ _))
  have hrhs_eq : RatQ.eqv
      (sumFinRatQ (fun i => RatQ.mul halfQ (RatQ.mul (P.w i) (RatQ.sq (RatQ.sub (v i) (P.uNom i))))))
      (quadObj P.w P.uNom v) := sumFinRatQ_mul_left halfQ _
  have hex := le_congr hlhs_eq hrhs_eq hsum
  refine ⟨?_, ?_⟩
  · have hnn := quadGap_nonneg P v (alignedVec P)
    have h0 : RatQ.le (quadObj P.w P.uNom (alignedVec P))
                      (RatQ.add (quadObj P.w P.uNom (alignedVec P)) (quadGap P v (alignedVec P))) :=
      le_congr (add_zero_eqv _) (RatQ.eqv_refl _) (RatQ.add_le_add (RatQ.le_refl _) hnn)
    exact RatQ.le_trans h0 hex
  · intro ⟨i0, hne⟩
    have hpos := quadGap_pos_of_ne P v (alignedVec P) i0 hne
    exact RatQ.lt_of_lt_of_le (RatQ.lt_add_of_pos_right _ _ hpos) hex

/-! ### 3. Sorting, Deduplication & Executable Algorithm 1 Soundness -/

private theorem insertUniqueSorted_mem_elim (x y : RatQ) :
    ∀ (xs : List RatQ), y ∈ insertUniqueSorted x xs → y = x ∨ y ∈ xs
  | [], h => by
    cases h with
    | head => exact Or.inl rfl
    | tail _ ht => cases ht
  | z :: zs, h => by
    unfold insertUniqueSorted at h
    cases hlt : RatQ.bltRat x z with
    | true =>
      rw [hlt] at h
      cases h with
      | head => exact Or.inl rfl
      | tail _ ht => exact Or.inr ht
    | false =>
      rw [hlt] at h
      cases heq : RatQ.beqRat x z with
      | true =>
        rw [heq] at h
        exact Or.inr h
      | false =>
        rw [heq] at h
        cases h with
        | head => exact Or.inr (List.Mem.head zs)
        | tail _ ht =>
          cases insertUniqueSorted_mem_elim x y zs ht with
          | inl h1 => exact Or.inl h1
          | inr h2 => exact Or.inr (List.Mem.tail z h2)

private theorem insertUniqueSorted_mem_self (x : RatQ) :
    ∀ (xs : List RatQ), ∃ t, t ∈ insertUniqueSorted x xs ∧ RatQ.eqv t x
  | [] => ⟨x, List.Mem.head [], RatQ.eqv_refl x⟩
  | z :: zs => by
    cases hlt : RatQ.bltRat x z with
    | true =>
      refine ⟨x, ?_, RatQ.eqv_refl x⟩
      show x ∈ match RatQ.bltRat x z with | true => x :: z :: zs | false => _
      rw [hlt]
      exact List.Mem.head (z :: zs)
    | false =>
      cases heq : RatQ.beqRat x z with
      | true =>
        refine ⟨z, ?_, RatQ.eqv_symm ((beqRat_true_iff x z).mp heq)⟩
        show z ∈ match RatQ.bltRat x z with
          | true => x :: z :: zs
          | false => match RatQ.beqRat x z with | true => z :: zs | false => z :: insertUniqueSorted x zs
        rw [hlt, heq]
        exact List.Mem.head zs
      | false =>
        have ⟨t, htmem, hteqv⟩ := insertUniqueSorted_mem_self x zs
        refine ⟨t, ?_, hteqv⟩
        show t ∈ match RatQ.bltRat x z with
          | true => x :: z :: zs
          | false => match RatQ.beqRat x z with | true => z :: zs | false => z :: insertUniqueSorted x zs
        rw [hlt, heq]
        exact List.Mem.tail z htmem

private theorem insertUniqueSorted_mem_old (x y : RatQ) :
    ∀ (xs : List RatQ), y ∈ xs → y ∈ insertUniqueSorted x xs
  | [], h => by cases h
  | z :: zs, h => by
    unfold insertUniqueSorted
    cases hlt : RatQ.bltRat x z with
    | true => exact List.Mem.tail x h
    | false =>
      cases heq : RatQ.beqRat x z with
      | true => exact h
      | false =>
        cases h with
        | head => exact List.Mem.head _
        | tail _ ht => exact List.Mem.tail z (insertUniqueSorted_mem_old x y zs ht)

private theorem insertUniqueSorted_strictlyIncreasing (x : RatQ) :
    ∀ (xs : List RatQ), StrictlyIncreasing xs → StrictlyIncreasing (insertUniqueSorted x xs)
  | [], _ => ⟨(fun _ h => by cases h), trivial⟩
  | z :: zs, ⟨hhead, htail⟩ => by
    unfold insertUniqueSorted
    cases hlt : RatQ.bltRat x z with
    | true =>
      have hxz : RatQ.lt x z := (bltRat_true_iff x z).mp hlt
      refine ⟨?_, ⟨hhead, htail⟩⟩
      intro y hy
      cases hy with
      | head => exact hxz
      | tail _ hmem => exact lt_trans hxz (hhead y hmem)
    | false =>
      have hzx : RatQ.le z x := (bltRat_false_iff x z).mp hlt
      cases heq : RatQ.beqRat x z with
      | true => exact ⟨hhead, htail⟩
      | false =>
        have hzx_lt : RatQ.lt z x :=
          lt_of_le_and_ne hzx (fun h => (beqRat_false_iff x z).mp heq (RatQ.eqv_symm h))
        refine ⟨?_, insertUniqueSorted_strictlyIncreasing x zs htail⟩
        intro y hy
        cases insertUniqueSorted_mem_elim x y zs hy with
        | inl hyx => rw [hyx]; exact hzx_lt
        | inr hyzs => exact hhead y hyzs

private theorem sortUniqueTimes_strictlyIncreasing (evs : List BreakpointEvent) :
    StrictlyIncreasing (sortUniqueTimes evs) := by
  induction evs with
  | nil => trivial
  | cons e es ih => exact insertUniqueSorted_strictlyIncreasing e.t (sortUniqueTimes es) ih

private theorem sortUniqueTimes_complete (evs : List BreakpointEvent) :
    ∀ e, e ∈ evs → ∃ t, t ∈ sortUniqueTimes evs ∧ RatQ.eqv t e.t := by
  induction evs with
  | nil => intro _ h; cases h
  | cons hd tl ih =>
    intro e he
    cases he with
    | head => exact insertUniqueSorted_mem_self hd.t (sortUniqueTimes tl)
    | tail _ htl =>
      have ⟨t, htmem, hteqv⟩ := ih e htl
      exact ⟨t, insertUniqueSorted_mem_old hd.t t (sortUniqueTimes tl) htmem, hteqv⟩

private theorem sortUniqueTimes_pos (evs : List BreakpointEvent)
    (hpos : ∀ e, e ∈ evs → RatQ.lt RatQ.zero e.t) :
    ∀ t, t ∈ sortUniqueTimes evs → RatQ.lt RatQ.zero t := by
  induction evs with
  | nil => intro _ h; cases h
  | cons hd tl ih =>
    intro t ht
    cases insertUniqueSorted_mem_elim hd.t t (sortUniqueTimes tl) ht with
    | inl hthd => rw [hthd]; exact hpos hd (List.Mem.head tl)
    | inr httl => exact ih (fun e he => hpos e (List.Mem.tail hd he)) t httl

private theorem cbf_mem_append_left {α : Type u} {x : α} :
    ∀ (xs ys : List α), x ∈ xs → x ∈ xs ++ ys
  | [], _, h => by cases h
  | a :: as, ys, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ ht => exact List.Mem.tail a (cbf_mem_append_left as ys ht)

private theorem cbf_mem_append_right {α : Type u} {x : α} :
    ∀ (xs ys : List α), x ∈ ys → x ∈ xs ++ ys
  | [], _, h => h
  | a :: as, ys, h => List.Mem.tail a (cbf_mem_append_right as ys h)

private theorem mem_append_elim_bp {α : Type u} {x : α} :
    ∀ {xs ys : List α}, x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys
  | [], _, h => Or.inr h
  | a :: as, ys, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head as)
    | tail _ htl =>
      cases mem_append_elim_bp htl with
      | inl hl => exact Or.inl (List.Mem.tail a hl)
      | inr hr => exact Or.inr hr

private theorem coordPosEvents_all_pos {n : Nat} (P : CbfProblem n) (i : Fin n) :
    ∀ e, e ∈ coordPosEvents P i → RatQ.lt RatQ.zero e.t := by
  intro e he
  unfold coordPosEvents at he
  cases hs : ratSign (P.a i) with
  | zero => rw [hs] at he; cases he
  | pos | neg =>
    rw [hs] at he
    cases mem_append_elim_bp he with
    | inl hrel =>
      cases hdec : RatQ.bltRat RatQ.zero (lamRel P i) with
      | false => rw [hdec] at hrel; cases hrel
      | true =>
        rw [hdec] at hrel
        cases hrel with
        | head => exact (bltRat_true_iff _ _).mp hdec
        | tail _ ht => cases ht
    | inr hsat =>
      cases hdec : RatQ.bltRat RatQ.zero (lamSat P i) with
      | false => rw [hdec] at hsat; cases hsat
      | true =>
        rw [hdec] at hsat
        cases hsat with
        | head => exact (bltRat_true_iff _ _).mp hdec
        | tail _ ht => cases ht

private theorem collectPosEventsAux_all_pos {n : Nat} (P : CbfProblem n) :
    ∀ (k : Nat) (hk : k ≤ n) (e : BreakpointEvent),
      e ∈ collectPosEventsAux P k hk → RatQ.lt RatQ.zero e.t
  | 0, _, _, h => by cases h
  | k + 1, hk, e, h => by
    unfold collectPosEventsAux at h
    cases mem_append_elim_bp h with
    | inl hl => exact collectPosEventsAux_all_pos P k (Nat.le_of_succ_le hk) e hl
    | inr hr => exact coordPosEvents_all_pos P ⟨k, hk⟩ e hr

private theorem collectPosEventsAux_has_coord {n : Nat} (P : CbfProblem n) :
    ∀ (k : Nat) (hk : k ≤ n) (j : Nat) (hj : j < k) (e : BreakpointEvent),
      e ∈ coordPosEvents P ⟨j, Nat.lt_of_lt_of_le hj hk⟩ →
      e ∈ collectPosEventsAux P k hk
  | 0, _, _, hj, _, _ => False.elim (Nat.not_lt_zero _ hj)
  | k + 1, hk, j, hj, e, he => by
    unfold collectPosEventsAux
    cases hjk : Nat.decEq j k with
    | isTrue heq =>
      subst heq
      exact cbf_mem_append_right _ _ he
    | isFalse hne =>
      have hjlt : j < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hne
      exact cbf_mem_append_left _ _
        (collectPosEventsAux_has_coord P k (Nat.le_of_succ_le hk) j hjlt e he)

private theorem coordPosEvents_contains_pos_rel {n : Nat} (P : CbfProblem n) (i : Fin n)
    (ha : ¬ RatQ.eqv (P.a i) RatQ.zero) (hpos : RatQ.lt RatQ.zero (lamRel P i)) :
    ∃ e, e ∈ coordPosEvents P i ∧ e.t = lamRel P i := by
  unfold coordPosEvents
  cases hs : ratSign (P.a i) with
  | zero => exact False.elim (ha ((ratSign_zero_iff (P.a i)).mp hs))
  | pos | neg =>
    rw [(bltRat_true_iff _ _).mpr hpos]
    exact ⟨{ t := lamRel P i, kind := EventKind.release,
             slopeDelta := coordSlope P i, coord := i.val },
           cbf_mem_append_left _ _ (List.Mem.head []), rfl⟩

private theorem coordPosEvents_contains_pos_sat {n : Nat} (P : CbfProblem n) (i : Fin n)
    (ha : ¬ RatQ.eqv (P.a i) RatQ.zero) (hpos : RatQ.lt RatQ.zero (lamSat P i)) :
    ∃ e, e ∈ coordPosEvents P i ∧ e.t = lamSat P i := by
  unfold coordPosEvents
  cases hs : ratSign (P.a i) with
  | zero => exact False.elim (ha ((ratSign_zero_iff (P.a i)).mp hs))
  | pos | neg =>
    rw [(bltRat_true_iff _ _).mpr hpos]
    exact ⟨{ t := lamSat P i, kind := EventKind.saturate,
             slopeDelta := coordSlope P i, coord := i.val },
           cbf_mem_append_right _ _ (List.Mem.head []), rfl⟩

private theorem rightDeriv_nonneg {n : Nat} (P : CbfProblem n) (lam : RatQ) :
    RatQ.le RatQ.zero (rightDeriv P lam) := by
  unfold rightDeriv
  apply sumFinRatQ_nonneg
  intro i
  cases isActiveAt P lam i with
  | false => exact RatQ.le_refl RatQ.zero
  | true =>
    unfold coordSlope
    have hdiv := RatQ.eqv_symm (divRaw_eqv_divPos (RatQ.sq (P.a i)) (P.w i) (P.w_pos i))
    exact le_congr (RatQ.eqv_refl RatQ.zero) (RatQ.eqv_symm hdiv)
      (divRaw_nonneg_of_nonneg_pos (RatQ.ratq_sq_nonneg (P.a i)) (P.w_pos i))

/-- Sweep invariant completeness: every breakpoint strictly above `lam` appears (up to `eqv`) in `ts`. -/
private def BreakpointsCompleteAbove {n : Nat} (P : CbfProblem n) (lam : RatQ)
    (ts : List RatQ) : Prop :=
  ∀ i : Fin n, ¬ RatQ.eqv (P.a i) RatQ.zero →
    (RatQ.lt lam (lamRel P i) → ∃ t, t ∈ ts ∧ RatQ.eqv t (lamRel P i)) ∧
    (RatQ.lt lam (lamSat P i) → ∃ t, t ∈ ts ∧ RatQ.eqv t (lamSat P i))

private theorem sweepLoop_sound {n : Nat} (P : CbfProblem n)
    (hbM : RatQ.le P.b (maxAuthority P)) :
    ∀ (ts : List RatQ) (lam phi s : RatQ),
      RatQ.le RatQ.zero lam →
      RatQ.eqv phi (dualPhi P lam) →
      RatQ.lt phi P.b →
      RatQ.eqv s (rightDeriv P lam) →
      StrictlyIncreasing ts →
      (∀ t, t ∈ ts → RatQ.lt lam t) →
      BreakpointsCompleteAbove P lam ts →
      GlobalOptUniqueSpec P.a P.uMin P.uMax P.b (quadObj P.w P.uNom)
        (sweepLoop P lam phi s ts).1
  | [], lam, phi, _, _, hphi, hphi_lt, _, _, _, hcomp => by
    -- Every coordinate with a_i != 0 has lamSat_i <= lam, so dualPhi P lam == M!
    have hphi_eq_M : RatQ.eqv (dualPhi P lam) (maxAuthority P) := by
      have hdot : RatQ.eqv (dualPhi P lam) (dotRatQ P.a (alignedVec P)) := by
        apply sumFinRatQ_eqv_congr
        intro i
        cases hs : ratSign (P.a i) with
        | zero =>
          have haz := (ratSign_zero_iff (P.a i)).mp hs
          exact RatQ.eqv_trans (RatQ.eqv_trans (mul_eqv_congr haz (RatQ.eqv_refl _)) (zero_mul_eqv _))
            (RatQ.eqv_symm (RatQ.eqv_trans (mul_eqv_congr haz (RatQ.eqv_refl _)) (zero_mul_eqv _)))
        | pos | neg =>
          have hanz : ¬ RatQ.eqv (P.a i) RatQ.zero := by
            intro hz
            have hsz := (ratSign_zero_iff (P.a i)).mpr hz
            rw [hs] at hsz; cases hsz
          have hsat_le : RatQ.le (lamSat P i) lam := by
            cases hd : RatQ.bltRat lam (lamSat P i) with
            | false => exact (bltRat_false_iff _ _).mp hd
            | true =>
              have ⟨t, htmem, _⟩ := (hcomp i hanz).2 ((bltRat_true_iff _ _).mp hd)
              cases htmem
          exact mul_eqv_congr (RatQ.eqv_refl (P.a i)) (eq11_dualCoord_above_sat P lam i hanz hsat_le)
      exact RatQ.eqv_trans hdot (prop1_aligned_dot_eqv_M P)
    have hM_lt_b : RatQ.lt (maxAuthority P) P.b :=
      lt_congr (RatQ.eqv_trans hphi hphi_eq_M) (RatQ.eqv_refl P.b) hphi_lt
    exact False.elim (not_le_of_lt hM_lt_b hbM)
  | t :: rest, lam, phi, s, hlamNN, hphi, hphi_lt, hs_eq, ⟨ht_head, hrest_inc⟩, hgt_lam, hcomp => by
    have hlam_lt_t : RatQ.lt lam t := hgt_lam t (List.Mem.head rest)
    have hlam_le_t : RatQ.le lam t := le_of_lt hlam_lt_t
    -- Prove NoBreakpointInOpenInterval P lam t
    have hNoBP : NoBreakpointInOpenInterval P lam t := by
      intro i hanz
      constructor
      · intro ⟨h1, h2⟩
        have ⟨t', ht'mem, ht'eq⟩ := (hcomp i hanz).1 h1
        cases ht'mem with
        | head => exact lt_irrefl t (lt_congr (RatQ.eqv_symm ht'eq) (RatQ.eqv_refl t) h2)
        | tail _ hmr =>
          have htt' := ht_head t' hmr
          exact not_lt_of_le (le_of_lt (lt_congr (RatQ.eqv_symm ht'eq) (RatQ.eqv_refl t) h2)) htt'
      · intro ⟨h1, h2⟩
        have ⟨t', ht'mem, ht'eq⟩ := (hcomp i hanz).2 h1
        cases ht'mem with
        | head => exact lt_irrefl t (lt_congr (RatQ.eqv_symm ht'eq) (RatQ.eqv_refl t) h2)
        | tail _ hmr =>
          have htt' := ht_head t' hmr
          exact not_lt_of_le (le_of_lt (lt_congr (RatQ.eqv_symm ht'eq) (RatQ.eqv_refl t) h2)) htt'
    -- Evaluate phiNext == dualPhi P t
    let phiNext := RatQ.add phi (RatQ.mul s (RatQ.sub t lam))
    have hphiNext_eq : RatQ.eqv phiNext (dualPhi P t) := by
      have haff := lemma1_phi_affine_on_breakpoint_free_interval P lam t t hlam_le_t hNoBP
        hlam_le_t (RatQ.le_refl t)
      have hsub := add_eqv_congr hphi (mul_eqv_congr hs_eq (RatQ.eqv_refl (RatQ.sub t lam)))
      exact RatQ.eqv_trans hsub (RatQ.eqv_symm haff)
    unfold sweepLoop
    dsimp only
    cases hbranch : RatQ.bltRat RatQ.zero s && RatQ.bleRat P.b (RatQ.add phi (RatQ.mul s (RatQ.sub t lam))) with
    | true =>
      have hs_pos : RatQ.lt RatQ.zero s := (bltRat_true_iff _ _).mp (CertComb.bool_and_left hbranch)
      have hb_le_next : RatQ.le P.b phiNext :=
        (bleRat_true_iff _ _).mp (CertComb.bool_and_right hbranch)
      have hs_nz : ¬ RatQ.eqv s RatQ.zero := fun hz =>
        lt_irrefl RatQ.zero (lt_congr (RatQ.eqv_refl _) hz hs_pos)
      let delta := divRaw (RatQ.sub P.b phi) s
      let lamStar := RatQ.add lam delta
      have hdelta_pos : RatQ.lt RatQ.zero delta :=
        divRaw_pos_of_pos_pos ((sub_pos_iff P.b phi).mpr hphi_lt) hs_pos
      have hlam_le_star : RatQ.le lam lamStar :=
        le_of_lt (RatQ.lt_add_of_pos_right lam delta hdelta_pos)
      have hstar_nn : RatQ.le RatQ.zero lamStar := RatQ.le_trans hlamNN hlam_le_star
      -- Show lamStar <= t, i.e., delta <= t - lam, i.e., b - phi <= s * (t - lam)
      have hstar_le_t : RatQ.le lamStar t := by
        have hsub_le : RatQ.le (RatQ.sub P.b phi) (RatQ.mul s (RatQ.sub t lam)) := by
          have h1 : RatQ.le (RatQ.add phi (RatQ.sub P.b phi))
                            (RatQ.add phi (RatQ.mul s (RatQ.sub t lam))) :=
            le_congr (RatQ.eqv_symm (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (sub_add_cancel_right_eqv P.b phi)))
              (RatQ.eqv_refl _) hb_le_next
          exact add_le_add_left_iff.mp h1
        have hd_le : RatQ.le delta (RatQ.sub t lam) :=
          (divRaw_le_iff_of_pos hs_pos).mpr
            (le_congr (RatQ.eqv_refl _) (RatQ.mul_comm_eqv _ _) hsub_le)
        have hadd := RatQ.add_le_add (RatQ.le_refl lam) hd_le
        exact le_congr (RatQ.eqv_refl lamStar)
          (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (sub_add_cancel_right_eqv t lam)) hadd
      -- Show dualPhi P lamStar == P.b
      have hphiStar_eq : RatQ.eqv (dualPhi P lamStar) P.b := by
        have haff := lemma1_phi_affine_on_breakpoint_free_interval P lam t lamStar hlam_le_t
          hNoBP hlam_le_star hstar_le_t
        have hsub_lam : RatQ.eqv (RatQ.sub lamStar lam) delta := by
          unfold RatQ.sub
          have s1 := add_assoc_eqv lam delta (RatQ.neg lam)
          have s2 := add_eqv_congr (RatQ.eqv_refl lam) (RatQ.add_comm_eqv delta (RatQ.neg lam))
          have s3 := RatQ.eqv_symm (add_assoc_eqv lam (RatQ.neg lam) delta)
          have s4 := add_eqv_congr (add_neg_self_eqv lam) (RatQ.eqv_refl delta)
          exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3
            (RatQ.eqv_trans s4 (zero_add_eqv delta))))
        have hmul_cancel : RatQ.eqv (RatQ.mul (rightDeriv P lam) (RatQ.sub lamStar lam))
                                    (RatQ.sub P.b phi) :=
          RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_symm hs_eq) hsub_lam)
            (mul_divRaw_cancel (RatQ.sub P.b phi) s hs_nz)
        have hsum_eq : RatQ.eqv
            (RatQ.add (dualPhi P lam) (RatQ.mul (rightDeriv P lam) (RatQ.sub lamStar lam)))
            P.b :=
          RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_symm hphi) hmul_cancel)
            (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (sub_add_cancel_right_eqv P.b phi))
        exact RatQ.eqv_trans haff hsum_eq
      exact thm1_kkt_global_optimality_and_uniqueness P lamStar hstar_nn hphiStar_eq
    | false =>
      -- Show phiNext < P.b
      have hnext_lt : RatQ.lt phiNext P.b := by
        cases hs_dec : RatQ.bltRat RatQ.zero s with
        | true =>
          rw [hs_dec] at hbranch
          have hble_f : RatQ.bleRat P.b phiNext = false := hbranch
          exact (bleRat_false_iff P.b phiNext).mp hble_f
        | false =>
          have hs_le0 : RatQ.le s RatQ.zero := (bltRat_false_iff RatQ.zero s).mp hs_dec
          have hs_ge0 : RatQ.le RatQ.zero s :=
            le_congr (RatQ.eqv_refl RatQ.zero) (RatQ.eqv_symm hs_eq) (rightDeriv_nonneg P lam)
          have hs_zero : RatQ.eqv s RatQ.zero := RatQ.le_antisymm_eqv hs_le0 hs_ge0
          have hnext_eq_phi : RatQ.eqv phiNext phi :=
            RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl phi)
              (RatQ.eqv_trans (mul_eqv_congr hs_zero (RatQ.eqv_refl _)) (zero_mul_eqv _)))
              (add_zero_eqv phi)
          exact lt_congr (RatQ.eqv_symm hnext_eq_phi) (RatQ.eqv_refl P.b) hphi_lt
      -- Show BreakpointsCompleteAbove P t rest
      have hcomp_rest : BreakpointsCompleteAbove P t rest := by
        intro i hanz
        constructor
        · intro ht_lt
          have ⟨t', ht'mem, ht'eq⟩ := (hcomp i hanz).1 (lt_trans hlam_lt_t ht_lt)
          cases ht'mem with
          | head => exact False.elim (lt_irrefl t (lt_congr (RatQ.eqv_refl t) (RatQ.eqv_symm ht'eq) ht_lt))
          | tail _ hmr => exact ⟨t', hmr, ht'eq⟩
        · intro ht_lt
          have ⟨t', ht'mem, ht'eq⟩ := (hcomp i hanz).2 (lt_trans hlam_lt_t ht_lt)
          cases ht'mem with
          | head => exact False.elim (lt_irrefl t (lt_congr (RatQ.eqv_refl t) (RatQ.eqv_symm ht'eq) ht_lt))
          | tail _ hmr => exact ⟨t', hmr, ht'eq⟩
      exact sweepLoop_sound P hbM rest t phiNext (rightDeriv P t)
        (RatQ.le_trans hlamNN hlam_le_t) hphiNext_eq hnext_lt (RatQ.eqv_refl _)
        hrest_inc ht_head hcomp_rest

/-- **Theorem 1 (`arXiv:2611.21075` Section IV, complete executable soundness):**
    In exact arithmetic, Algorithm 1 (`algo1BreakpointSweep`) returns:
    1. `feasible = true ↔ b <= M` (exact Prop. 1 decision),
    2. the unique global minimizer `u*` of (4) whenever `b <= M` (including `b = M`), and
    3. at most `2n` positive breakpoint events (`<= n` when `u_nom in U`). -/
theorem thm1_algo1_soundness_and_uniqueness {n : Nat} (P : CbfProblem n) :
    ((algo1BreakpointSweep P).feasible = true ↔ RatQ.le P.b (maxAuthority P)) ∧
    (RatQ.le P.b (maxAuthority P) →
      GlobalOptUniqueSpec P.a P.uMin P.uMax P.b (quadObj P.w P.uNom) (algo1BreakpointSweep P).u) ∧
    FiniteEventsCapSpec n (algo1BreakpointSweep P).eventsProcessed (isAdmissibleNominal P) := by
  unfold algo1BreakpointSweep
  dsimp only
  cases h0 : RatQ.bleRat P.b (dualPhi P RatQ.zero) with
  | true =>
    have hb0 : RatQ.le P.b (dualPhi P RatQ.zero) := (bleRat_true_iff _ _).mp h0
    have hbM : RatQ.le P.b (maxAuthority P) :=
      RatQ.le_trans hb0 (prop1_dot_le_M P (dualVec P RatQ.zero) (dualVec_in_box P RatQ.zero))
    refine ⟨⟨fun _ => hbM, fun _ => rfl⟩, fun _ => thm1_unconstrained_clip_optimal P hb0, ?_⟩
    cases isAdmissibleNominal P with
    | false => exact Or.inl ⟨rfl, Nat.zero_le _⟩
    | true => exact Or.inr ⟨rfl, Nat.zero_le _⟩
  | false =>
    have hphi0_lt : RatQ.lt (dualPhi P RatQ.zero) P.b := (bleRat_false_iff _ _).mp h0
    cases hM : RatQ.bltRat (maxAuthority P) P.b with
    | true =>
      have hM_lt : RatQ.lt (maxAuthority P) P.b := (bltRat_true_iff _ _).mp hM
      refine ⟨⟨(fun hf => by cases hf), (fun hbM => False.elim (not_le_of_lt hM_lt hbM))⟩,
              fun hbM => False.elim (not_le_of_lt hM_lt hbM), ?_⟩
      cases isAdmissibleNominal P with
      | false => exact Or.inl ⟨rfl, Nat.zero_le _⟩
      | true => exact Or.inr ⟨rfl, Nat.zero_le _⟩
    | false =>
      have hbM : RatQ.le P.b (maxAuthority P) := (bltRat_false_iff _ _).mp hM
      have hevs_pos : ∀ e, e ∈ collectPosEvents P → RatQ.lt RatQ.zero e.t :=
        collectPosEventsAux_all_pos P n (Nat.le_refl n)
      have hcomp0 : BreakpointsCompleteAbove P RatQ.zero (sortUniqueTimes (collectPosEvents P)) := by
        intro i hanz
        constructor
        · intro hpos
          have ⟨e, hemem, het⟩ := coordPosEvents_contains_pos_rel P i hanz hpos
          have heall := collectPosEventsAux_has_coord P n (Nat.le_refl n) i.val i.isLt e hemem
          have ⟨t, htmem, hteq⟩ := sortUniqueTimes_complete (collectPosEvents P) e heall
          rw [het] at hteq
          exact ⟨t, htmem, hteq⟩
        · intro hpos
          have ⟨e, hemem, het⟩ := coordPosEvents_contains_pos_sat P i hanz hpos
          have heall := collectPosEventsAux_has_coord P n (Nat.le_refl n) i.val i.isLt e hemem
          have ⟨t, htmem, hteq⟩ := sortUniqueTimes_complete (collectPosEvents P) e heall
          rw [het] at hteq
          exact ⟨t, htmem, hteq⟩
      refine ⟨⟨fun _ => hbM, fun _ => rfl⟩, ?_, lemma2_finite_events_cap_spec P⟩
      intro _
      exact sweepLoop_sound P hbM (sortUniqueTimes (collectPosEvents P))
        RatQ.zero (dualPhi P RatQ.zero) (rightDeriv P RatQ.zero)
        (RatQ.le_refl RatQ.zero) (RatQ.eqv_refl _) hphi0_lt (RatQ.eqv_refl _)
        (sortUniqueTimes_strictlyIncreasing (collectPosEvents P))
        (sortUniqueTimes_pos (collectPosEvents P) hevs_pos)
        hcomp0

end CbfFilterCert.Proofs
