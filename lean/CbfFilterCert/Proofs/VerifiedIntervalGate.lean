/-
  CbfFilterCert.Proofs.VerifiedIntervalGate — Pillar 5 Proofs:
  - Outward rational interval arithmetic enclosure soundness (`ivAdd`, `ivSub`, `ivMul`, `ivDot`).
  - Proposition 3 & Eq. (21) 3-way verified interval gate soundness & mutual exclusivity
    (`VerifiedGateSoundSpec`, exact feasibility & exact infeasibility implications).
  - Section V Witness W2 (float64 sign-flip mirage caught fail-closed) & Witness W3 (`b = M` honest unresolved).
  - Channel-1 Connectome Evergreen CBF safety (`Channel1BarrierSafeSpec`) & exact 1D CBF-QP optimality equivalence.
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import CbfFilterCert.Spec.VerifiedIntervalGate
import CbfFilterCert.Proofs.BreakpointSweep

namespace CbfFilterCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open CbfFilterCert.Spec
open CbfFilterCert.Core

/-! ### 1. Exact Outward-Interval Enclosure Soundness -/

theorem ivPoint_contains (x : RatQ) : InInterval (ivPoint x) x :=
  ⟨RatQ.le_refl x, RatQ.le_refl x⟩

theorem ivAdd_contains {a b : RatInterval} {x y : RatQ}
    (hx : InInterval a x) (hy : InInterval b y) :
    InInterval (ivAdd a b) (RatQ.add x y) :=
  ⟨RatQ.add_le_add hx.1 hy.1, RatQ.add_le_add hx.2 hy.2⟩

theorem ivNeg_contains {a : RatInterval} {x : RatQ} (hx : InInterval a x) :
    InInterval (ivNeg a) (RatQ.neg x) :=
  ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem ivSub_contains {a b : RatInterval} {x y : RatQ}
    (hx : InInterval a x) (hy : InInterval b y) :
    InInterval (ivSub a b) (RatQ.sub x y) :=
  ivAdd_contains hx (ivNeg_contains hy)

private theorem mul_between_endpoints (x l r y : RatQ) (hlx : RatQ.le l x) (hxr : RatQ.le x r) :
    RatQ.le (cbfMin (RatQ.mul l y) (RatQ.mul r y)) (RatQ.mul x y) ∧
    RatQ.le (RatQ.mul x y) (cbfMax (RatQ.mul l y) (RatQ.mul r y)) := by
  cases hy : ratSign y with
  | zero =>
    have hyz := (ratSign_zero_iff y).mp hy
    have hl0 : RatQ.eqv (RatQ.mul l y) RatQ.zero :=
      RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl l) hyz) (mul_zero_eqv l)
    have hx0 : RatQ.eqv (RatQ.mul x y) RatQ.zero :=
      RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl x) hyz) (mul_zero_eqv x)
    exact ⟨RatQ.le_trans (cbfMin_le_left _ _) (RatQ.le_of_eqv (RatQ.eqv_trans hl0 (RatQ.eqv_symm hx0))),
           RatQ.le_trans (RatQ.le_of_eqv (RatQ.eqv_trans hx0 (RatQ.eqv_symm hl0))) (le_cbfMax_left _ _)⟩
  | pos =>
    have hyp := le_of_lt ((ratSign_pos_iff y).mp hy)
    exact ⟨RatQ.le_trans (cbfMin_le_left _ _) (RatQ.mul_le_mul_of_nonneg_right hlx hyp),
           RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right hxr hyp) (le_cbfMax_right _ _)⟩
  | neg =>
    have hyn := le_of_lt ((ratSign_neg_iff y).mp hy)
    have hlo : RatQ.le (RatQ.mul r y) (RatQ.mul x y) :=
      le_congr (RatQ.mul_comm_eqv _ _) (RatQ.mul_comm_eqv _ _) (mul_le_mul_of_nonpos_left hxr hyn)
    have hhi : RatQ.le (RatQ.mul x y) (RatQ.mul l y) :=
      le_congr (RatQ.mul_comm_eqv _ _) (RatQ.mul_comm_eqv _ _) (mul_le_mul_of_nonpos_left hlx hyn)
    exact ⟨RatQ.le_trans (cbfMin_le_right _ _) hlo, RatQ.le_trans hhi (le_cbfMax_left _ _)⟩

private theorem mul_between_endpoints_right (x l r y : RatQ) (hly : RatQ.le l y) (hyr : RatQ.le y r) :
    RatQ.le (cbfMin (RatQ.mul x l) (RatQ.mul x r)) (RatQ.mul x y) ∧
    RatQ.le (RatQ.mul x y) (cbfMax (RatQ.mul x l) (RatQ.mul x r)) := by
  have h := mul_between_endpoints y l r x hly hyr
  have hmin : RatQ.le (cbfMin (RatQ.mul x l) (RatQ.mul x r)) (cbfMin (RatQ.mul l x) (RatQ.mul r x)) :=
    le_cbfMin
      (RatQ.le_trans (cbfMin_le_left _ _) (RatQ.le_of_eqv (RatQ.mul_comm_eqv x l)))
      (RatQ.le_trans (cbfMin_le_right _ _) (RatQ.le_of_eqv (RatQ.mul_comm_eqv x r)))
  have hmax : RatQ.le (cbfMax (RatQ.mul l x) (RatQ.mul r x)) (cbfMax (RatQ.mul x l) (RatQ.mul x r)) :=
    cbfMax_le
      (RatQ.le_trans (RatQ.le_of_eqv (RatQ.mul_comm_eqv l x)) (le_cbfMax_left _ _))
      (RatQ.le_trans (RatQ.le_of_eqv (RatQ.mul_comm_eqv r x)) (le_cbfMax_right _ _))
  exact ⟨RatQ.le_trans hmin (le_congr (RatQ.eqv_refl _) (RatQ.mul_comm_eqv y x) h.1),
         RatQ.le_trans (le_congr (RatQ.mul_comm_eqv y x) (RatQ.eqv_refl _) h.2) hmax⟩

/-- Exact 4-corner interval multiplication enclosure soundness (`x in a`, `y in b` => `x*y in ivMul a b`). -/
theorem ivMul_contains {a b : RatInterval} {x y : RatQ}
    (hx : InInterval a x) (hy : InInterval b y) :
    InInterval (ivMul a b) (RatQ.mul x y) := by
  have hx_step := mul_between_endpoints x a.lo a.hi y hx.1 hx.2
  have hlo_y := mul_between_endpoints_right a.lo b.lo b.hi y hy.1 hy.2
  have hhi_y := mul_between_endpoints_right a.hi b.lo b.hi y hy.1 hy.2
  unfold ivMul
  constructor
  · have hmin_le : RatQ.le
        (cbfMin (cbfMin (RatQ.mul a.lo b.lo) (RatQ.mul a.lo b.hi))
                (cbfMin (RatQ.mul a.hi b.lo) (RatQ.mul a.hi b.hi)))
        (cbfMin (RatQ.mul a.lo y) (RatQ.mul a.hi y)) :=
      le_cbfMin
        (RatQ.le_trans (cbfMin_le_left _ _) hlo_y.1)
        (RatQ.le_trans (cbfMin_le_right _ _) hhi_y.1)
    exact RatQ.le_trans hmin_le hx_step.1
  · have hmax_ge : RatQ.le
        (cbfMax (RatQ.mul a.lo y) (RatQ.mul a.hi y))
        (cbfMax (cbfMax (RatQ.mul a.lo b.lo) (RatQ.mul a.lo b.hi))
                (cbfMax (RatQ.mul a.hi b.lo) (RatQ.mul a.hi b.hi))) :=
      cbfMax_le
        (RatQ.le_trans hlo_y.2 (le_cbfMax_left _ _))
        (RatQ.le_trans hhi_y.2 (le_cbfMax_right _ _))
    exact RatQ.le_trans hx_step.2 hmax_ge

theorem ivSumFin_contains {n : Nat} {F : Fin n → RatInterval} {f : Fin n → RatQ}
    (h : ∀ i : Fin n, InInterval (F i) (f i)) :
    InInterval (ivSumFin F) (sumFinRatQ f) := by
  induction n with
  | zero => exact ivPoint_contains RatQ.zero
  | succ n ih =>
    exact ivAdd_contains
      (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

/-- Exact outward dot-product enclosure soundness (`a_i in A_i`, `u_i in U_i` => `a^T u in ivDot A U`). -/
theorem ivDot_contains {n : Nat} {A U : Fin n → RatInterval} {a u : Fin n → RatQ}
    (ha : ∀ i, InInterval (A i) (a i)) (hu : ∀ i, InInterval (U i) (u i)) :
    InInterval (ivDot A U) (dotRatQ a u) :=
  ivSumFin_contains (fun i => ivMul_contains (ha i) (hu i))

/-! ### 2. Proposition 3 & Eq. (21): 3-Way Verified Interval Gate Soundness & Mutual Exclusivity -/

theorem allSlacksNonnegAux_sound {n : Nat} (g : VerifiedGateBounds n) :
    ∀ (k : Nat) (hk : k ≤ n), allSlacksNonnegAux g k hk = true →
    ∀ (j : Nat) (hj : j < k),
      RatQ.le RatQ.zero (g.dLoMinus ⟨j, Nat.lt_of_lt_of_le hj hk⟩) ∧
      RatQ.le RatQ.zero (g.dLoPlus ⟨j, Nat.lt_of_lt_of_le hj hk⟩)
  | 0, _, _, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | k + 1, hk, h, j, hj => by
    unfold allSlacksNonnegAux at h
    have h12 := CertComb.bool_and_left h
    have htail := CertComb.bool_and_right h
    have hm := (bleRat_true_iff _ _).mp (CertComb.bool_and_left h12)
    have hp := (bleRat_true_iff _ _).mp (CertComb.bool_and_right h12)
    cases hjk : Nat.decEq j k with
    | isTrue heq => subst heq; exact ⟨hm, hp⟩
    | isFalse hne =>
      exact allSlacksNonnegAux_sound g k (Nat.le_of_succ_le hk) htail j
        (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hne)

theorem allSlacksNonneg_sound {n : Nat} (g : VerifiedGateBounds n)
    (h : allSlacksNonneg g = true) :
    ∀ i : Fin n, RatQ.le RatQ.zero (g.dLoMinus i) ∧ RatQ.le RatQ.zero (g.dLoPlus i) :=
  fun i => allSlacksNonnegAux_sound g n (Nat.le_refl n) h i.val i.isLt

/-- **Proposition 3 & Eq. (21) Tier-1 Soundness & Mutual Exclusivity (`VerifiedGateSoundSpec`):**
    If outward lower/upper bounds rigorously enclose exact residuals and slacks (and any
    box-admissible candidate has `exactRes <= maxGap`), then `verifiedIntervalGate` satisfies:
    1. `certifiedFeasible` => exact residual `>= 0` and all exact actuator slacks `>= 0`;
    2. `certifiedInfeasible` => exact `M - b < 0`;
    3. `certifiedFeasible` and `certifiedInfeasible` are mutually exclusive. -/
theorem prop3_eq21_verified_interval_gate_sound {n : Nat} (g : VerifiedGateBounds n)
    (exactRes maxGap : RatQ) (exactSlacksLo exactSlacksHi : Fin n → RatQ)
    (hRLo : RatQ.le g.rLo exactRes)
    (hDLo : ∀ i, RatQ.le (g.dLoMinus i) (exactSlacksLo i) ∧ RatQ.le (g.dLoPlus i) (exactSlacksHi i))
    (hRMaxHi : RatQ.le maxGap g.rMaxHi) :
    VerifiedGateSoundSpec exactRes maxGap exactSlacksLo exactSlacksHi
      (verifiedIntervalGate g = VerifyVerdict.certifiedFeasible)
      (verifiedIntervalGate g = VerifyVerdict.certifiedInfeasible) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hcf
    unfold verifiedIntervalGate at hcf
    cases hb : RatQ.bleRat RatQ.zero g.rLo && allSlacksNonneg g with
    | false =>
      rw [hb] at hcf
      cases hinf : RatQ.bltRat g.rMaxHi RatQ.zero <;> rw [hinf] at hcf <;> cases hcf
    | true =>
      have hr0 := (bleRat_true_iff _ _).mp (CertComb.bool_and_left hb)
      have hsl := allSlacksNonneg_sound g (CertComb.bool_and_right hb)
      exact ⟨RatQ.le_trans hr0 hRLo,
             fun i => ⟨RatQ.le_trans (hsl i).1 (hDLo i).1, RatQ.le_trans (hsl i).2 (hDLo i).2⟩⟩
  · intro hci
    unfold verifiedIntervalGate at hci
    cases hb : RatQ.bleRat RatQ.zero g.rLo && allSlacksNonneg g with
    | true => rw [hb] at hci; cases hci
    | false =>
      rw [hb] at hci
      cases hinf : RatQ.bltRat g.rMaxHi RatQ.zero with
      | false => rw [hinf] at hci; cases hci
      | true =>
        exact RatQ.lt_of_le_of_lt hRMaxHi ((bltRat_true_iff _ _).mp hinf)
  · intro ⟨hcf, hci⟩
    rw [hcf] at hci
    cases hci

/-- **Proposition 3 (`arXiv:2611.21075` Eq. 20):** If `verifiedIntervalGate g = certifiedFeasible`
    for rigorous outward lower bounds of candidate `uHat`, then `uHat` is exactly CBF-feasible. -/
theorem prop3_certified_feasible_implies_exact_cbf {n : Nat} (P : CbfProblem n)
    (uHat : Fin n → RatQ) (g : VerifiedGateBounds n)
    (hRLo : RatQ.le g.rLo (RatQ.sub (dotRatQ P.a uHat) P.b))
    (hDLo : ∀ i, RatQ.le (g.dLoMinus i) (RatQ.sub (uHat i) (P.uMin i)) ∧
                 RatQ.le (g.dLoPlus i) (RatQ.sub (P.uMax i) (uHat i)))
    (hGate : verifiedIntervalGate g = VerifyVerdict.certifiedFeasible) :
    FeasibleCbfSpec P.a P.uMin P.uMax P.b uHat := by
  unfold verifiedIntervalGate at hGate
  cases hb : RatQ.bleRat RatQ.zero g.rLo && allSlacksNonneg g with
  | false =>
    rw [hb] at hGate
    cases hinf : RatQ.bltRat g.rMaxHi RatQ.zero <;> rw [hinf] at hGate <;> cases hGate
  | true =>
    have hr0 := (bleRat_true_iff _ _).mp (CertComb.bool_and_left hb)
    have hsl := allSlacksNonneg_sound g (CertComb.bool_and_right hb)
    refine ⟨fun i => ?_, (sub_nonneg_iff (dotRatQ P.a uHat) P.b).mp (RatQ.le_trans hr0 hRLo)⟩
    exact ⟨(sub_nonneg_iff (uHat i) (P.uMin i)).mp (RatQ.le_trans (hsl i).1 (hDLo i).1),
           (sub_nonneg_iff (P.uMax i) (uHat i)).mp (RatQ.le_trans (hsl i).2 (hDLo i).2)⟩

/-- **Eq. (21) Certified Infeasibility (`arXiv:2611.21075` Section V-B):**
    If `M - b <= rMaxHi < 0`, then no `u in U` satisfies `a^T u >= b`. -/
theorem eq21_certified_infeasible_implies_no_feasible_u {n : Nat} (P : CbfProblem n)
    (g : VerifiedGateBounds n)
    (hRMaxHi : RatQ.le (RatQ.sub (maxAuthority P) P.b) g.rMaxHi)
    (hGate : verifiedIntervalGate g = VerifyVerdict.certifiedInfeasible) :
    ∀ u : Fin n → RatQ, ¬ FeasibleCbfSpec P.a P.uMin P.uMax P.b u := by
  unfold verifiedIntervalGate at hGate
  cases hb : RatQ.bleRat RatQ.zero g.rLo && allSlacksNonneg g with
  | true => rw [hb] at hGate; cases hGate
  | false =>
    rw [hb] at hGate
    cases hinf : RatQ.bltRat g.rMaxHi RatQ.zero with
    | false => rw [hinf] at hGate; cases hGate
    | true =>
      have hgap_neg : RatQ.lt (RatQ.sub (maxAuthority P) P.b) RatQ.zero :=
        RatQ.lt_of_le_of_lt hRMaxHi ((bltRat_true_iff _ _).mp hinf)
      have hM_lt_b : RatQ.lt (maxAuthority P) P.b := by
        have hpos := neg_lt_neg hgap_neg
        have hfl : RatQ.eqv (RatQ.neg (RatQ.sub (maxAuthority P) P.b))
                            (RatQ.sub P.b (maxAuthority P)) := by
          unfold RatQ.sub
          exact RatQ.eqv_trans (neg_add_eqv _ _)
            (RatQ.eqv_trans (RatQ.add_comm_eqv _ _)
              (add_eqv_congr (neg_neg_eqv _) (RatQ.eqv_refl _)))
        exact (sub_pos_iff P.b (maxAuthority P)).mp
          (lt_congr (by show (-0 : Int) * 1 = 0 * 1; rfl) hfl hpos)
      intro u hu
      have hbM : RatQ.le P.b (maxAuthority P) :=
        (prop1_pointwise_feasibility_iff P).mp ⟨u, hu⟩
      exact not_le_of_lt hM_lt_b hbM

/-- Even when `rLo` and `rMaxHi` are computed independently on a box-admissible candidate
    `uHat in U` (where `exactRes <= M - b`), `rLo >= 0` and `rMaxHi < 0` cannot both hold! -/
theorem prop3_eq21_bounds_mutually_exclusive {n : Nat} (P : CbfProblem n)
    (uHat : Fin n → RatQ) (huBox : InBoxSpec P.uMin P.uMax uHat)
    (g : VerifiedGateBounds n)
    (hRLo : RatQ.le g.rLo (RatQ.sub (dotRatQ P.a uHat) P.b))
    (hRMaxHi : RatQ.le (RatQ.sub (maxAuthority P) P.b) g.rMaxHi) :
    ¬ (RatQ.le RatQ.zero g.rLo ∧ RatQ.lt g.rMaxHi RatQ.zero) := by
  intro ⟨hr0, hhi⟩
  have hdot_le_M := prop1_dot_le_M P uHat huBox
  have hres_le_gap : RatQ.le (RatQ.sub (dotRatQ P.a uHat) P.b) (RatQ.sub (maxAuthority P) P.b) :=
    RatQ.add_le_add hdot_le_M (RatQ.le_refl (RatQ.neg P.b))
  have h0_le_hi : RatQ.le RatQ.zero g.rMaxHi :=
    RatQ.le_trans hr0 (RatQ.le_trans hRLo (RatQ.le_trans hres_le_gap hRMaxHi))
  exact not_lt_of_le h0_le_hi hhi

/-! ### 3. Section V Witnesses W2 & W3 (Float64 Mirage Rejection & Honest Unresolved) -/

/-- **Witness W2 (`arXiv:2611.21075` Section V):** Naive `fl(a^T u - b) = +1e-12 >= 0`
    masks negative exact residual `-5e-12 < 0`, while the outward interval lower bound
    `-8e-12 <= -5e-12` causes `verifiedIntervalGate` to reject fail-closed (`unresolvedNumerical`). -/
theorem sec5_w2_float64_sign_flip_mirage_caught :
    RatQ.le RatQ.zero w2NaiveFloatRes ∧
    RatQ.lt w2ExactRes RatQ.zero ∧
    RatQ.le w2OutwardRLo w2ExactRes ∧
    verifiedIntervalGate w2MirageGate = VerifyVerdict.unresolvedNumerical := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- **Witness W3 (`arXiv:2611.21075` Section V-B):** At the exact terminal boundary `b = M`
    (`R_exact = 0`), a symmetric rounding enclosure `[-1e-12, +1e-12]` is honestly classified
    as `unresolvedNumerical` rather than falsely accepted or falsely declared infeasible. -/
theorem sec5_w3_terminal_boundary_honest_unresolved :
    RatQ.le w3OutwardLo RatQ.zero ∧
    RatQ.le RatQ.zero w3OutwardHi ∧
    verifiedIntervalGate w3TerminalGate = VerifyVerdict.unresolvedNumerical := by
  exact ⟨by decide, by decide, by decide⟩

/-! ### 4. Channel-1 Connectome Evergreen CBF Safety & Exact 1D CBF-QP Equivalence (`CF10`) -/

/-- **Channel-1 Connectome Evergreen CBF Safety (`CF10`):**
    The closed-form Evergreen surface-budget intervention `u* = clip(max(0, b_cbf), uMin, uMax)`
    lies in `[uMin, uMax]` and guarantees `h_next_nom + u* >= (1 - alpha) * h_now`. -/
theorem channel1_connectome_cbf_safety (S : Channel1EvergreenState) :
    Channel1BarrierSafeSpec S.hNow S.alpha S.hNextNom (channel1FilterU S) S.uMin S.uMax := by
  have hlr := le_of_lt S.box_valid
  have hbox := cbfClip_in_box (cbfMax RatQ.zero (channel1Threshold S)) S.uMin S.uMax hlr
  refine ⟨hbox.1, hbox.2, ?_⟩
  -- Show channel1Threshold S <= channel1FilterU S:
  -- max(0, b_cbf) >= b_cbf, and both 0 <= uMax and b_cbf <= uMax => max(0, b_cbf) <= uMax
  -- and uMin <= 0 <= max(0, b_cbf), so clip(max(0, b_cbf), uMin, uMax) == max(0, b_cbf) >= b_cbf!
  have hmax_le_uMax : RatQ.le (cbfMax RatQ.zero (channel1Threshold S)) S.uMax :=
    cbfMax_le S.uMax_nonneg S.feasible_M
  have huMin_le_max : RatQ.le S.uMin (cbfMax RatQ.zero (channel1Threshold S)) :=
    RatQ.le_trans S.uMin_nonpos (le_cbfMax_left RatQ.zero (channel1Threshold S))
  have hclip_self : RatQ.eqv (channel1FilterU S) (cbfMax RatQ.zero (channel1Threshold S)) :=
    cbfClip_eqv_self huMin_le_max hmax_le_uMax
  have hge_b : RatQ.le (channel1Threshold S) (channel1FilterU S) :=
    le_congr (RatQ.eqv_refl _) (RatQ.eqv_symm hclip_self)
      (le_cbfMax_right RatQ.zero (channel1Threshold S))
  -- b_cbf = (1 - alpha)*hNow - hNextNom <= u*  ==>  (1 - alpha)*hNow <= hNextNom + u*
  have hadd := RatQ.add_le_add (RatQ.le_refl S.hNextNom) hge_b
  have hlhs : RatQ.eqv (RatQ.add S.hNextNom (channel1Threshold S))
                       (RatQ.mul (RatQ.sub RatQ.one S.alpha) S.hNow) := by
    unfold channel1Threshold
    exact RatQ.eqv_trans (RatQ.add_comm_eqv _ _)
      (RatQ.eqv_trans (add_assoc_eqv _ _ _)
        (RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _)
          (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg S.hNextNom) S.hNextNom)
            (add_neg_self_eqv S.hNextNom)))
          (add_zero_eqv _)))
  exact le_congr hlhs (RatQ.eqv_refl _) hadd

/-- **Channel-1 Connectome CBF-QP Equivalence:**
    `channel1FilterU S` is the exact unique global minimizer of the 1D input-constrained
    CBF-QP `channel1AsCbfProblem S`, matching `algo1BreakpointSweep` identically! -/
theorem channel1_connectome_cbf_qp_equivalence (S : Channel1EvergreenState) :
    GlobalOptUniqueSpec
      (channel1AsCbfProblem S).a
      (channel1AsCbfProblem S).uMin
      (channel1AsCbfProblem S).uMax
      (channel1AsCbfProblem S).b
      (quadObj (channel1AsCbfProblem S).w (channel1AsCbfProblem S).uNom)
      (fun _ => channel1FilterU S) ∧
    RatQ.eqv ((algo1BreakpointSweep (channel1AsCbfProblem S)).u ⟨0, Nat.zero_lt_one⟩)
             (channel1FilterU S) := by
  let P := channel1AsCbfProblem S
  let lam := cbfMax RatQ.zero (channel1Threshold S)
  have hlam_nn : RatQ.le RatQ.zero lam := le_cbfMax_left RatQ.zero (channel1Threshold S)
  have hmax_le_uMax : RatQ.le lam S.uMax := cbfMax_le S.uMax_nonneg S.feasible_M
  have huMin_le_max : RatQ.le S.uMin lam := RatQ.le_trans S.uMin_nonpos hlam_nn
  have hu_eq_lam : RatQ.eqv (channel1FilterU S) lam := cbfClip_eqv_self huMin_le_max hmax_le_uMax
  -- Show dualCoord P lam 0 == channel1FilterU S
  have hshift_eq : RatQ.eqv (dualShiftCoord P lam ⟨0, Nat.zero_lt_one⟩) lam := by
    unfold dualShiftCoord
    show RatQ.eqv (RatQ.add RatQ.zero (RatQ.divPos (RatQ.mul lam RatQ.one) RatQ.one _)) lam
    have hm1 := mul_one_eqv lam
    have hd1 : RatQ.eqv (RatQ.divPos (RatQ.mul lam RatQ.one) RatQ.one (by decide)) lam := by
      have hc := divPos_mul_cancel (RatQ.mul lam RatQ.one) RatQ.one (by decide)
      exact RatQ.eqv_trans (RatQ.eqv_symm (mul_one_eqv _)) (RatQ.eqv_trans hc hm1)
    exact RatQ.eqv_trans (zero_add_eqv _) hd1
  have hdual_eq : ∀ i : Fin 1, RatQ.eqv (dualVec P lam i) (channel1FilterU S) := by
    intro i
    have hclip_same : RatQ.eqv (dualCoord P lam i) (cbfClip lam S.uMin S.uMax) :=
      RatQ.le_antisymm_eqv
        (cbfClip_monotone (RatQ.le_of_eqv hshift_eq))
        (cbfClip_monotone (RatQ.le_of_eqv (RatQ.eqv_symm hshift_eq)))
    exact hclip_same
  -- Show GlobalOptUniqueSpec for fun _ => channel1FilterU S
  have hopt_u : GlobalOptUniqueSpec P.a P.uMin P.uMax P.b (quadObj P.w P.uNom)
      (fun _ => channel1FilterU S) := by
    cases hcase : RatQ.bleRat (channel1Threshold S) RatQ.zero with
    | true =>
      -- b_cbf <= 0, so lam == 0 and u* == 0 == dualVec P 0
      have hb0 : RatQ.le (channel1Threshold S) RatQ.zero := (bleRat_true_iff _ _).mp hcase
      have hlam0 : RatQ.eqv lam RatQ.zero :=
        RatQ.le_antisymm_eqv (cbfMax_le (RatQ.le_refl RatQ.zero) hb0) hlam_nn
      have hphi0_eq : RatQ.eqv (dualPhi P RatQ.zero) RatQ.zero := by
        unfold dualPhi dotRatQ
        have hsum1 := zero_add_eqv (RatQ.mul RatQ.one (dualCoord P RatQ.zero ⟨0, Nat.zero_lt_one⟩))
        have hu0 := RatQ.eqv_trans (dualCoord_zero_eqv_clip P ⟨0, Nat.zero_lt_one⟩)
          (cbfClip_eqv_self S.uMin_nonpos S.uMax_nonneg)
        exact RatQ.eqv_trans hsum1 (RatQ.eqv_trans (one_mul_eqv _) hu0)
      have hopt0 := thm1_unconstrained_clip_optimal P
        (le_congr (RatQ.eqv_refl _) (RatQ.eqv_symm hphi0_eq) hb0)
      have hu_eq_u0 : ∀ i : Fin 1, RatQ.eqv (channel1FilterU S) (dualVec P RatQ.zero i) := by
        intro i
        have hu0 := RatQ.eqv_trans (dualCoord_zero_eqv_clip P i)
          (cbfClip_eqv_self S.uMin_nonpos S.uMax_nonneg)
        exact RatQ.eqv_trans hu_eq_lam (RatQ.eqv_trans hlam0 (RatQ.eqv_symm hu0))
      have hobj_eq : RatQ.eqv (quadObj P.w P.uNom (fun _ => channel1FilterU S))
                              (quadObj P.w P.uNom (dualVec P RatQ.zero)) := by
        unfold quadObj
        exact mul_eqv_congr (RatQ.eqv_refl halfQ)
          (sumFinRatQ_eqv_congr (fun i =>
            mul_eqv_congr (RatQ.eqv_refl (P.w i))
              (sq_eqv_congr (sub_eqv_congr (hu_eq_u0 i) (RatQ.eqv_refl _)))))
      have hfeas : FeasibleCbfSpec P.a P.uMin P.uMax P.b (fun _ => channel1FilterU S) := by
        refine ⟨fun i => ?_, ?_⟩
        · have hb := hopt0.1.1 i
          exact ⟨le_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (hu_eq_u0 i)) hb.1,
                 le_congr (RatQ.eqv_symm (hu_eq_u0 i)) (RatQ.eqv_refl _) hb.2⟩
        · have hdot := sumFinRatQ_eqv_congr (fun i => mul_eqv_congr (RatQ.eqv_refl (P.a i)) (hu_eq_u0 i))
          exact le_congr (RatQ.eqv_refl P.b) (RatQ.eqv_symm hdot) hopt0.1.2
      refine ⟨hfeas, fun v hv => ?_⟩
      have hoptv := hopt0.2 v hv
      refine ⟨le_congr (RatQ.eqv_symm hobj_eq) (RatQ.eqv_refl _) hoptv.1, ?_⟩
      intro ⟨i0, hne⟩
      have hne' : ¬ RatQ.eqv (v i0) (dualVec P RatQ.zero i0) :=
        fun heq => hne (RatQ.eqv_trans heq (RatQ.eqv_symm (hu_eq_u0 i0)))
      exact lt_congr (RatQ.eqv_symm hobj_eq) (RatQ.eqv_refl _) (hoptv.2 ⟨i0, hne'⟩)
    | false =>
      -- 0 < b_cbf, so lam == b_cbf and dualPhi P lam == b_cbf!
      have hb_pos : RatQ.lt RatQ.zero (channel1Threshold S) := (bleRat_false_iff _ _).mp hcase
      have hlam_b : RatQ.eqv lam (channel1Threshold S) :=
        RatQ.le_antisymm_eqv (cbfMax_le (le_of_lt hb_pos) (RatQ.le_refl _))
          (le_cbfMax_right RatQ.zero (channel1Threshold S))
      have hphi_b : RatQ.eqv (dualPhi P lam) P.b := by
        unfold dualPhi dotRatQ
        have hsum1 := zero_add_eqv (RatQ.mul RatQ.one (dualCoord P lam ⟨0, Nat.zero_lt_one⟩))
        exact RatQ.eqv_trans hsum1
          (RatQ.eqv_trans (one_mul_eqv _)
            (RatQ.eqv_trans (hdual_eq ⟨0, Nat.zero_lt_one⟩) (RatQ.eqv_trans hu_eq_lam hlam_b)))
      have hoptL := thm1_kkt_global_optimality_and_uniqueness P lam hlam_nn hphi_b
      have hobj_eq : RatQ.eqv (quadObj P.w P.uNom (fun _ => channel1FilterU S))
                              (quadObj P.w P.uNom (dualVec P lam)) := by
        unfold quadObj
        exact mul_eqv_congr (RatQ.eqv_refl halfQ)
          (sumFinRatQ_eqv_congr (fun i =>
            mul_eqv_congr (RatQ.eqv_refl (P.w i))
              (sq_eqv_congr (sub_eqv_congr (RatQ.eqv_symm (hdual_eq i)) (RatQ.eqv_refl _)))))
      have hfeas : FeasibleCbfSpec P.a P.uMin P.uMax P.b (fun _ => channel1FilterU S) := by
        refine ⟨fun i => ?_, ?_⟩
        · have hb := hoptL.1.1 i
          exact ⟨le_congr (RatQ.eqv_refl _) (hdual_eq i) hb.1,
                 le_congr (hdual_eq i) (RatQ.eqv_refl _) hb.2⟩
        · have hdot := sumFinRatQ_eqv_congr (fun i =>
            mul_eqv_congr (RatQ.eqv_refl (P.a i)) (RatQ.eqv_symm (hdual_eq i)))
          exact le_congr (RatQ.eqv_refl P.b) (RatQ.eqv_symm hdot) hoptL.1.2
      refine ⟨hfeas, fun v hv => ?_⟩
      have hoptv := hoptL.2 v hv
      refine ⟨le_congr (RatQ.eqv_symm hobj_eq) (RatQ.eqv_refl _) hoptv.1, ?_⟩
      intro ⟨i0, hne⟩
      have hne' : ¬ RatQ.eqv (v i0) (dualVec P lam i0) :=
        fun heq => hne (RatQ.eqv_trans heq (hdual_eq i0))
      exact lt_congr (RatQ.eqv_symm hobj_eq) (RatQ.eqv_refl _) (hoptv.2 ⟨i0, hne'⟩)
  -- By strict uniqueness, algo1BreakpointSweep P must equal channel1FilterU S!
  have hbM : RatQ.le P.b (maxAuthority P) :=
    (prop1_pointwise_feasibility_iff P).mp ⟨fun _ => channel1FilterU S, hopt_u.1⟩
  have hopt_a1 := (thm1_algo1_soundness_and_uniqueness P).2.1 hbM
  refine ⟨hopt_u, ?_⟩
  cases heq : RatQ.beqRat ((algo1BreakpointSweep P).u ⟨0, Nat.zero_lt_one⟩) (channel1FilterU S) with
  | true => exact (beqRat_true_iff _ _).mp heq
  | false =>
    have hne : ¬ RatQ.eqv ((algo1BreakpointSweep P).u ⟨0, Nat.zero_lt_one⟩) (channel1FilterU S) :=
      (beqRat_false_iff _ _).mp heq
    have hlt1 := (hopt_u.2 (algo1BreakpointSweep P).u hopt_a1.1).2 ⟨⟨0, Nat.zero_lt_one⟩, hne⟩
    have hle2 := (hopt_a1.2 (fun _ => channel1FilterU S) hopt_u.1).1
    exact False.elim (not_le_of_lt hlt1 hle2)

end CbfFilterCert.Proofs
