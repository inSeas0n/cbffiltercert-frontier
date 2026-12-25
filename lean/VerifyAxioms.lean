/-
  VerifyAxioms — Exhaustive Machine-Checked Axiom Audit for CbfFilterCert (arXiv:2611.21075)
  Audits all 166 project-owned public theorems across all modules via `#guard_msgs`.
  Pure-Init Lean 4.37.0: 0 Mathlib, 0 sorryAx, 0 native_decide, 0 Classical.choice, 0 Quot.sound.
  Every public theorem depends strictly on `[]` or `[propext]`.
-/
import CbfFilterCert

/-! ### CbfFilterCert/Core.lean -/

/-- info: 'CbfFilterCert.Core.zero_lt_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.zero_lt_iff

/-- info: 'CbfFilterCert.Core.lt_zero_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.lt_zero_iff

/-- info: 'CbfFilterCert.Core.le_zero_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.le_zero_iff

/-- info: 'CbfFilterCert.Core.eqv_zero_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.eqv_zero_iff

/-- info: 'CbfFilterCert.Core.ratSign_zero_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.ratSign_zero_iff

/-- info: 'CbfFilterCert.Core.ratSign_pos_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.ratSign_pos_iff

/-- info: 'CbfFilterCert.Core.ratSign_neg_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.ratSign_neg_iff

/-- info: 'CbfFilterCert.Core.bleRat_true_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.bleRat_true_iff

/-- info: 'CbfFilterCert.Core.bleRat_false_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.bleRat_false_iff

/-- info: 'CbfFilterCert.Core.bltRat_true_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.bltRat_true_iff

/-- info: 'CbfFilterCert.Core.bltRat_false_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.bltRat_false_iff

/-- info: 'CbfFilterCert.Core.beqRat_true_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.beqRat_true_iff

/-- info: 'CbfFilterCert.Core.beqRat_false_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.beqRat_false_iff

/-- info: 'CbfFilterCert.Core.lt_of_le_and_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.lt_of_le_and_ne

/-- info: 'CbfFilterCert.Core.lt_irrefl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.lt_irrefl

/-- info: 'CbfFilterCert.Core.le_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.le_of_lt

/-- info: 'CbfFilterCert.Core.lt_trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.lt_trans

/-- info: 'CbfFilterCert.Core.not_le_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.not_le_of_lt

/-- info: 'CbfFilterCert.Core.not_lt_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.not_lt_of_le

/-- info: 'CbfFilterCert.Core.le_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.le_congr

/-- info: 'CbfFilterCert.Core.lt_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.lt_congr

/-- info: 'CbfFilterCert.Core.le_congr_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.le_congr_iff

/-- info: 'CbfFilterCert.Core.lt_congr_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.lt_congr_iff

/-- info: 'CbfFilterCert.Core.neg_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.neg_eqv_congr

/-- info: 'CbfFilterCert.Core.neg_le_neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.neg_le_neg

/-- info: 'CbfFilterCert.Core.neg_lt_neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.neg_lt_neg

/-- info: 'CbfFilterCert.Core.neg_neg_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.neg_neg_eqv

/-- info: 'CbfFilterCert.Core.add_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.add_eqv_congr

/-- info: 'CbfFilterCert.Core.sub_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.sub_eqv_congr

/-- info: 'CbfFilterCert.Core.mul_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.mul_eqv_congr

/-- info: 'CbfFilterCert.Core.sq_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.sq_eqv_congr

/-- info: 'CbfFilterCert.Core.add_zero_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.add_zero_eqv

/-- info: 'CbfFilterCert.Core.zero_add_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.zero_add_eqv

/-- info: 'CbfFilterCert.Core.add_assoc_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.add_assoc_eqv

/-- info: 'CbfFilterCert.Core.add_neg_self_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.add_neg_self_eqv

/-- info: 'CbfFilterCert.Core.sub_self_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.sub_self_eqv

/-- info: 'CbfFilterCert.Core.mul_one_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.mul_one_eqv

/-- info: 'CbfFilterCert.Core.one_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.one_mul_eqv

/-- info: 'CbfFilterCert.Core.mul_zero_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.mul_zero_eqv

/-- info: 'CbfFilterCert.Core.zero_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.zero_mul_eqv

/-- info: 'CbfFilterCert.Core.mul_assoc_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.mul_assoc_eqv

/-- info: 'CbfFilterCert.Core.mul_neg_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.mul_neg_eqv

/-- info: 'CbfFilterCert.Core.neg_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.neg_mul_eqv

/-- info: 'CbfFilterCert.Core.mul_add_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.mul_add_eqv

/-- info: 'CbfFilterCert.Core.add_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.add_mul_eqv

/-- info: 'CbfFilterCert.Core.mul_sub_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.mul_sub_eqv

/-- info: 'CbfFilterCert.Core.sub_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.sub_mul_eqv

/-- info: 'CbfFilterCert.Core.neg_add_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.neg_add_eqv

/-- info: 'CbfFilterCert.Core.sub_nonneg_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.sub_nonneg_iff

/-- info: 'CbfFilterCert.Core.sub_pos_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.sub_pos_iff

/-- info: 'CbfFilterCert.Core.sub_eqv_zero_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.sub_eqv_zero_iff

/-- info: 'CbfFilterCert.Core.add_le_add_left_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.add_le_add_left_iff

/-- info: 'CbfFilterCert.Core.add_lt_add_of_lt_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.add_lt_add_of_lt_of_le

/-- info: 'CbfFilterCert.Core.add_lt_add_of_le_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.add_lt_add_of_le_of_lt

/-- info: 'CbfFilterCert.Core.mul_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.mul_pos

/-- info: 'CbfFilterCert.Core.mul_lt_mul_of_pos_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.mul_lt_mul_of_pos_left

/-- info: 'CbfFilterCert.Core.mul_lt_mul_of_pos_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.mul_lt_mul_of_pos_right

/-- info: 'CbfFilterCert.Core.mul_le_mul_of_nonpos_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.mul_le_mul_of_nonpos_left

/-- info: 'CbfFilterCert.Core.mul_lt_mul_of_neg_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.mul_lt_mul_of_neg_left

/-- info: 'CbfFilterCert.Core.sq_pos_of_ne_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.sq_pos_of_ne_zero

/-- info: 'CbfFilterCert.Core.divPos_mul_cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.divPos_mul_cancel

/-- info: 'CbfFilterCert.Core.mul_divPos_cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.mul_divPos_cancel

/-- info: 'CbfFilterCert.Core.divPos_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.divPos_eqv_congr

/-- info: 'CbfFilterCert.Core.divRaw_mul_cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.divRaw_mul_cancel

/-- info: 'CbfFilterCert.Core.mul_divRaw_cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.mul_divRaw_cancel

/-- info: 'CbfFilterCert.Core.divRaw_eqv_divPos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.divRaw_eqv_divPos

/-- info: 'CbfFilterCert.Core.eqv_of_mul_right_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.eqv_of_mul_right_eqv

/-- info: 'CbfFilterCert.Core.divRaw_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.divRaw_eqv_congr

/-- info: 'CbfFilterCert.Core.divRaw_pos_of_pos_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.divRaw_pos_of_pos_pos

/-- info: 'CbfFilterCert.Core.divRaw_nonneg_of_nonneg_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.divRaw_nonneg_of_nonneg_pos

/-- info: 'CbfFilterCert.Core.divRaw_le_iff_of_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.divRaw_le_iff_of_pos

/-- info: 'CbfFilterCert.Core.le_divRaw_iff_of_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.le_divRaw_iff_of_pos

/-- info: 'CbfFilterCert.Core.divRaw_lt_iff_of_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.divRaw_lt_iff_of_pos

/-- info: 'CbfFilterCert.Core.divRaw_sub_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.divRaw_sub_eqv

/-- info: 'CbfFilterCert.Core.le_cbfMax_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.le_cbfMax_left

/-- info: 'CbfFilterCert.Core.le_cbfMax_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.le_cbfMax_right

/-- info: 'CbfFilterCert.Core.cbfMax_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.cbfMax_le

/-- info: 'CbfFilterCert.Core.cbfMax_le_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.cbfMax_le_iff

/-- info: 'CbfFilterCert.Core.cbfMin_le_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.cbfMin_le_left

/-- info: 'CbfFilterCert.Core.cbfMin_le_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.cbfMin_le_right

/-- info: 'CbfFilterCert.Core.le_cbfMin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.le_cbfMin

/-- info: 'CbfFilterCert.Core.le_cbfMin_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.le_cbfMin_iff

/-- info: 'CbfFilterCert.Core.cbfClip_in_box' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.cbfClip_in_box

/-- info: 'CbfFilterCert.Core.cbfClip_eqv_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.cbfClip_eqv_left

/-- info: 'CbfFilterCert.Core.cbfClip_eqv_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.cbfClip_eqv_right

/-- info: 'CbfFilterCert.Core.cbfClip_eqv_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.cbfClip_eqv_self

/-- info: 'CbfFilterCert.Core.cbfClip_monotone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.cbfClip_monotone

/-- info: 'CbfFilterCert.Core.cbfClip_variational_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.cbfClip_variational_nonneg

/-- info: 'CbfFilterCert.Core.sumFinRatQ_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.sumFinRatQ_eqv_congr

/-- info: 'CbfFilterCert.Core.sumFinRatQ_le_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.sumFinRatQ_le_sum

/-- info: 'CbfFilterCert.Core.sumFinRatQ_lt_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.sumFinRatQ_lt_sum

/-- info: 'CbfFilterCert.Core.sumFinRatQ_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.sumFinRatQ_zero

/-- info: 'CbfFilterCert.Core.sumFinRatQ_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.sumFinRatQ_pos

/-- info: 'CbfFilterCert.Core.sumFinRatQ_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.sumFinRatQ_add

/-- info: 'CbfFilterCert.Core.sumFinRatQ_neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.sumFinRatQ_neg

/-- info: 'CbfFilterCert.Core.sumFinRatQ_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.sumFinRatQ_sub

/-- info: 'CbfFilterCert.Core.sumFinRatQ_mul_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Core.sumFinRatQ_mul_left

/-! ### CbfFilterCert/Proofs/BreakpointSweep.lean -/

/-- info: 'CbfFilterCert.Proofs.thm1_kkt_objective_excess' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.thm1_kkt_objective_excess

/-- info: 'CbfFilterCert.Proofs.thm1_kkt_global_optimality_and_uniqueness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.thm1_kkt_global_optimality_and_uniqueness

/-- info: 'CbfFilterCert.Proofs.thm1_unconstrained_clip_optimal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.thm1_unconstrained_clip_optimal

/-- info: 'CbfFilterCert.Proofs.thm1_terminal_boundary_forces_aligned' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.thm1_terminal_boundary_forces_aligned

/-- info: 'CbfFilterCert.Proofs.thm1_terminal_boundary_b_eq_M_unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.thm1_terminal_boundary_b_eq_M_unique

/-- info: 'CbfFilterCert.Proofs.thm1_algo1_soundness_and_uniqueness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.thm1_algo1_soundness_and_uniqueness

/-! ### CbfFilterCert/Proofs/PointwiseFeasibility.lean -/

/-- info: 'CbfFilterCert.Proofs.prop1_aligned_in_box' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop1_aligned_in_box

/-- info: 'CbfFilterCert.Proofs.prop1_aligned_coord_eqv_max' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop1_aligned_coord_eqv_max

/-- info: 'CbfFilterCert.Proofs.prop1_aligned_dot_eqv_M' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop1_aligned_dot_eqv_M

/-- info: 'CbfFilterCert.Proofs.prop1_coord_le_max' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop1_coord_le_max

/-- info: 'CbfFilterCert.Proofs.prop1_dot_le_M' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop1_dot_le_M

/-- info: 'CbfFilterCert.Proofs.prop1_pointwise_feasibility_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop1_pointwise_feasibility_iff

/-- info: 'CbfFilterCert.Proofs.prop1_zero_a_M_eqv_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop1_zero_a_M_eqv_zero

/-- info: 'CbfFilterCert.Proofs.prop1_zero_a_feasibility_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop1_zero_a_feasibility_iff

/-- info: 'CbfFilterCert.Proofs.eq7_9_position_rate_increment_reduction' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.eq7_9_position_rate_increment_reduction

/-- info: 'CbfFilterCert.Proofs.remark1_opt_feasible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.remark1_opt_feasible

/-- info: 'CbfFilterCert.Proofs.remark1_preclip_feasible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.remark1_preclip_feasible

/-- info: 'CbfFilterCert.Proofs.remark1_opt_cost_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.remark1_opt_cost_eqv

/-- info: 'CbfFilterCert.Proofs.remark1_preclip_cost_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.remark1_preclip_cost_eqv

/-- info: 'CbfFilterCert.Proofs.remark1_preclipping_strictly_suboptimal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.remark1_preclipping_strictly_suboptimal

/-! ### CbfFilterCert/Proofs/SaturationRedistribution.lean -/

/-- info: 'CbfFilterCert.Proofs.prop2_violation_eqv_slope_gap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop2_violation_eqv_slope_gap

/-- info: 'CbfFilterCert.Proofs.prop2_violation_pos_iff_lamSat_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop2_violation_pos_iff_lamSat_lt

/-- info: 'CbfFilterCert.Proofs.prop2_violation_nonpos_iff_le_lamSat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop2_violation_nonpos_iff_le_lamSat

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

/-! ### CbfFilterCert/Proofs/ScalarDualPath.lean -/

/-- info: 'CbfFilterCert.Proofs.eq12_lamRel_lt_lamSat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.eq12_lamRel_lt_lamSat

/-- info: 'CbfFilterCert.Proofs.eq12_admissible_breakpoint_signs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.eq12_admissible_breakpoint_signs

/-- info: 'CbfFilterCert.Proofs.eq11_dualCoord_below_rel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.eq11_dualCoord_below_rel

/-- info: 'CbfFilterCert.Proofs.eq11_dualCoord_free' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.eq11_dualCoord_free

/-- info: 'CbfFilterCert.Proofs.eq11_dualCoord_above_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.eq11_dualCoord_above_sat

/-- info: 'CbfFilterCert.Proofs.dualVec_in_box' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.dualVec_in_box

/-- info: 'CbfFilterCert.Proofs.dualCoord_zero_eqv_clip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.dualCoord_zero_eqv_clip

/-- info: 'CbfFilterCert.Proofs.lemma1_phi_affine_on_breakpoint_free_interval' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.lemma1_phi_affine_on_breakpoint_free_interval

/-- info: 'CbfFilterCert.Proofs.lemma1_dual_lagrangian_excess' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.lemma1_dual_lagrangian_excess

/-- info: 'CbfFilterCert.Proofs.quadGap_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.quadGap_nonneg

/-- info: 'CbfFilterCert.Proofs.quadGap_pos_of_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.quadGap_pos_of_ne

/-- info: 'CbfFilterCert.Proofs.lemma1_dual_minimizes_lagrangian' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.lemma1_dual_minimizes_lagrangian

/-- info: 'CbfFilterCert.Proofs.lemma1_dualCoord_monotone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.lemma1_dualCoord_monotone

/-- info: 'CbfFilterCert.Proofs.lemma1_phi_nondecreasing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.lemma1_phi_nondecreasing

/-- info: 'CbfFilterCert.Proofs.coordPosEvents_le_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.coordPosEvents_le_two

/-- info: 'CbfFilterCert.Proofs.coordPosEvents_admissible_le_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.coordPosEvents_admissible_le_one

/-- info: 'CbfFilterCert.Proofs.isAdmissibleNominalAux_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.isAdmissibleNominalAux_sound

/-- info: 'CbfFilterCert.Proofs.isAdmissibleNominal_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.isAdmissibleNominal_sound

/-- info: 'CbfFilterCert.Proofs.lemma2_positive_events_le_2n' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.lemma2_positive_events_le_2n

/-- info: 'CbfFilterCert.Proofs.lemma2_admissible_events_le_n' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.lemma2_admissible_events_le_n

/-- info: 'CbfFilterCert.Proofs.lemma2_finite_events_cap_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.lemma2_finite_events_cap_spec

/-! ### CbfFilterCert/Proofs/VerifiedIntervalGate.lean -/

/-- info: 'CbfFilterCert.Proofs.ivPoint_contains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.ivPoint_contains

/-- info: 'CbfFilterCert.Proofs.ivAdd_contains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.ivAdd_contains

/-- info: 'CbfFilterCert.Proofs.ivNeg_contains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.ivNeg_contains

/-- info: 'CbfFilterCert.Proofs.ivSub_contains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.ivSub_contains

/-- info: 'CbfFilterCert.Proofs.ivMul_contains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.ivMul_contains

/-- info: 'CbfFilterCert.Proofs.ivSumFin_contains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.ivSumFin_contains

/-- info: 'CbfFilterCert.Proofs.ivDot_contains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.ivDot_contains

/-- info: 'CbfFilterCert.Proofs.allSlacksNonnegAux_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.allSlacksNonnegAux_sound

/-- info: 'CbfFilterCert.Proofs.allSlacksNonneg_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.allSlacksNonneg_sound

/-- info: 'CbfFilterCert.Proofs.prop3_eq21_verified_interval_gate_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop3_eq21_verified_interval_gate_sound

/-- info: 'CbfFilterCert.Proofs.prop3_certified_feasible_implies_exact_cbf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop3_certified_feasible_implies_exact_cbf

/-- info: 'CbfFilterCert.Proofs.eq21_certified_infeasible_implies_no_feasible_u' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.eq21_certified_infeasible_implies_no_feasible_u

/-- info: 'CbfFilterCert.Proofs.prop3_eq21_bounds_mutually_exclusive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Proofs.prop3_eq21_bounds_mutually_exclusive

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

/-! ### CbfFilterCert/Spec/VerifiedIntervalGate.lean -/

/-- info: 'CbfFilterCert.Spec.pow10_12_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.Spec.pow10_12_pos

/-! ### CbfFilterCert.lean -/

/-- info: 'CbfFilterCert.cbffiltercert_wire_json_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.cbffiltercert_wire_json_lf_hygiene

/-- info: 'CbfFilterCert.cbffiltercert_frontier_complete_pack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CbfFilterCert.cbffiltercert_frontier_complete_pack
