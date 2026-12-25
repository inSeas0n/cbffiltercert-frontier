/-
  CbfFilterCert.Spec.PointwiseFeasibility — Pillar 1 Models:
  Proposition 1 (Eq. 6), Position + Rate Increment Reduction (Eqs. 7-9),
  and Remark 1 Pre-Clipping Suboptimality Counterexample.
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import CbfFilterCert.Core

namespace CbfFilterCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open CbfFilterCert.Core

/-- Actuator position + discrete rate-limit problem data (arXiv:2611.21075 Section II-B, Eqs. 7-9). -/
structure PosRateProblem (n : Nat) where
  a : Fin n → RatQ
  b : RatQ
  uMin : Fin n → RatQ
  uMax : Fin n → RatQ
  uPrev : Fin n → RatQ
  uNom : Fin n → RatQ
  uDotMin : Fin n → RatQ
  uDotMax : Fin n → RatQ
  w : Fin n → RatQ
  ts : RatQ
  ts_pos : RatQ.lt RatQ.zero ts
  w_pos : ∀ i : Fin n, RatQ.lt RatQ.zero (w i)

/-- Admissible increment lower bound `v_min_i = max(u_min_i - u_prev_i, T_s * u_dot_min_i)` (Eq. 7). -/
def incVMin {n : Nat} (S : PosRateProblem n) (i : Fin n) : RatQ :=
  cbfMax (RatQ.sub (S.uMin i) (S.uPrev i)) (RatQ.mul S.ts (S.uDotMin i))

/-- Admissible increment upper bound `v_max_i = min(u_max_i - u_prev_i, T_s * u_dot_max_i)` (Eq. 7). -/
def incVMax {n : Nat} (S : PosRateProblem n) (i : Fin n) : RatQ :=
  cbfMin (RatQ.sub (S.uMax i) (S.uPrev i)) (RatQ.mul S.ts (S.uDotMax i))

/-- Increment nominal command `v_nom_i = u_nom_i - u_prev_i` (Eq. 9). -/
def incVNom {n : Nat} (S : PosRateProblem n) (i : Fin n) : RatQ :=
  RatQ.sub (S.uNom i) (S.uPrev i)

/-- Increment CBF threshold `b_inc = b - a^T u_prev` (Eq. 8). -/
def incB {n : Nat} (S : PosRateProblem n) : RatQ :=
  RatQ.sub S.b (dotRatQ S.a S.uPrev)

/-- Original position + rate admissibility predicate for `u` (Section II-B). -/
def InPosRateSet {n : Nat} (S : PosRateProblem n) (u : Fin n → RatQ) : Prop :=
  ∀ i : Fin n,
    RatQ.le (S.uMin i) (u i) ∧ RatQ.le (u i) (S.uMax i) ∧
    RatQ.le (RatQ.mul S.ts (S.uDotMin i)) (RatQ.sub (u i) (S.uPrev i)) ∧
    RatQ.le (RatQ.sub (u i) (S.uPrev i)) (RatQ.mul S.ts (S.uDotMax i))

/-- Remark 1 counterexample instance (Witness W1):
    `n = 2`, `a = (1, 1)`, `b = 1`, `U = [0, 1]^2`, `W = (1, 1)`, `u_nom = (-10, 0)`. -/
def remark1Problem : CbfProblem 2 where
  a := fun _ => RatQ.one
  b := RatQ.one
  uMin := fun _ => RatQ.zero
  uMax := fun _ => RatQ.one
  uNom := fun i =>
    match i.val with
    | 0 => RatQ.ofInt (-10)
    | _ => RatQ.zero
  w := fun _ => RatQ.one
  box_valid := fun _ => by decide
  w_pos := fun _ => by decide

/-- True global minimizer `u* = (0, 1)` of `remark1Problem`, achieving `J(u*) = 101/2`. -/
def remark1OptU : Fin 2 → RatQ :=
  fun i =>
    match i.val with
    | 0 => RatQ.zero
    | _ => RatQ.one

/-- Pre-clipped nominal minimizer `u_pc = (1/2, 1/2)` solving `clip(u_nom) = (0, 0)`,
    achieving true objective `J(u_pc) = 221/4 > 101/2`. -/
def remark1PreclipU : Fin 2 → RatQ :=
  fun _ => halfQ

/-- Exact rational `101/2` (optimal objective of `remark1Problem`). -/
def remark1OptCost : RatQ := ⟨101, 2, Nat.zero_lt_succ 1⟩

/-- Exact rational `221/4` (true objective of pre-clipped command `remark1PreclipU`). -/
def remark1PreclipCost : RatQ := ⟨221, 4, Nat.zero_lt_succ 3⟩

end CbfFilterCert.Spec
