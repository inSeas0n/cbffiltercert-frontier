/-
  CbfFilterCert.Spec.ScalarDualPath — Pillar 2 Models:
  Scalar Dual Path, Lagrangian, Breakpoint Events (Eqs. 10-13),
  and Executable Positive-Event Collector (Lemma 2 <= 2n / <= n cap).
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import CbfFilterCert.Core

namespace CbfFilterCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open CbfFilterCert.Core

/-- Dual Lagrangian `L(u, lambda) = J(u) - lambda * (a^T u)` (arXiv:2611.21075 Eq. 10). -/
def dualLagrangian {n : Nat} (P : CbfProblem n) (lam : RatQ) (u : Fin n → RatQ) : RatQ :=
  RatQ.sub (quadObj P.w P.uNom u) (RatQ.mul lam (dotRatQ P.a u))

/-- Strict-convexity quadratic gap `(1/2) * sum_i w_i (v_i - u_i)^2`. -/
def quadGap {n : Nat} (P : CbfProblem n) (v u : Fin n → RatQ) : RatQ :=
  RatQ.mul halfQ (sumFinRatQ (fun i => RatQ.mul (P.w i) (RatQ.sq (RatQ.sub (v i) (u i)))))

/-- Kind of positive dual-path breakpoint event along `lambda > 0`. -/
inductive EventKind where
  | release
  | saturate
  deriving DecidableEq, Repr

/-- Positive breakpoint event at multiplier `t > 0` for coordinate `coord`. -/
structure BreakpointEvent where
  t : RatQ
  kind : EventKind
  slopeDelta : RatQ
  coord : Nat

/-- Strictly positive breakpoint events contributed by a single coordinate `i` (0, 1, or 2 events). -/
def coordPosEvents {n : Nat} (P : CbfProblem n) (i : Fin n) : List BreakpointEvent :=
  match ratSign (P.a i) with
  | RatSign.zero => []
  | RatSign.pos =>
    let relEv :=
      match RatQ.bltRat RatQ.zero (lamRel P i) with
      | true => [{ t := lamRel P i, kind := EventKind.release,
                   slopeDelta := coordSlope P i, coord := i.val }]
      | false => []
    let satEv :=
      match RatQ.bltRat RatQ.zero (lamSat P i) with
      | true => [{ t := lamSat P i, kind := EventKind.saturate,
                   slopeDelta := coordSlope P i, coord := i.val }]
      | false => []
    relEv ++ satEv
  | RatSign.neg =>
    let relEv :=
      match RatQ.bltRat RatQ.zero (lamRel P i) with
      | true => [{ t := lamRel P i, kind := EventKind.release,
                   slopeDelta := coordSlope P i, coord := i.val }]
      | false => []
    let satEv :=
      match RatQ.bltRat RatQ.zero (lamSat P i) with
      | true => [{ t := lamSat P i, kind := EventKind.saturate,
                   slopeDelta := coordSlope P i, coord := i.val }]
      | false => []
    relEv ++ satEv

/-- Collect all strictly positive breakpoint events for indices `< k` (`k <= n`). -/
def collectPosEventsAux {n : Nat} (P : CbfProblem n) :
    (k : Nat) → k ≤ n → List BreakpointEvent
  | 0, _ => []
  | k + 1, hk =>
    collectPosEventsAux P k (Nat.le_of_succ_le hk) ++
      coordPosEvents P ⟨k, hk⟩

/-- All strictly positive release and saturation events of `P` (Eq. 12). -/
def collectPosEvents {n : Nat} (P : CbfProblem n) : List BreakpointEvent :=
  collectPosEventsAux P n (Nat.le_refl n)

/-- Executable check for nominal admissibility `u_nom in U` over indices `< k`. -/
def isAdmissibleNominalAux {n : Nat} (P : CbfProblem n) : (k : Nat) → k ≤ n → Bool
  | 0, _ => true
  | k + 1, hk =>
    let i : Fin n := ⟨k, hk⟩
    RatQ.bleRat (P.uMin i) (P.uNom i) &&
    RatQ.bleRat (P.uNom i) (P.uMax i) &&
    isAdmissibleNominalAux P k (Nat.le_of_succ_le hk)

/-- Executable nominal admissibility check `u_nom in U`. -/
def isAdmissibleNominal {n : Nat} (P : CbfProblem n) : Bool :=
  isAdmissibleNominalAux P n (Nat.le_refl n)

/-- Predicate stating no breakpoint (`lamRel` or `lamSat` for `a_i != 0`) lies strictly in `(l1, l2)`. -/
def NoBreakpointInOpenInterval {n : Nat} (P : CbfProblem n) (l1 l2 : RatQ) : Prop :=
  ∀ i : Fin n, ¬ RatQ.eqv (P.a i) RatQ.zero →
    (¬ (RatQ.lt l1 (lamRel P i) ∧ RatQ.lt (lamRel P i) l2)) ∧
    (¬ (RatQ.lt l1 (lamSat P i) ∧ RatQ.lt (lamSat P i) l2))

end CbfFilterCert.Spec
