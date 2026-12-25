/-
  CbfFilterCert.Spec.SecuritySpec — Tier-1 Normative Declarative Security Specification
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
  Strictly <= 5.0% of project-owned LOC (ConstellationCoreSingle.lean excluded from denominator).
  All predicates are pure declarative propositions over ConstellationCore.RatQ & LinAlg
  (zero `ite` inside Props, zero calls to Tier-2 solver functions in hypotheses).
-/
import Vendor.ConstellationCoreSingle

namespace CbfFilterCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg

/-- Actuator box admissibility `uMin i <= u i <= uMax i` (arXiv:2611.21075 Eq. 3). -/
def InBoxSpec {n : Nat} (uMin uMax u : Fin n → RatQ) : Prop :=
  ∀ i : Fin n, RatQ.le (uMin i) (u i) ∧ RatQ.le (u i) (uMax i)

/-- Pointwise CBF feasibility `u in U` and `a^T u >= b` (arXiv:2611.21075 Eq. 4). -/
def FeasibleCbfSpec {n : Nat} (a uMin uMax : Fin n → RatQ) (b : RatQ) (u : Fin n → RatQ) : Prop :=
  InBoxSpec uMin uMax u ∧
  RatQ.le b (sumFinRatQ (fun i => RatQ.mul (a i) (u i)))

/-- P1 (Prop. 1, Eq. 6): Pointwise feasibility holds iff `b <= M`. -/
def PointwiseFeasibilityIffSpec {n : Nat} (a uMin uMax : Fin n → RatQ) (b M : RatQ) : Prop :=
  (∃ u : Fin n → RatQ, FeasibleCbfSpec a uMin uMax b u) ↔ RatQ.le b M

/-- P1 (Eqs. 7-9): Position + rate increment box preserves feasibility, CBF inequality, and `J`. -/
def IncrementReductionSpec
    (inPosRate inIncBox cbfOrig cbfInc : Prop) (jOrig jInc : RatQ) : Prop :=
  (inIncBox ↔ inPosRate) ∧ (cbfInc ↔ cbfOrig) ∧ RatQ.eqv jInc jOrig

/-- P2 (Lemma 1, Eq. 11): Scalar dual path `phi` is nondecreasing on `[0, infinity)`. -/
def MonotoneDualPathSpec (phi : RatQ → RatQ) : Prop :=
  ∀ l1 l2 : RatQ, RatQ.le RatQ.zero l1 → RatQ.le l1 l2 → RatQ.le (phi l1) (phi l2)

/-- P2 (Lemma 2): Strictly positive events are capped at `<= 2n` (`<= n` when `u_nom in U`). -/
def FiniteEventsCapSpec (n eventCount : Nat) (admissible : Bool) : Prop :=
  (admissible = false ∧ eventCount ≤ 2 * n) ∨ (admissible = true ∧ eventCount ≤ n)

/-- P3 & P4 (Thm. 1 / Prop. 2, Eq. 14): Global optimality and strict uniqueness of `uStar`. -/
def GlobalOptUniqueSpec {n : Nat} (a uMin uMax : Fin n → RatQ) (b : RatQ)
    (obj : (Fin n → RatQ) → RatQ) (uStar : Fin n → RatQ) : Prop :=
  FeasibleCbfSpec a uMin uMax b uStar ∧
  ∀ v : Fin n → RatQ, FeasibleCbfSpec a uMin uMax b v →
    RatQ.le (obj uStar) (obj v) ∧
    ((∃ i : Fin n, ¬ RatQ.eqv (v i) (uStar i)) → RatQ.lt (obj uStar) (obj v))

/-- P4 (Prop. 2, Eq. 17): Every violating pass strictly increases `lambda` and terminates in `<= n`. -/
def MonotoneRedistributionSpec (lamOld lamNew : RatQ) (passes n : Nat) : Prop :=
  RatQ.lt lamOld lamNew ∧ passes ≤ n

/-- P5 (Prop. 3 & Eq. 21): 3-way verified outward-interval gate soundness & mutual exclusivity. -/
def VerifiedGateSoundSpec {n : Nat} (exactRes maxGap : RatQ)
    (exactSlacksLo exactSlacksHi : Fin n → RatQ) (certFeas certInfeas : Prop) : Prop :=
  (certFeas →
    RatQ.le RatQ.zero exactRes ∧
    ∀ i : Fin n, RatQ.le RatQ.zero (exactSlacksLo i) ∧ RatQ.le RatQ.zero (exactSlacksHi i)) ∧
  (certInfeas → RatQ.lt maxGap RatQ.zero) ∧
  ¬ (certFeas ∧ certInfeas)

/-- P5 (Channel-1 Connectome Evergreen CBF): Barrier decay safety `h_next >= (1 - alpha) h_now`. -/
def Channel1BarrierSafeSpec (hNow alpha hNextNom u uMin uMax : RatQ) : Prop :=
  RatQ.le uMin u ∧ RatQ.le u uMax ∧
  RatQ.le (RatQ.mul (RatQ.sub RatQ.one alpha) hNow) (RatQ.add hNextNom u)

end CbfFilterCert.Spec
