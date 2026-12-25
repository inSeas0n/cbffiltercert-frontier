/-
  CbfFilterCert.Spec.SaturationRedistribution — Pillar 4 Models:
  Executable Algorithm 2 (Saturation-Redistribution for admissible u_nom in U,
  arXiv:2611.21075 Section IV-A, Eqs. 15-17, Proposition 2) with exact pass counter.
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import CbfFilterCert.Spec.ScalarDualPath

namespace CbfFilterCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open CbfFilterCert.Core

/-- Result of Algorithm 2 (saturation-redistribution) tracking pass count `<= n`. -/
structure RedistSolution (n : Nat) where
  feasible : Bool
  u : Fin n → RatQ
  lam : RatQ
  passes : Nat

/-- True iff coordinate `i` has `a_i != 0`. -/
def isNonzeroA {n : Nat} (P : CbfProblem n) (i : Fin n) : Bool :=
  match ratSign (P.a i) with
  | RatSign.zero => false
  | RatSign.pos => true
  | RatSign.neg => true

/-- Free-set membership `i in F`: `a_i != 0` and not yet fixed in `S`. -/
def isFreeCoord {n : Nat} (P : CbfProblem n) (satMask : Fin n → Bool) (i : Fin n) : Bool :=
  isNonzeroA P i && !(satMask i)

/-- Free-set slope denominator `D = sum_{i in F} a_i^2 / w_i` (Eq. 15). -/
def freeSlopeSum {n : Nat} (P : CbfProblem n) (satMask : Fin n → Bool) : RatQ :=
  sumFinRatQ (fun i =>
    match isFreeCoord P satMask i with
    | true => coordSlope P i
    | false => RatQ.zero)

/-- Fixed contribution `sum_{i in S} a_i u_bar_i + sum_{i in F} a_i u_nom_i`. -/
def fixedContrib {n : Nat} (P : CbfProblem n) (satMask : Fin n → Bool) : RatQ :=
  sumFinRatQ (fun i =>
    match isNonzeroA P i with
    | false => RatQ.zero
    | true =>
      match satMask i with
      | true => RatQ.mul (P.a i) (alignedVec P i)
      | false => RatQ.mul (P.a i) (P.uNom i))

/-- Trial multiplier `lambda = (b - sum_{i in S} a_i u_bar_i - sum_{i in F} a_i u_nom_i) / D`. -/
def redistTrialLam {n : Nat} (P : CbfProblem n) (satMask : Fin n → Bool) : RatQ :=
  divRaw (RatQ.sub P.b (fixedContrib P satMask)) (freeSlopeSum P satMask)

/-- Aligned-bound violation test for free coordinate `i`: `a_i (u_tilde_i - u_bar_i) > 0`. -/
def isViolatingCoord {n : Nat} (P : CbfProblem n) (satMask : Fin n → Bool)
    (lam : RatQ) (i : Fin n) : Bool :=
  isFreeCoord P satMask i &&
  RatQ.bltRat RatQ.zero (RatQ.mul (P.a i) (RatQ.sub (dualShiftCoord P lam i) (alignedVec P i)))

/-- Boolean test checking whether any index `< k` satisfies `p`. -/
def anyFinAux {n : Nat} (p : Fin n → Bool) : (k : Nat) → k ≤ n → Bool
  | 0, _ => false
  | k + 1, hk => p ⟨k, hk⟩ || anyFinAux p k (Nat.le_of_succ_le hk)

def anyFin {n : Nat} (p : Fin n → Bool) : Bool :=
  anyFinAux p n (Nat.le_refl n)

/-- Count of indices `< k` satisfying `p`. -/
def cbfCountFinAux {n : Nat} (p : Fin n → Bool) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk =>
    (match p ⟨k, hk⟩ with | true => 1 | false => 0) +
      cbfCountFinAux p k (Nat.le_of_succ_le hk)

def cbfCountFin {n : Nat} (p : Fin n → Bool) : Nat :=
  cbfCountFinAux p n (Nat.le_refl n)

/-- Assemble candidate command `u` when `V = empty`: `u_tilde_i` on `F`, `u_bar_i` on `S`, `u_nom_i` on `a_i = 0`. -/
def redistCandidateU {n : Nat} (P : CbfProblem n) (satMask : Fin n → Bool) (lam : RatQ) :
    Fin n → RatQ :=
  fun i =>
    match isNonzeroA P i with
    | false => P.uNom i
    | true =>
      match satMask i with
      | true => alignedVec P i
      | false => dualShiftCoord P lam i

/-- Core Algorithm 2 loop with explicit fuel `fuel <= n`, tracking `passesDone`. -/
def algo2Loop {n : Nat} (P : CbfProblem n) :
    Nat → (Fin n → Bool) → Nat → RedistSolution n
  | 0, _, passesDone =>
    { feasible := true, u := alignedVec P, lam := RatQ.zero, passes := passesDone }
  | fuel + 1, satMask, passesDone =>
    let D := freeSlopeSum P satMask
    match RatQ.beqRat D RatQ.zero with
    | true =>
      { feasible := true, u := alignedVec P, lam := RatQ.zero, passes := passesDone }
    | false =>
      let lam := redistTrialLam P satMask
      let vMask := isViolatingCoord P satMask lam
      match anyFin vMask with
      | false =>
        { feasible := true, u := redistCandidateU P satMask lam, lam := lam,
          passes := passesDone + 1 }
      | true =>
        let satMask' : Fin n → Bool := fun i => satMask i || vMask i
        algo2Loop P fuel satMask' (passesDone + 1)

/-- **Algorithm 2 (`arXiv:2611.21075` Section IV-A):** Exact saturation-redistribution filter
    for admissible nominal inputs `u_nom in U` (`<= n` passes). -/
def algo2SaturationRedistribution {n : Nat} (P : CbfProblem n) : RedistSolution n :=
  match RatQ.bleRat P.b (dotRatQ P.a P.uNom) with
  | true =>
    { feasible := true, u := P.uNom, lam := RatQ.zero, passes := 0 }
  | false =>
    match RatQ.bltRat (maxAuthority P) P.b with
    | true =>
      { feasible := false, u := alignedVec P, lam := RatQ.zero, passes := 0 }
    | false =>
      algo2Loop P n (fun _ => false) 0

/-- Exact Eq. (17) numerator `sum_{i in V} a_i (u_tilde_i - u_bar_i)`. -/
def eq17ViolationExcess {n : Nat} (P : CbfProblem n) (vMask : Fin n → Bool) (lam : RatQ) : RatQ :=
  sumFinRatQ (fun i =>
    match vMask i with
    | true => RatQ.mul (P.a i) (RatQ.sub (dualShiftCoord P lam i) (alignedVec P i))
    | false => RatQ.zero)

end CbfFilterCert.Spec
