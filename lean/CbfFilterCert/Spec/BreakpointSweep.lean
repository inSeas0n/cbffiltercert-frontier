/-
  CbfFilterCert.Spec.BreakpointSweep — Pillar 3 Models:
  Executable Algorithm 1 (Exact-Arithmetic Breakpoint Sweep, arXiv:2611.21075 Section IV)
  with atomic coincident-breakpoint deduplication and finite event tracking.
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import CbfFilterCert.Spec.ScalarDualPath

namespace CbfFilterCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open CbfFilterCert.Core

/-- Result of solving a pointwise input-constrained CBF-QP in exact rational arithmetic. -/
structure CbfSolution (n : Nat) where
  feasible : Bool
  u : Fin n → RatQ
  lam : RatQ
  eventsProcessed : Nat

/-- Insert a breakpoint time into a strictly increasing deduplicated list (merges coincident ties). -/
def insertUniqueSorted (x : RatQ) : List RatQ → List RatQ
  | [] => [x]
  | y :: ys =>
    match RatQ.bltRat x y with
    | true => x :: y :: ys
    | false =>
      match RatQ.beqRat x y with
      | true => y :: ys
      | false => y :: insertUniqueSorted x ys

/-- Build the strictly increasing list of distinct positive breakpoint times from `evs`. -/
def sortUniqueTimes : List BreakpointEvent → List RatQ
  | [] => []
  | e :: es => insertUniqueSorted e.t (sortUniqueTimes es)

/-- Strictly increasing predicate on a sorted list of distinct rational breakpoints. -/
def StrictlyIncreasing : List RatQ → Prop
  | [] => True
  | x :: xs => (∀ y, y ∈ xs → RatQ.lt x y) ∧ StrictlyIncreasing xs

/-- Core Algorithm 1 sweep loop over distinct positive breakpoints `t_0 < t_1 < ...`.
    Coincident breakpoints at `t` are processed atomically via `rightDeriv P t`. -/
def sweepLoop {n : Nat} (P : CbfProblem n) (lam phi s : RatQ) :
    List RatQ → (Fin n → RatQ) × RatQ
  | [] => (alignedVec P, lam)
  | t :: rest =>
    let phiNext := RatQ.add phi (RatQ.mul s (RatQ.sub t lam))
    match RatQ.bltRat RatQ.zero s && RatQ.bleRat P.b phiNext with
    | true =>
      let lamStar := RatQ.add lam (divRaw (RatQ.sub P.b phi) s)
      (dualVec P lamStar, lamStar)
    | false =>
      sweepLoop P t phiNext (rightDeriv P t) rest

/-- **Algorithm 1 (`arXiv:2611.21075` Section IV):** Exact-arithmetic breakpoint sweep CBF filter. -/
def algo1BreakpointSweep {n : Nat} (P : CbfProblem n) : CbfSolution n :=
  let u0 := dualVec P RatQ.zero
  let phi0 := dualPhi P RatQ.zero
  match RatQ.bleRat P.b phi0 with
  | true =>
    { feasible := true, u := u0, lam := RatQ.zero, eventsProcessed := 0 }
  | false =>
    match RatQ.bltRat (maxAuthority P) P.b with
    | true =>
      { feasible := false, u := alignedVec P, lam := RatQ.zero, eventsProcessed := 0 }
    | false =>
      let evs := collectPosEvents P
      let times := sortUniqueTimes evs
      let res := sweepLoop P RatQ.zero phi0 (rightDeriv P RatQ.zero) times
      { feasible := true, u := res.1, lam := res.2, eventsProcessed := evs.length }

end CbfFilterCert.Spec
