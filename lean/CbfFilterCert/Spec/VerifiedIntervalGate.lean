/-
  CbfFilterCert.Spec.VerifiedIntervalGate — Pillar 5 Models:
  - Exact rational interval arithmetic (`RatInterval`) with outward-enclosure operations.
  - Proposition 3 & Eq. (21) 3-way verified acceptance gate
    (`CERTIFIED_FEASIBLE` / `CERTIFIED_INFEASIBLE` / `UNRESOLVED_NUMERICAL`).
  - Section V Witness W2 (float64 sign-flip mirage caught) and Witness W3 (`b = M` honest unresolved).
  - Channel-1 Connectome Evergreen surface-budget CBF filter equivalence (`CF10`).
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import CbfFilterCert.Spec.BreakpointSweep

namespace CbfFilterCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open CbfFilterCert.Core

/-! ### 1. Exact Outward-Enclosure Rational Interval Arithmetic -/

/-- Rigorous closed rational interval `[lo, hi]` with constructive validity `lo <= hi`. -/
structure RatInterval where
  lo : RatQ
  hi : RatQ
  valid : RatQ.le lo hi

/-- Enclosure membership `x in [iv.lo, iv.hi]`. -/
def InInterval (iv : RatInterval) (x : RatQ) : Prop :=
  RatQ.le iv.lo x ∧ RatQ.le x iv.hi

def ivPoint (x : RatQ) : RatInterval :=
  ⟨x, x, RatQ.le_refl x⟩

def ivAdd (a b : RatInterval) : RatInterval :=
  ⟨RatQ.add a.lo b.lo, RatQ.add a.hi b.hi, RatQ.add_le_add a.valid b.valid⟩

def ivNeg (a : RatInterval) : RatInterval :=
  ⟨RatQ.neg a.hi, RatQ.neg a.lo, neg_le_neg a.valid⟩

def ivSub (a b : RatInterval) : RatInterval :=
  ivAdd a (ivNeg b)

def ivMul (a b : RatInterval) : RatInterval :=
  let p1 := RatQ.mul a.lo b.lo
  let p2 := RatQ.mul a.lo b.hi
  let p3 := RatQ.mul a.hi b.lo
  let p4 := RatQ.mul a.hi b.hi
  let lo := cbfMin (cbfMin p1 p2) (cbfMin p3 p4)
  let hi := cbfMax (cbfMax p1 p2) (cbfMax p3 p4)
  ⟨lo, hi,
    RatQ.le_trans (RatQ.le_trans (cbfMin_le_left _ _) (cbfMin_le_left _ _))
      (RatQ.le_trans (le_cbfMax_left _ _) (le_cbfMax_left _ _))⟩

def ivSumFin : {n : Nat} → (Fin n → RatInterval) → RatInterval
  | 0, _ => ivPoint RatQ.zero
  | n + 1, f =>
    ivAdd (ivSumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨n, Nat.lt_succ_self n⟩)

def ivDot {n : Nat} (a u : Fin n → RatInterval) : RatInterval :=
  ivSumFin (fun i => ivMul (a i) (u i))

/-! ### 2. Proposition 3 & Eq. (21) 3-Way Verified Acceptance Gate -/

/-- Three-way verification outcome (`arXiv:2611.21075` Section V-B). -/
inductive VerifyVerdict where
  | certifiedFeasible
  | certifiedInfeasible
  | unresolvedNumerical
  deriving DecidableEq, Repr

/-- Outward-enclosed numerical residuals and box slacks for a candidate `u_hat`. -/
structure VerifiedGateBounds (n : Nat) where
  rLo : RatQ
  rMaxHi : RatQ
  dLoMinus : Fin n → RatQ
  dLoPlus : Fin n → RatQ

/-- Executable check that all `2n` outward lower bounds on actuator slacks are `>= 0`. -/
def allSlacksNonnegAux {n : Nat} (g : VerifiedGateBounds n) : (k : Nat) → k ≤ n → Bool
  | 0, _ => true
  | k + 1, hk =>
    RatQ.bleRat RatQ.zero (g.dLoMinus ⟨k, hk⟩) &&
    RatQ.bleRat RatQ.zero (g.dLoPlus ⟨k, hk⟩) &&
    allSlacksNonnegAux g k (Nat.le_of_succ_le hk)

def allSlacksNonneg {n : Nat} (g : VerifiedGateBounds n) : Bool :=
  allSlacksNonnegAux g n (Nat.le_refl n)

/-- **Proposition 3 & Eq. (21) 3-way verified interval gate:**
    1. `rLo >= 0` and all outward box slacks `>= 0` => `certifiedFeasible`,
    2. else if `rMaxHi < 0` => `certifiedInfeasible`,
    3. else => `unresolvedNumerical` (fail-closed, never accepts a sign-flip mirage!). -/
def verifiedIntervalGate {n : Nat} (g : VerifiedGateBounds n) : VerifyVerdict :=
  match RatQ.bleRat RatQ.zero g.rLo && allSlacksNonneg g with
  | true => VerifyVerdict.certifiedFeasible
  | false =>
    match RatQ.bltRat g.rMaxHi RatQ.zero with
    | true => VerifyVerdict.certifiedInfeasible
    | false => VerifyVerdict.unresolvedNumerical

/-! ### 3. Section V Witnesses W2 (Float64 Mirage) & W3 (`b = M` Honest Unresolved) -/

def pow10_12 : Nat := 1000000000000

theorem pow10_12_pos : 0 < pow10_12 := by decide

/-- Witness W2: naive `fl(a^T u - b) = +1e-12 >= 0` hides exact `R = -5e-12 < 0`,
    caught by outward lower bound `rLo = -8e-12 < 0` (`UNRESOLVED_NUMERICAL`). -/
def w2NaiveFloatRes : RatQ := ⟨1, pow10_12, pow10_12_pos⟩
def w2ExactRes : RatQ := ⟨-5, pow10_12, pow10_12_pos⟩
def w2OutwardRLo : RatQ := ⟨-8, pow10_12, pow10_12_pos⟩
def w2OutwardRMaxHi : RatQ := ⟨2, pow10_12, pow10_12_pos⟩

def w2MirageGate : VerifiedGateBounds 1 where
  rLo := w2OutwardRLo
  rMaxHi := w2OutwardRMaxHi
  dLoMinus := fun _ => RatQ.one
  dLoPlus := fun _ => RatQ.one

/-- Witness W3: exact terminal boundary `b = M` (`R_exact = 0`) with outward enclosure
    `[-1e-12, +1e-12]` is honestly classified as `UNRESOLVED_NUMERICAL`. -/
def w3OutwardLo : RatQ := ⟨-1, pow10_12, pow10_12_pos⟩
def w3OutwardHi : RatQ := ⟨1, pow10_12, pow10_12_pos⟩

def w3TerminalGate : VerifiedGateBounds 1 where
  rLo := w3OutwardLo
  rMaxHi := w3OutwardHi
  dLoMinus := fun _ => RatQ.zero
  dLoPlus := fun _ => RatQ.zero

/-! ### 4. Channel-1 Connectome Evergreen Surface-Budget CBF Safety Filter (`CF10`) -/

/-- Channel-1 Connectome Evergreen discrete barrier state:
    `h_now = S* - S_eff >= 0`, decay `alpha in (0, 1]`, nominal next barrier `h_next_nom`,
    actuation headroom `[uMin, uMax]` containing `0`, pointwise feasible (`b_cbf <= uMax`). -/
structure Channel1EvergreenState where
  hNow : RatQ
  alpha : RatQ
  hNextNom : RatQ
  uMin : RatQ
  uMax : RatQ
  hNow_nonneg : RatQ.le RatQ.zero hNow
  alpha_pos : RatQ.lt RatQ.zero alpha
  alpha_le_one : RatQ.le alpha RatQ.one
  box_valid : RatQ.lt uMin uMax
  uMin_nonpos : RatQ.le uMin RatQ.zero
  uMax_nonneg : RatQ.le RatQ.zero uMax
  feasible_M : RatQ.le (RatQ.sub (RatQ.mul (RatQ.sub RatQ.one alpha) hNow) hNextNom) uMax

/-- Required CBF threshold `b_cbf = (1 - alpha) * h_now - h_next_nom`. -/
def channel1Threshold (S : Channel1EvergreenState) : RatQ :=
  RatQ.sub (RatQ.mul (RatQ.sub RatQ.one S.alpha) S.hNow) S.hNextNom

/-- Closed-form minimally invasive 1D Connectome Evergreen CBF intervention
    `u* = clip(max(0, b_cbf), uMin, uMax)` (`CF10`). -/
def channel1FilterU (S : Channel1EvergreenState) : RatQ :=
  cbfClip (cbfMax RatQ.zero (channel1Threshold S)) S.uMin S.uMax

/-- Exact 1D `CbfProblem 1` encoding of `Channel1EvergreenState` (`a = [1]`, `w = [1]`, `u_nom = [0]`). -/
def channel1AsCbfProblem (S : Channel1EvergreenState) : CbfProblem 1 where
  a := fun _ => RatQ.one
  b := channel1Threshold S
  uMin := fun _ => S.uMin
  uMax := fun _ => S.uMax
  uNom := fun _ => RatQ.zero
  w := fun _ => RatQ.one
  box_valid := fun _ => S.box_valid
  w_pos := fun _ => by decide

end CbfFilterCert.Spec
