/-
  CbfFilterCert.Core — Exact RatQ Algebra, Fin Sums, Box Clipping & CBF Problem Primitives
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Built directly over vendored `ConstellationCore.RatQ` and `ConstellationCore.LinAlg`.
-/
import Vendor.ConstellationCoreSingle
import CbfFilterCert.Spec.SecuritySpec

namespace CbfFilterCert.Core

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open CbfFilterCert.Spec

/-! ### 1. Exact `RatQ` Ring, Order & Division Lemmas (Zero `Classical.choice`, Zero `Quot.sound`) -/

def halfQ : RatQ := ⟨1, 2, Nat.zero_lt_succ 1⟩

def twoQ : RatQ := RatQ.ofInt 2

/-- Constructive sign trichotomy on `RatQ` returning a concrete inductive without choice. -/
inductive RatSign where
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr

def ratSign (a : RatQ) : RatSign :=
  match a.num with
  | Int.ofNat 0 => RatSign.zero
  | Int.ofNat (_ + 1) => RatSign.pos
  | Int.negSucc _ => RatSign.neg

theorem zero_lt_iff (a : RatQ) : RatQ.lt RatQ.zero a ↔ (0 : Int) < a.num := by
  constructor
  · exact RatQ.pos_num_of_zero_lt
  · intro h
    show (0 : Int) * (a.den : Int) < a.num * ((1 : Nat) : Int)
    rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
    exact h

theorem lt_zero_iff (a : RatQ) : RatQ.lt a RatQ.zero ↔ a.num < (0 : Int) := by
  constructor
  · intro h
    have h' : a.num * ((1 : Nat) : Int) < (0 : Int) * (a.den : Int) := h
    rw [Int.natCast_one, Int.mul_one, Int.zero_mul] at h'
    exact h'
  · intro h
    show a.num * ((1 : Nat) : Int) < (0 : Int) * (a.den : Int)
    rw [Int.natCast_one, Int.mul_one, Int.zero_mul]
    exact h

theorem le_zero_iff (a : RatQ) : RatQ.le a RatQ.zero ↔ a.num ≤ (0 : Int) := by
  constructor
  · intro h
    have h' : a.num * ((1 : Nat) : Int) ≤ (0 : Int) * (a.den : Int) := h
    rw [Int.natCast_one, Int.mul_one, Int.zero_mul] at h'
    exact h'
  · intro h
    show a.num * ((1 : Nat) : Int) ≤ (0 : Int) * (a.den : Int)
    rw [Int.natCast_one, Int.mul_one, Int.zero_mul]
    exact h

theorem eqv_zero_iff (a : RatQ) : RatQ.eqv a RatQ.zero ↔ a.num = 0 := by
  constructor
  · intro h
    have h' : a.num * ((1 : Nat) : Int) = (0 : Int) * (a.den : Int) := h
    rw [Int.natCast_one, Int.mul_one, Int.zero_mul] at h'
    exact h'
  · intro h
    show a.num * ((1 : Nat) : Int) = (0 : Int) * (a.den : Int)
    rw [h, Int.zero_mul, Int.zero_mul]

theorem ratSign_zero_iff (a : RatQ) : ratSign a = RatSign.zero ↔ RatQ.eqv a RatQ.zero := by
  rw [eqv_zero_iff]
  unfold ratSign
  cases a.num with
  | ofNat n =>
    cases n with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ k =>
      constructor
      · intro h; cases h
      · intro h; cases h
  | negSucc k =>
    constructor
    · intro h; cases h
    · intro h; cases h

theorem ratSign_pos_iff (a : RatQ) : ratSign a = RatSign.pos ↔ RatQ.lt RatQ.zero a := by
  rw [zero_lt_iff]
  unfold ratSign
  cases a.num with
  | ofNat n =>
    cases n with
    | zero =>
      constructor
      · intro h; cases h
      · intro h; exact False.elim (Int.lt_irrefl 0 h)
    | succ k =>
      constructor
      · intro _; exact Int.ofNat_lt.mpr (Nat.zero_lt_succ k)
      · intro _; rfl
  | negSucc k =>
    constructor
    · intro h; cases h
    · intro h
      exact False.elim (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero k)) h)

theorem ratSign_neg_iff (a : RatQ) : ratSign a = RatSign.neg ↔ RatQ.lt a RatQ.zero := by
  rw [lt_zero_iff]
  unfold ratSign
  cases a.num with
  | ofNat n =>
    cases n with
    | zero =>
      constructor
      · intro h; cases h
      · intro h; exact False.elim (Int.lt_irrefl 0 h)
    | succ k =>
      constructor
      · intro h; cases h
      · intro h
        exact False.elim (Int.not_lt.mpr (Int.natCast_nonneg (k + 1)) h)
  | negSucc k =>
    constructor
    · intro _; exact Int.negSucc_lt_zero k
    · intro _; rfl

theorem bleRat_true_iff (a b : RatQ) : RatQ.bleRat a b = true ↔ RatQ.le a b := by
  unfold RatQ.bleRat
  exact decide_eq_true_iff

theorem bleRat_false_iff (a b : RatQ) : RatQ.bleRat a b = false ↔ RatQ.lt b a := by
  unfold RatQ.bleRat
  constructor
  · intro h
    have hnot : ¬ RatQ.le a b := of_decide_eq_false h
    exact Int.lt_of_not_ge hnot
  · intro h
    exact decide_eq_false (Int.not_le.mpr h)

theorem bltRat_true_iff (a b : RatQ) : RatQ.bltRat a b = true ↔ RatQ.lt a b := by
  unfold RatQ.bltRat
  exact decide_eq_true_iff

theorem bltRat_false_iff (a b : RatQ) : RatQ.bltRat a b = false ↔ RatQ.le b a := by
  unfold RatQ.bltRat
  constructor
  · intro h
    have hnot : ¬ RatQ.lt a b := of_decide_eq_false h
    exact Int.le_of_not_gt hnot
  · intro h
    exact decide_eq_false (Int.not_lt.mpr h)

theorem beqRat_true_iff (a b : RatQ) : RatQ.beqRat a b = true ↔ RatQ.eqv a b := by
  unfold RatQ.beqRat
  exact decide_eq_true_iff

theorem beqRat_false_iff (a b : RatQ) : RatQ.beqRat a b = false ↔ ¬ RatQ.eqv a b := by
  unfold RatQ.beqRat
  exact decide_eq_false_iff_not

theorem lt_of_le_and_ne {a b : RatQ} (hle : RatQ.le a b) (hne : ¬ RatQ.eqv a b) : RatQ.lt a b := by
  cases h : RatQ.bltRat a b with
  | true => exact (bltRat_true_iff a b).mp h
  | false =>
    have hba : RatQ.le b a := (bltRat_false_iff a b).mp h
    exact False.elim (hne (RatQ.le_antisymm_eqv hle hba))

theorem lt_irrefl (a : RatQ) : ¬ RatQ.lt a a := Int.lt_irrefl _

theorem le_of_lt {a b : RatQ} (h : RatQ.lt a b) : RatQ.le a b := Int.le_of_lt h

theorem lt_trans {a b c : RatQ} (hab : RatQ.lt a b) (hbc : RatQ.lt b c) : RatQ.lt a c :=
  RatQ.lt_of_lt_of_le hab (le_of_lt hbc)

theorem not_le_of_lt {a b : RatQ} (h : RatQ.lt a b) : ¬ RatQ.le b a :=
  Int.not_le.mpr h

theorem not_lt_of_le {a b : RatQ} (h : RatQ.le a b) : ¬ RatQ.lt b a :=
  Int.not_lt.mpr h

theorem le_congr {a a' b b' : RatQ} (ha : RatQ.eqv a a') (hb : RatQ.eqv b b')
    (h : RatQ.le a b) : RatQ.le a' b' :=
  RatQ.le_trans (RatQ.le_of_eqv (RatQ.eqv_symm ha)) (RatQ.le_trans h (RatQ.le_of_eqv hb))

theorem lt_congr {a a' b b' : RatQ} (ha : RatQ.eqv a a') (hb : RatQ.eqv b b')
    (h : RatQ.lt a b) : RatQ.lt a' b' :=
  RatQ.lt_of_le_of_lt (RatQ.le_of_eqv (RatQ.eqv_symm ha))
    (RatQ.lt_of_lt_of_le h (RatQ.le_of_eqv hb))

theorem le_congr_iff {a a' b b' : RatQ} (ha : RatQ.eqv a a') (hb : RatQ.eqv b b') :
    RatQ.le a b ↔ RatQ.le a' b' :=
  ⟨le_congr ha hb, le_congr (RatQ.eqv_symm ha) (RatQ.eqv_symm hb)⟩

theorem lt_congr_iff {a a' b b' : RatQ} (ha : RatQ.eqv a a') (hb : RatQ.eqv b b') :
    RatQ.lt a b ↔ RatQ.lt a' b' :=
  ⟨lt_congr ha hb, lt_congr (RatQ.eqv_symm ha) (RatQ.eqv_symm hb)⟩

theorem neg_eqv_congr {a b : RatQ} (h : RatQ.eqv a b) : RatQ.eqv (RatQ.neg a) (RatQ.neg b) := by
  show (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
  rw [Int.neg_mul, Int.neg_mul, h]

theorem neg_le_neg {a b : RatQ} (h : RatQ.le a b) : RatQ.le (RatQ.neg b) (RatQ.neg a) := by
  show (-b.num) * (a.den : Int) ≤ (-a.num) * (b.den : Int)
  rw [Int.neg_mul, Int.neg_mul]
  exact Int.neg_le_neg h

theorem neg_lt_neg {a b : RatQ} (h : RatQ.lt a b) : RatQ.lt (RatQ.neg b) (RatQ.neg a) := by
  show (-b.num) * (a.den : Int) < (-a.num) * (b.den : Int)
  rw [Int.neg_mul, Int.neg_mul]
  exact Int.neg_lt_neg h

theorem neg_neg_eqv (a : RatQ) : RatQ.eqv (RatQ.neg (RatQ.neg a)) a := by
  show (- -a.num) * (a.den : Int) = a.num * (a.den : Int)
  rw [Int.neg_neg]

theorem add_eqv_congr {a a' b b' : RatQ} (ha : RatQ.eqv a a') (hb : RatQ.eqv b b') :
    RatQ.eqv (RatQ.add a b) (RatQ.add a' b') :=
  RatQ.le_antisymm_eqv
    (RatQ.add_le_add (RatQ.le_of_eqv ha) (RatQ.le_of_eqv hb))
    (RatQ.add_le_add (RatQ.le_of_eqv (RatQ.eqv_symm ha)) (RatQ.le_of_eqv (RatQ.eqv_symm hb)))

theorem sub_eqv_congr {a a' b b' : RatQ} (ha : RatQ.eqv a a') (hb : RatQ.eqv b b') :
    RatQ.eqv (RatQ.sub a b) (RatQ.sub a' b') :=
  add_eqv_congr ha (neg_eqv_congr hb)

theorem mul_eqv_congr {a a' b b' : RatQ} (ha : RatQ.eqv a a') (hb : RatQ.eqv b b') :
    RatQ.eqv (RatQ.mul a b) (RatQ.mul a' b') := by
  show (a.num * b.num) * ((a'.den * b'.den : Nat) : Int) =
       (a'.num * b'.num) * ((a.den * b.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  rw [RatQ.int_mul4 a.num b.num (a'.den : Int) (b'.den : Int)]
  rw [RatQ.int_mul4 a'.num b'.num (a.den : Int) (b.den : Int)]
  rw [ha, hb]

theorem sq_eqv_congr {a b : RatQ} (h : RatQ.eqv a b) : RatQ.eqv (RatQ.sq a) (RatQ.sq b) :=
  mul_eqv_congr h h

theorem add_zero_eqv (a : RatQ) : RatQ.eqv (RatQ.add a RatQ.zero) a := by
  show (a.num * ((1 : Nat) : Int) + 0 * (a.den : Int)) * (a.den : Int) =
       a.num * ((a.den * 1 : Nat) : Int)
  rw [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.add_zero, Nat.mul_one]

theorem zero_add_eqv (a : RatQ) : RatQ.eqv (RatQ.add RatQ.zero a) a :=
  RatQ.eqv_trans (RatQ.add_comm_eqv RatQ.zero a) (add_zero_eqv a)

theorem add_assoc_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.add a b) c) (RatQ.add a (RatQ.add b c)) := by
  show ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
        c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * ((b.den * c.den : Nat) : Int) +
        (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
       (((a.den * b.den) * c.den : Nat) : Int)
  rw [Nat.mul_assoc a.den b.den c.den]
  apply congrArg (· * (((a.den * (b.den * c.den)) : Nat) : Int))
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul, Int.add_assoc]
  have h1 : a.num * (b.den : Int) * (c.den : Int) = a.num * ((b.den : Int) * (c.den : Int)) :=
    Int.mul_assoc _ _ _
  have h2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have h3 : c.num * ((a.den : Int) * (b.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
  rw [h1, h2, h3]

theorem add_neg_self_eqv (a : RatQ) : RatQ.eqv (RatQ.add a (RatQ.neg a)) RatQ.zero := by
  show (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * ((1 : Nat) : Int) =
       0 * ((a.den * a.den : Nat) : Int)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem sub_self_eqv (a : RatQ) : RatQ.eqv (RatQ.sub a a) RatQ.zero :=
  add_neg_self_eqv a

theorem mul_one_eqv (a : RatQ) : RatQ.eqv (RatQ.mul a RatQ.one) a := by
  show (a.num * 1) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_one, Nat.mul_one]

theorem one_mul_eqv (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.one a) a :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv RatQ.one a) (mul_one_eqv a)

theorem mul_zero_eqv (a : RatQ) : RatQ.eqv (RatQ.mul a RatQ.zero) RatQ.zero := by
  show (a.num * 0) * ((1 : Nat) : Int) = 0 * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]

theorem zero_mul_eqv (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.zero a) RatQ.zero :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv RatQ.zero a) (mul_zero_eqv a)

theorem mul_assoc_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.mul a b) c) (RatQ.mul a (RatQ.mul b c)) := by
  show (a.num * b.num * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
  rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]

theorem mul_neg_eqv (a b : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.neg b)) (RatQ.neg (RatQ.mul a b)) := by
  show (a.num * (-b.num)) * ((a.den * b.den : Nat) : Int) =
       (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.mul_neg]

theorem neg_mul_eqv (a b : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.neg a) b) (RatQ.neg (RatQ.mul a b)) := by
  show ((-a.num) * b.num) * ((a.den * b.den : Nat) : Int) =
       (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_mul]

theorem mul_add_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.add b c)) (RatQ.add (RatQ.mul a b) (RatQ.mul a c)) := by
  show (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) *
       (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
       (a.num * b.num * ((a.den * c.den : Nat) : Int) +
        a.num * c.num * ((a.den * b.den : Nat) : Int)) *
       ((a.den * (b.den * c.den) : Nat) : Int)
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  have h1 :
      a.num * (b.num * (c.den : Int)) *
        (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int))) =
      a.num * b.num * ((a.den : Int) * (c.den : Int)) *
        ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    rw [← Int.mul_assoc a.num b.num (c.den : Int)]
    rw [Int.mul_assoc (a.num * b.num) (c.den : Int)]
    rw [Int.mul_assoc (a.num * b.num) ((a.den : Int) * (c.den : Int))]
    apply congrArg ((a.num * b.num) * ·)
    rw [Int.mul_comm ((a.den : Int) * (b.den : Int)) ((a.den : Int) * (c.den : Int))]
    rw [← Int.mul_assoc (c.den : Int) ((a.den : Int) * (c.den : Int))]
    rw [Int.mul_comm (c.den : Int) ((a.den : Int) * (c.den : Int))]
    rw [Int.mul_assoc ((a.den : Int) * (c.den : Int)) (c.den : Int)]
    apply congrArg (((a.den : Int) * (c.den : Int)) * ·)
    rw [Int.mul_comm (c.den : Int) ((a.den : Int) * (b.den : Int)), Int.mul_assoc]
  have h2 :
      a.num * (c.num * (b.den : Int)) *
        (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int))) =
      a.num * c.num * ((a.den : Int) * (b.den : Int)) *
        ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    rw [← Int.mul_assoc a.num c.num (b.den : Int)]
    rw [Int.mul_assoc (a.num * c.num) (b.den : Int)]
    rw [Int.mul_assoc (a.num * c.num) ((a.den : Int) * (b.den : Int))]
    apply congrArg ((a.num * c.num) * ·)
    rw [← Int.mul_assoc (b.den : Int) ((a.den : Int) * (b.den : Int))]
    rw [Int.mul_comm (b.den : Int) ((a.den : Int) * (b.den : Int))]
    rw [Int.mul_assoc ((a.den : Int) * (b.den : Int)) (b.den : Int)]
    apply congrArg (((a.den : Int) * (b.den : Int)) * ·)
    rw [Int.mul_left_comm (b.den : Int) (a.den : Int) (c.den : Int)]
  rw [h1, h2]

theorem add_mul_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.add a b) c) (RatQ.add (RatQ.mul a c) (RatQ.mul b c)) := by
  have h1 := RatQ.mul_comm_eqv (RatQ.add a b) c
  have h2 := mul_add_eqv c a b
  have h3 := add_eqv_congr (RatQ.mul_comm_eqv c a) (RatQ.mul_comm_eqv c b)
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 h3)

theorem mul_sub_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.sub b c)) (RatQ.sub (RatQ.mul a b) (RatQ.mul a c)) :=
  RatQ.eqv_trans (mul_add_eqv a b (RatQ.neg c))
    (add_eqv_congr (RatQ.eqv_refl _) (mul_neg_eqv a c))

theorem sub_mul_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.sub a b) c) (RatQ.sub (RatQ.mul a c) (RatQ.mul b c)) :=
  RatQ.eqv_trans (add_mul_eqv a (RatQ.neg b) c)
    (add_eqv_congr (RatQ.eqv_refl _) (neg_mul_eqv b c))

theorem neg_add_eqv (a b : RatQ) :
    RatQ.eqv (RatQ.neg (RatQ.add a b)) (RatQ.add (RatQ.neg a) (RatQ.neg b)) := by
  show (-(a.num * (b.den : Int) + b.num * (a.den : Int))) * ((a.den * b.den : Nat) : Int) =
       ((-a.num) * (b.den : Int) + (-b.num) * (a.den : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_add, Int.neg_mul, Int.neg_mul]

theorem sub_nonneg_iff (a b : RatQ) : RatQ.le RatQ.zero (RatQ.sub a b) ↔ RatQ.le b a := by
  rw [RatQ.zero_le_iff]
  show (0 : Int) ≤ a.num * (b.den : Int) + (-b.num) * (a.den : Int) ↔
       b.num * (a.den : Int) ≤ a.num * (b.den : Int)
  rw [Int.neg_mul, ← Int.sub_eq_add_neg]
  exact Int.sub_nonneg

theorem sub_pos_iff (a b : RatQ) : RatQ.lt RatQ.zero (RatQ.sub a b) ↔ RatQ.lt b a := by
  rw [zero_lt_iff]
  show (0 : Int) < a.num * (b.den : Int) + (-b.num) * (a.den : Int) ↔
       b.num * (a.den : Int) < a.num * (b.den : Int)
  rw [Int.neg_mul, ← Int.sub_eq_add_neg]
  exact Int.sub_pos

theorem sub_eqv_zero_iff (a b : RatQ) : RatQ.eqv (RatQ.sub a b) RatQ.zero ↔ RatQ.eqv a b := by
  rw [eqv_zero_iff]
  show a.num * (b.den : Int) + (-b.num) * (a.den : Int) = 0 ↔
       a.num * (b.den : Int) = b.num * (a.den : Int)
  rw [Int.neg_mul, ← Int.sub_eq_add_neg]
  exact Int.sub_eq_zero

theorem add_le_add_left_iff {a b c : RatQ} :
    RatQ.le (RatQ.add c a) (RatQ.add c b) ↔ RatQ.le a b := by
  constructor
  · intro h
    have hneg := RatQ.add_le_add (RatQ.le_refl (RatQ.neg c)) h
    have hl : RatQ.eqv (RatQ.add (RatQ.neg c) (RatQ.add c a)) a := by
      have h1 := RatQ.eqv_symm (add_assoc_eqv (RatQ.neg c) c a)
      have h2 := add_eqv_congr (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg c) c) (add_neg_self_eqv c))
        (RatQ.eqv_refl a)
      exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (zero_add_eqv a))
    have hr : RatQ.eqv (RatQ.add (RatQ.neg c) (RatQ.add c b)) b := by
      have h1 := RatQ.eqv_symm (add_assoc_eqv (RatQ.neg c) c b)
      have h2 := add_eqv_congr (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg c) c) (add_neg_self_eqv c))
        (RatQ.eqv_refl b)
      exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (zero_add_eqv b))
    exact le_congr hl hr hneg
  · intro h
    exact RatQ.add_le_add (RatQ.le_refl c) h

theorem add_lt_add_of_lt_of_le {a b c d : RatQ} (hab : RatQ.lt a b) (hcd : RatQ.le c d) :
    RatQ.lt (RatQ.add a c) (RatQ.add b d) := by
  have h1 : RatQ.lt RatQ.zero (RatQ.sub b a) := (sub_pos_iff b a).mpr hab
  have h2 : RatQ.le RatQ.zero (RatQ.sub d c) := (sub_nonneg_iff d c).mpr hcd
  have hsum : RatQ.lt RatQ.zero (RatQ.add (RatQ.sub b a) (RatQ.sub d c)) := by
    have h0 : RatQ.lt (RatQ.sub d c) (RatQ.add (RatQ.sub d c) (RatQ.sub b a)) :=
      RatQ.lt_add_of_pos_right (RatQ.sub d c) (RatQ.sub b a) h1
    exact RatQ.lt_of_le_of_lt h2
      (lt_congr (RatQ.eqv_refl _) (RatQ.add_comm_eqv _ _) h0)
  have heq : RatQ.eqv (RatQ.sub (RatQ.add b d) (RatQ.add a c))
                      (RatQ.add (RatQ.sub b a) (RatQ.sub d c)) := by
    unfold RatQ.sub
    have hna := add_eqv_congr (RatQ.eqv_refl (RatQ.add b d)) (neg_add_eqv a c)
    -- (b + d) + (-a + -c) = (b + -a) + (d + -c)
    have hrearr :
        RatQ.eqv (RatQ.add (RatQ.add b d) (RatQ.add (RatQ.neg a) (RatQ.neg c)))
                 (RatQ.add (RatQ.add b (RatQ.neg a)) (RatQ.add d (RatQ.neg c))) := by
      have s1 := add_assoc_eqv b d (RatQ.add (RatQ.neg a) (RatQ.neg c))
      have s2 := add_eqv_congr (RatQ.eqv_refl b)
        (RatQ.eqv_symm (add_assoc_eqv d (RatQ.neg a) (RatQ.neg c)))
      have s3 := add_eqv_congr (RatQ.eqv_refl b)
        (add_eqv_congr (RatQ.add_comm_eqv d (RatQ.neg a)) (RatQ.eqv_refl (RatQ.neg c)))
      have s4 := add_eqv_congr (RatQ.eqv_refl b)
        (add_assoc_eqv (RatQ.neg a) d (RatQ.neg c))
      have s5 := RatQ.eqv_symm (add_assoc_eqv b (RatQ.neg a) (RatQ.add d (RatQ.neg c)))
      exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 (RatQ.eqv_trans s4 s5)))
    exact RatQ.eqv_trans hna hrearr
  exact (sub_pos_iff (RatQ.add b d) (RatQ.add a c)).mp
    (lt_congr (RatQ.eqv_refl RatQ.zero) (RatQ.eqv_symm heq) hsum)

theorem add_lt_add_of_le_of_lt {a b c d : RatQ} (hab : RatQ.le a b) (hcd : RatQ.lt c d) :
    RatQ.lt (RatQ.add a c) (RatQ.add b d) :=
  lt_congr (RatQ.add_comm_eqv c a) (RatQ.add_comm_eqv d b) (add_lt_add_of_lt_of_le hcd hab)

theorem mul_pos {a b : RatQ} (ha : RatQ.lt RatQ.zero a) (hb : RatQ.lt RatQ.zero b) :
    RatQ.lt RatQ.zero (RatQ.mul a b) := by
  rw [zero_lt_iff] at ha hb ⊢
  exact RatQ.int_mul_pos ha hb

theorem mul_lt_mul_of_pos_left {a b c : RatQ} (h : RatQ.lt a b) (hc : RatQ.lt RatQ.zero c) :
    RatQ.lt (RatQ.mul c a) (RatQ.mul c b) := by
  have hcnum : (0 : Int) < c.num := (zero_lt_iff c).mp hc
  show (c.num * a.num) * ((c.den * b.den : Nat) : Int) <
       (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  have hcf : (0 : Int) < c.num * (c.den : Int) := RatQ.int_mul_pos hcnum (RatQ.den_int_pos c)
  have hm := Int.mul_lt_mul_of_pos_left h hcf
  rw [RatQ.int_mul4 c.num a.num (c.den : Int) (b.den : Int),
      RatQ.int_mul4 c.num b.num (c.den : Int) (a.den : Int)]
  exact hm

theorem mul_lt_mul_of_pos_right {a b c : RatQ} (h : RatQ.lt a b) (hc : RatQ.lt RatQ.zero c) :
    RatQ.lt (RatQ.mul a c) (RatQ.mul b c) :=
  lt_congr (RatQ.mul_comm_eqv c a) (RatQ.mul_comm_eqv c b) (mul_lt_mul_of_pos_left h hc)

theorem mul_le_mul_of_nonpos_left {a b c : RatQ} (h : RatQ.le a b) (hc : RatQ.le c RatQ.zero) :
    RatQ.le (RatQ.mul c b) (RatQ.mul c a) := by
  have hnc : RatQ.le RatQ.zero (RatQ.neg c) := by
    have h0 := neg_le_neg hc
    exact le_congr (by show (-0 : Int) * 1 = 0 * 1; rfl) (RatQ.eqv_refl _) h0
  have hm := RatQ.mul_le_mul_of_nonneg_left h hnc
  have hnl := neg_le_neg hm
  have hleft : RatQ.eqv (RatQ.neg (RatQ.mul (RatQ.neg c) b)) (RatQ.mul c b) :=
    RatQ.eqv_trans (neg_eqv_congr (neg_mul_eqv c b)) (neg_neg_eqv _)
  have hright : RatQ.eqv (RatQ.neg (RatQ.mul (RatQ.neg c) a)) (RatQ.mul c a) :=
    RatQ.eqv_trans (neg_eqv_congr (neg_mul_eqv c a)) (neg_neg_eqv _)
  exact le_congr hleft hright hnl

theorem mul_lt_mul_of_neg_left {a b c : RatQ} (h : RatQ.lt a b) (hc : RatQ.lt c RatQ.zero) :
    RatQ.lt (RatQ.mul c b) (RatQ.mul c a) := by
  have hnc : RatQ.lt RatQ.zero (RatQ.neg c) := by
    have h0 := neg_lt_neg hc
    exact lt_congr (by show (-0 : Int) * 1 = 0 * 1; rfl) (RatQ.eqv_refl _) h0
  have hm := mul_lt_mul_of_pos_left h hnc
  have hnl := neg_lt_neg hm
  have hleft : RatQ.eqv (RatQ.neg (RatQ.mul (RatQ.neg c) b)) (RatQ.mul c b) :=
    RatQ.eqv_trans (neg_eqv_congr (neg_mul_eqv c b)) (neg_neg_eqv _)
  have hright : RatQ.eqv (RatQ.neg (RatQ.mul (RatQ.neg c) a)) (RatQ.mul c a) :=
    RatQ.eqv_trans (neg_eqv_congr (neg_mul_eqv c a)) (neg_neg_eqv _)
  exact lt_congr hleft hright hnl

theorem sq_pos_of_ne_zero {a : RatQ} (ha : ¬ RatQ.eqv a RatQ.zero) :
    RatQ.lt RatQ.zero (RatQ.sq a) := by
  cases hs : ratSign a with
  | zero => exact False.elim (ha ((ratSign_zero_iff a).mp hs))
  | pos =>
    have hp := (ratSign_pos_iff a).mp hs
    exact mul_pos hp hp
  | neg =>
    have hn := (ratSign_neg_iff a).mp hs
    have hnp : RatQ.lt RatQ.zero (RatQ.neg a) :=
      lt_congr (by show (-0 : Int) * 1 = 0 * 1; rfl) (RatQ.eqv_refl _) (neg_lt_neg hn)
    have hp := mul_pos hnp hnp
    have heq : RatQ.eqv (RatQ.mul (RatQ.neg a) (RatQ.neg a)) (RatQ.sq a) :=
      RatQ.eqv_trans (neg_mul_eqv a (RatQ.neg a))
        (RatQ.eqv_trans (neg_eqv_congr (mul_neg_eqv a a)) (neg_neg_eqv (RatQ.sq a)))
    exact lt_congr (RatQ.eqv_refl RatQ.zero) heq hp

theorem divPos_mul_cancel (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.mul (RatQ.divPos a b hb) b) a := by
  have hbnum : (0 : Int) < b.num := RatQ.pos_num_of_zero_lt hb
  have htoNat : ((b.num.toNat : Nat) : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hbnum)
  show (a.num * (b.den : Int) * b.num) * (a.den : Int) =
       a.num * (((a.den * b.num.toNat) * b.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, htoNat]
  rw [Int.mul_assoc a.num (b.den : Int) b.num, Int.mul_comm (b.den : Int) b.num]
  rw [Int.mul_assoc a.num (b.num * (b.den : Int)) (a.den : Int)]
  apply congrArg (a.num * ·)
  rw [Int.mul_comm (b.num * (b.den : Int)) (a.den : Int), ← Int.mul_assoc]

theorem mul_divPos_cancel (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.mul b (RatQ.divPos a b hb)) a :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv b _) (divPos_mul_cancel a b hb)

theorem divPos_eqv_congr {a a' b b' : RatQ} (ha : RatQ.eqv a a') (hb : RatQ.eqv b b')
    (hbp : RatQ.lt RatQ.zero b) (hb'p : RatQ.lt RatQ.zero b') :
    RatQ.eqv (RatQ.divPos a b hbp) (RatQ.divPos a' b' hb'p) := by
  have h1 : RatQ.eqv (RatQ.mul (RatQ.divPos a b hbp) b) (RatQ.mul (RatQ.divPos a' b' hb'p) b) := by
    have hl := divPos_mul_cancel a b hbp
    have hr := RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl _) hb) (divPos_mul_cancel a' b' hb'p)
    exact RatQ.eqv_trans hl (RatQ.eqv_trans ha (RatQ.eqv_symm hr))
  -- Cancel positive b
  have hbn : (0 : Int) < b.num := RatQ.pos_num_of_zero_lt hbp
  have hbne : b.num ≠ 0 := Int.ne_of_gt hbn
  have hbdne : (b.den : Int) ≠ 0 := Int.ne_of_gt (RatQ.den_int_pos b)
  have hprod : b.num * (b.den : Int) ≠ 0 := Int.ne_of_gt (RatQ.int_mul_pos hbn (RatQ.den_int_pos b))
  have hraw :
      ((RatQ.divPos a b hbp).num * ((RatQ.divPos a' b' hb'p).den : Int)) * (b.num * (b.den : Int)) =
      ((RatQ.divPos a' b' hb'p).num * ((RatQ.divPos a b hbp).den : Int)) * (b.num * (b.den : Int)) := by
    have hm : ((RatQ.divPos a b hbp).num * b.num) *
              (((RatQ.divPos a' b' hb'p).den * b.den : Nat) : Int) =
              ((RatQ.divPos a' b' hb'p).num * b.num) *
              (((RatQ.divPos a b hbp).den * b.den : Nat) : Int) := h1
    rw [Int.natCast_mul, Int.natCast_mul] at hm
    rw [RatQ.int_mul4 (RatQ.divPos a b hbp).num b.num
          ((RatQ.divPos a' b' hb'p).den : Int) (b.den : Int)] at hm
    rw [RatQ.int_mul4 (RatQ.divPos a' b' hb'p).num b.num
          ((RatQ.divPos a b hbp).den : Int) (b.den : Int)] at hm
    exact hm
  exact Int.eq_of_mul_eq_mul_right hprod hraw

/-- Total executable division `a / b` returning `zero` if `b.num = 0`, exact `a / b` otherwise. -/
def divRaw (a b : RatQ) : RatQ :=
  match b.num with
  | Int.ofNat 0 => RatQ.zero
  | Int.ofNat (k + 1) =>
    ⟨a.num * (b.den : Int), a.den * (k + 1), Nat.mul_pos a.den_pos (Nat.zero_lt_succ k)⟩
  | Int.negSucc k =>
    ⟨-(a.num * (b.den : Int)), a.den * (k + 1), Nat.mul_pos a.den_pos (Nat.zero_lt_succ k)⟩

theorem divRaw_mul_cancel (a b : RatQ) (hb : ¬ RatQ.eqv b RatQ.zero) :
    RatQ.eqv (RatQ.mul (divRaw a b) b) a := by
  have hbn : b.num ≠ 0 := fun h => hb ((eqv_zero_iff b).mpr h)
  unfold divRaw
  cases hn : b.num with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hbn hn)
    | succ k =>
      show (a.num * (b.den : Int) * b.num) * (a.den : Int) =
           a.num * (((a.den * (k + 1)) * b.den : Nat) : Int)
      have hcast : Int.ofNat (k + 1) = ((k + 1 : Nat) : Int) := rfl
      rw [hn, hcast, Int.natCast_mul, Int.natCast_mul]
      rw [Int.mul_assoc a.num (b.den : Int) ((k + 1 : Nat) : Int),
          Int.mul_comm (b.den : Int) ((k + 1 : Nat) : Int)]
      rw [Int.mul_assoc a.num (((k + 1 : Nat) : Int) * (b.den : Int)) (a.den : Int)]
      apply congrArg (a.num * ·)
      rw [Int.mul_comm (((k + 1 : Nat) : Int) * (b.den : Int)) (a.den : Int), ← Int.mul_assoc]
  | negSucc k =>
    show (-(a.num * (b.den : Int)) * b.num) * (a.den : Int) =
         a.num * (((a.den * (k + 1)) * b.den : Nat) : Int)
    have hneg : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
    rw [hn, hneg, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [Int.natCast_mul, Int.natCast_mul]
    rw [Int.mul_assoc a.num (b.den : Int) ((k + 1 : Nat) : Int),
        Int.mul_comm (b.den : Int) ((k + 1 : Nat) : Int)]
    rw [Int.mul_assoc a.num (((k + 1 : Nat) : Int) * (b.den : Int)) (a.den : Int)]
    apply congrArg (a.num * ·)
    rw [Int.mul_comm (((k + 1 : Nat) : Int) * (b.den : Int)) (a.den : Int), ← Int.mul_assoc]

theorem mul_divRaw_cancel (a b : RatQ) (hb : ¬ RatQ.eqv b RatQ.zero) :
    RatQ.eqv (RatQ.mul b (divRaw a b)) a :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv b _) (divRaw_mul_cancel a b hb)

theorem divRaw_eqv_divPos (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (divRaw a b) (RatQ.divPos a b hb) := by
  cases b with
  | mk bn bd bdp =>
    have hbn : (0 : Int) < bn := RatQ.pos_num_of_zero_lt hb
    cases bn with
    | ofNat n =>
      cases n with
      | zero => exact False.elim (Int.lt_irrefl 0 hbn)
      | succ k =>
        show (a.num * (bd : Int)) * ((a.den * Int.toNat (Int.ofNat (k + 1)) : Nat) : Int) =
             (a.num * (bd : Int)) * ((a.den * (k + 1) : Nat) : Int)
        rfl
    | negSucc k =>
      exact False.elim (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero k)) hbn)

theorem eqv_of_mul_right_eqv {x y c : RatQ} (hc : ¬ RatQ.eqv c RatQ.zero)
    (hmul : RatQ.eqv (RatQ.mul x c) (RatQ.mul y c)) : RatQ.eqv x y := by
  have hcn : c.num ≠ 0 := fun hz => hc ((eqv_zero_iff c).mpr hz)
  have hprod_nz : c.num * (c.den : Int) ≠ 0 := fun hz =>
    match Int.mul_eq_zero.mp hz with
    | Or.inl h => hcn h
    | Or.inr h => Int.ne_of_gt (RatQ.den_int_pos c) h
  have hm' : (x.num * c.num) * ((y.den * c.den : Nat) : Int) =
             (y.num * c.num) * ((x.den * c.den : Nat) : Int) := hmul
  rw [Int.natCast_mul, Int.natCast_mul] at hm'
  rw [RatQ.int_mul4 x.num c.num (y.den : Int) (c.den : Int)] at hm'
  rw [RatQ.int_mul4 y.num c.num (x.den : Int) (c.den : Int)] at hm'
  exact Int.eq_of_mul_eq_mul_right hprod_nz hm'

theorem divRaw_eqv_congr {a a' b b' : RatQ} (ha : RatQ.eqv a a') (hb : RatQ.eqv b b')
    (hbnz : ¬ RatQ.eqv b RatQ.zero) : RatQ.eqv (divRaw a b) (divRaw a' b') := by
  have hb'nz : ¬ RatQ.eqv b' RatQ.zero := fun hz => hbnz (RatQ.eqv_trans hb hz)
  have hm1 := divRaw_mul_cancel a b hbnz
  have hm2 := RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl (divRaw a' b')) hb)
    (divRaw_mul_cancel a' b' hb'nz)
  exact eqv_of_mul_right_eqv hbnz (RatQ.eqv_trans hm1 (RatQ.eqv_trans ha (RatQ.eqv_symm hm2)))

theorem divRaw_pos_of_pos_pos {a b : RatQ} (ha : RatQ.lt RatQ.zero a) (hb : RatQ.lt RatQ.zero b) :
    RatQ.lt RatQ.zero (divRaw a b) := by
  have ha' : (0 : Int) < a.num := (zero_lt_iff a).mp ha
  have hb' : (0 : Int) < b.num := (zero_lt_iff b).mp hb
  rw [zero_lt_iff]
  unfold divRaw
  cases hn : b.num with
  | ofNat n =>
    cases n with
    | zero => rw [hn] at hb'; exact False.elim (Int.lt_irrefl 0 hb')
    | succ k => exact RatQ.int_mul_pos ha' (RatQ.den_int_pos b)
  | negSucc k =>
    rw [hn] at hb'
    exact False.elim (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero k)) hb')

theorem divRaw_nonneg_of_nonneg_pos {a b : RatQ} (ha : RatQ.le RatQ.zero a)
    (hb : RatQ.lt RatQ.zero b) : RatQ.le RatQ.zero (divRaw a b) := by
  have ha' : (0 : Int) ≤ a.num := (RatQ.zero_le_iff a).mp ha
  have hb' : (0 : Int) < b.num := (zero_lt_iff b).mp hb
  rw [RatQ.zero_le_iff]
  unfold divRaw
  cases hn : b.num with
  | ofNat n =>
    cases n with
    | zero => rw [hn] at hb'; exact False.elim (Int.lt_irrefl 0 hb')
    | succ k => exact RatQ.int_mul_nonneg ha' (RatQ.den_int_nonneg b)
  | negSucc k =>
    rw [hn] at hb'
    exact False.elim (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero k)) hb')

theorem divRaw_le_iff_of_pos {a b c : RatQ} (hb : RatQ.lt RatQ.zero b) :
    RatQ.le (divRaw a b) c ↔ RatQ.le a (RatQ.mul c b) := by
  have hbnz : ¬ RatQ.eqv b RatQ.zero := fun hz =>
    lt_irrefl RatQ.zero (lt_congr (RatQ.eqv_refl _) hz hb)
  have hcancel := divRaw_mul_cancel a b hbnz
  constructor
  · intro h
    have hm := RatQ.mul_le_mul_of_nonneg_right h (le_of_lt hb)
    exact le_congr hcancel (RatQ.eqv_refl _) hm
  · intro h
    cases hdec : RatQ.bleRat (divRaw a b) c with
    | true => exact (bleRat_true_iff _ _).mp hdec
    | false =>
      have hgt : RatQ.lt c (divRaw a b) := (bleRat_false_iff _ _).mp hdec
      have hm := mul_lt_mul_of_pos_right hgt hb
      have hgt' : RatQ.lt (RatQ.mul c b) a := lt_congr (RatQ.eqv_refl _) hcancel hm
      exact False.elim (not_le_of_lt hgt' h)

theorem le_divRaw_iff_of_pos {a b c : RatQ} (hb : RatQ.lt RatQ.zero b) :
    RatQ.le c (divRaw a b) ↔ RatQ.le (RatQ.mul c b) a := by
  have hbnz : ¬ RatQ.eqv b RatQ.zero := fun hz =>
    lt_irrefl RatQ.zero (lt_congr (RatQ.eqv_refl _) hz hb)
  have hcancel := divRaw_mul_cancel a b hbnz
  constructor
  · intro h
    have hm := RatQ.mul_le_mul_of_nonneg_right h (le_of_lt hb)
    exact le_congr (RatQ.eqv_refl _) hcancel hm
  · intro h
    cases hdec : RatQ.bleRat c (divRaw a b) with
    | true => exact (bleRat_true_iff _ _).mp hdec
    | false =>
      have hgt : RatQ.lt (divRaw a b) c := (bleRat_false_iff _ _).mp hdec
      have hm := mul_lt_mul_of_pos_right hgt hb
      have hgt' : RatQ.lt a (RatQ.mul c b) := lt_congr hcancel (RatQ.eqv_refl _) hm
      exact False.elim (not_le_of_lt hgt' h)

theorem divRaw_lt_iff_of_pos {a b c : RatQ} (hb : RatQ.lt RatQ.zero b) :
    RatQ.lt (divRaw a b) c ↔ RatQ.lt a (RatQ.mul c b) := by
  have hbnz : ¬ RatQ.eqv b RatQ.zero := fun hz =>
    lt_irrefl RatQ.zero (lt_congr (RatQ.eqv_refl _) hz hb)
  have hcancel := divRaw_mul_cancel a b hbnz
  constructor
  · intro h
    exact lt_congr hcancel (RatQ.eqv_refl _) (mul_lt_mul_of_pos_right h hb)
  · intro h
    cases hdec : RatQ.bltRat (divRaw a b) c with
    | true => exact (bltRat_true_iff _ _).mp hdec
    | false =>
      have hge : RatQ.le c (divRaw a b) := (bltRat_false_iff _ _).mp hdec
      have hm := RatQ.mul_le_mul_of_nonneg_right hge (le_of_lt hb)
      have hge' : RatQ.le (RatQ.mul c b) a := le_congr (RatQ.eqv_refl _) hcancel hm
      exact False.elim (not_lt_of_le hge' h)

theorem divRaw_sub_eqv {a b d : RatQ} (hd : ¬ RatQ.eqv d RatQ.zero) :
    RatQ.eqv (RatQ.sub (divRaw a d) (divRaw b d)) (divRaw (RatQ.sub a b) d) := by
  -- Show both times d are eqv to a - b, then cancel nonzero d
  have h1 : RatQ.eqv (RatQ.mul (RatQ.sub (divRaw a d) (divRaw b d)) d) (RatQ.sub a b) :=
    RatQ.eqv_trans (sub_mul_eqv _ _ _)
      (sub_eqv_congr (divRaw_mul_cancel a d hd) (divRaw_mul_cancel b d hd))
  have h2 : RatQ.eqv (RatQ.mul (divRaw (RatQ.sub a b) d) d) (RatQ.sub a b) :=
    divRaw_mul_cancel (RatQ.sub a b) d hd
  have hmul : RatQ.eqv (RatQ.mul (RatQ.sub (divRaw a d) (divRaw b d)) d)
                       (RatQ.mul (divRaw (RatQ.sub a b) d) d) :=
    RatQ.eqv_trans h1 (RatQ.eqv_symm h2)
  have hdn : d.num ≠ 0 := fun hz => hd ((eqv_zero_iff d).mpr hz)
  have hdd : (d.den : Int) ≠ 0 := Int.ne_of_gt (RatQ.den_int_pos d)
  have hprod : d.num * (d.den : Int) ≠ 0 := fun hz =>
    match Int.mul_eq_zero.mp hz with
    | Or.inl h => hdn h
    | Or.inr h => hdd h
  have hraw :
      ((RatQ.sub (divRaw a d) (divRaw b d)).num * ((divRaw (RatQ.sub a b) d).den : Int)) *
        (d.num * (d.den : Int)) =
      ((divRaw (RatQ.sub a b) d).num * ((RatQ.sub (divRaw a d) (divRaw b d)).den : Int)) *
        (d.num * (d.den : Int)) := by
    have hm :
        ((RatQ.sub (divRaw a d) (divRaw b d)).num * d.num) *
          (((divRaw (RatQ.sub a b) d).den * d.den : Nat) : Int) =
        ((divRaw (RatQ.sub a b) d).num * d.num) *
          (((RatQ.sub (divRaw a d) (divRaw b d)).den * d.den : Nat) : Int) := hmul
    rw [Int.natCast_mul, Int.natCast_mul] at hm
    rw [RatQ.int_mul4 _ d.num ((divRaw (RatQ.sub a b) d).den : Int) (d.den : Int)] at hm
    rw [RatQ.int_mul4 _ d.num ((RatQ.sub (divRaw a d) (divRaw b d)).den : Int) (d.den : Int)] at hm
    exact hm
  exact Int.eq_of_mul_eq_mul_right hprod hraw

/-! ### 2. Exact `cbfMax`, `cbfMin`, and `cbfClip` over `RatQ` -/

def cbfMax (a b : RatQ) : RatQ :=
  match RatQ.bleRat a b with
  | true => b
  | false => a

def cbfMin (a b : RatQ) : RatQ :=
  match RatQ.bleRat a b with
  | true => a
  | false => b

def cbfClip (z l r : RatQ) : RatQ :=
  cbfMin r (cbfMax l z)

theorem le_cbfMax_left (a b : RatQ) : RatQ.le a (cbfMax a b) := by
  unfold cbfMax
  cases h : RatQ.bleRat a b with
  | true => exact (bleRat_true_iff a b).mp h
  | false => exact RatQ.le_refl a

theorem le_cbfMax_right (a b : RatQ) : RatQ.le b (cbfMax a b) := by
  unfold cbfMax
  cases h : RatQ.bleRat a b with
  | true => exact RatQ.le_refl b
  | false => exact le_of_lt ((bleRat_false_iff a b).mp h)

theorem cbfMax_le {a b c : RatQ} (ha : RatQ.le a c) (hb : RatQ.le b c) :
    RatQ.le (cbfMax a b) c := by
  unfold cbfMax
  cases RatQ.bleRat a b with
  | true => exact hb
  | false => exact ha

theorem cbfMax_le_iff (a b c : RatQ) :
    RatQ.le (cbfMax a b) c ↔ RatQ.le a c ∧ RatQ.le b c :=
  ⟨fun h => ⟨RatQ.le_trans (le_cbfMax_left a b) h, RatQ.le_trans (le_cbfMax_right a b) h⟩,
   fun ⟨ha, hb⟩ => cbfMax_le ha hb⟩

theorem cbfMin_le_left (a b : RatQ) : RatQ.le (cbfMin a b) a := by
  unfold cbfMin
  cases h : RatQ.bleRat a b with
  | true => exact RatQ.le_refl a
  | false => exact le_of_lt ((bleRat_false_iff a b).mp h)

theorem cbfMin_le_right (a b : RatQ) : RatQ.le (cbfMin a b) b := by
  unfold cbfMin
  cases h : RatQ.bleRat a b with
  | true => exact (bleRat_true_iff a b).mp h
  | false => exact RatQ.le_refl b

theorem le_cbfMin {a b c : RatQ} (ha : RatQ.le c a) (hb : RatQ.le c b) :
    RatQ.le c (cbfMin a b) := by
  unfold cbfMin
  cases RatQ.bleRat a b with
  | true => exact ha
  | false => exact hb

theorem le_cbfMin_iff (a b c : RatQ) :
    RatQ.le c (cbfMin a b) ↔ RatQ.le c a ∧ RatQ.le c b :=
  ⟨fun h => ⟨RatQ.le_trans h (cbfMin_le_left a b), RatQ.le_trans h (cbfMin_le_right a b)⟩,
   fun ⟨ha, hb⟩ => le_cbfMin ha hb⟩

theorem cbfClip_in_box (z l r : RatQ) (hlr : RatQ.le l r) :
    RatQ.le l (cbfClip z l r) ∧ RatQ.le (cbfClip z l r) r := by
  unfold cbfClip
  exact ⟨le_cbfMin hlr (le_cbfMax_left l z), cbfMin_le_left r (cbfMax l z)⟩

theorem cbfClip_eqv_left {z l r : RatQ} (hlr : RatQ.le l r) (hz : RatQ.le z l) :
    RatQ.eqv (cbfClip z l r) l := by
  unfold cbfClip cbfMax cbfMin
  cases h1 : RatQ.bleRat l z with
  | true =>
    have hlz := (bleRat_true_iff l z).mp h1
    have hzl_eqv : RatQ.eqv z l := RatQ.le_antisymm_eqv hz hlz
    cases h2 : RatQ.bleRat r z with
    | true =>
      have hrz := (bleRat_true_iff r z).mp h2
      have hrl : RatQ.le r l := RatQ.le_trans hrz hz
      exact RatQ.le_antisymm_eqv hrl hlr
    | false => exact hzl_eqv
  | false =>
    cases h2 : RatQ.bleRat r l with
    | true => exact RatQ.le_antisymm_eqv ((bleRat_true_iff r l).mp h2) hlr
    | false => exact RatQ.eqv_refl l

theorem cbfClip_eqv_right {z l r : RatQ} (hlr : RatQ.le l r) (hz : RatQ.le r z) :
    RatQ.eqv (cbfClip z l r) r := by
  unfold cbfClip cbfMax cbfMin
  cases h1 : RatQ.bleRat l z with
  | true =>
    cases h2 : RatQ.bleRat r z with
    | true => exact RatQ.eqv_refl r
    | false => exact False.elim (not_le_of_lt ((bleRat_false_iff r z).mp h2) hz)
  | false =>
    have hlt : RatQ.lt z l := (bleRat_false_iff l z).mp h1
    exact False.elim (not_le_of_lt (RatQ.lt_of_le_of_lt (RatQ.le_trans hlr hz) hlt) (RatQ.le_refl l))

theorem cbfClip_eqv_self {z l r : RatQ} (hlz : RatQ.le l z) (hzr : RatQ.le z r) :
    RatQ.eqv (cbfClip z l r) z := by
  unfold cbfClip cbfMax cbfMin
  cases h1 : RatQ.bleRat l z with
  | true =>
    cases h2 : RatQ.bleRat r z with
    | true => exact RatQ.le_antisymm_eqv ((bleRat_true_iff r z).mp h2) hzr
    | false => exact RatQ.eqv_refl z
  | false => exact False.elim (not_le_of_lt ((bleRat_false_iff l z).mp h1) hlz)

theorem cbfClip_monotone {z1 z2 l r : RatQ} (hz : RatQ.le z1 z2) :
    RatQ.le (cbfClip z1 l r) (cbfClip z2 l r) := by
  unfold cbfClip
  have hm : RatQ.le (cbfMax l z1) (cbfMax l z2) :=
    cbfMax_le (le_cbfMax_left l z2) (RatQ.le_trans hz (le_cbfMax_right l z2))
  exact le_cbfMin (cbfMin_le_left r (cbfMax l z1))
    (RatQ.le_trans (cbfMin_le_right r (cbfMax l z1)) hm)

/-- Key projection variational inequality: for `u = clip(z, l, r)` and any `v in [l, r]`,
    `(u - z) * (v - u) >= 0`. Pure 3-case algebraic proof (zero choice). -/
theorem cbfClip_variational_nonneg (z l r v : RatQ) (hlr : RatQ.le l r)
    (hvl : RatQ.le l v) (hvr : RatQ.le v r) :
    RatQ.le RatQ.zero (RatQ.mul (RatQ.sub (cbfClip z l r) z) (RatQ.sub v (cbfClip z l r))) := by
  cases h1 : RatQ.bleRat z l with
  | true =>
    have hzl := (bleRat_true_iff z l).mp h1
    have hcl := cbfClip_eqv_left hlr hzl
    have h1nn : RatQ.le RatQ.zero (RatQ.sub l z) := (sub_nonneg_iff l z).mpr hzl
    have h2nn : RatQ.le RatQ.zero (RatQ.sub v l) := (sub_nonneg_iff v l).mpr hvl
    have hm := RatQ.mul_nonneg h1nn h2nn
    have heq := mul_eqv_congr (sub_eqv_congr (RatQ.eqv_symm hcl) (RatQ.eqv_refl z))
      (sub_eqv_congr (RatQ.eqv_refl v) (RatQ.eqv_symm hcl))
    exact le_congr (RatQ.eqv_refl _) heq hm
  | false =>
    have hlz : RatQ.le l z := le_of_lt ((bleRat_false_iff z l).mp h1)
    cases h2 : RatQ.bleRat r z with
    | true =>
      have hrz := (bleRat_true_iff r z).mp h2
      have hcr := cbfClip_eqv_right hlr hrz
      have h1nn : RatQ.le RatQ.zero (RatQ.sub z r) := (sub_nonneg_iff z r).mpr hrz
      have h2nn : RatQ.le RatQ.zero (RatQ.sub r v) := (sub_nonneg_iff r v).mpr hvr
      have hm := RatQ.mul_nonneg h1nn h2nn
      -- (z - r) * (r - v) = (r - z) * (v - r)
      have hflip : RatQ.eqv (RatQ.mul (RatQ.sub z r) (RatQ.sub r v))
                            (RatQ.mul (RatQ.sub r z) (RatQ.sub v r)) := by
        have hneg1 : RatQ.eqv (RatQ.neg (RatQ.sub r z)) (RatQ.sub z r) := by
          unfold RatQ.sub
          exact RatQ.eqv_trans (neg_add_eqv r (RatQ.neg z))
            (RatQ.eqv_trans (RatQ.add_comm_eqv _ _)
              (add_eqv_congr (neg_neg_eqv z) (RatQ.eqv_refl _)))
        have hneg2 : RatQ.eqv (RatQ.neg (RatQ.sub v r)) (RatQ.sub r v) := by
          unfold RatQ.sub
          exact RatQ.eqv_trans (neg_add_eqv v (RatQ.neg r))
            (RatQ.eqv_trans (RatQ.add_comm_eqv _ _)
              (add_eqv_congr (neg_neg_eqv r) (RatQ.eqv_refl _)))
        have h3 := mul_eqv_congr (RatQ.eqv_symm hneg1) (RatQ.eqv_symm hneg2)
        have h4 := RatQ.eqv_trans (neg_mul_eqv (RatQ.sub r z) (RatQ.neg (RatQ.sub v r)))
          (RatQ.eqv_trans (neg_eqv_congr (mul_neg_eqv (RatQ.sub r z) (RatQ.sub v r)))
            (neg_neg_eqv _))
        exact RatQ.eqv_trans h3 h4
      have heq := mul_eqv_congr (sub_eqv_congr (RatQ.eqv_symm hcr) (RatQ.eqv_refl z))
        (sub_eqv_congr (RatQ.eqv_refl v) (RatQ.eqv_symm hcr))
      exact le_congr (RatQ.eqv_refl _) (RatQ.eqv_trans hflip heq) hm
    | false =>
      have hzr : RatQ.le z r := le_of_lt ((bleRat_false_iff r z).mp h2)
      have hcz := cbfClip_eqv_self hlz hzr
      have hzero : RatQ.eqv (RatQ.sub (cbfClip z l r) z) RatQ.zero :=
        RatQ.eqv_trans (sub_eqv_congr hcz (RatQ.eqv_refl z)) (sub_self_eqv z)
      have hprod : RatQ.eqv (RatQ.mul (RatQ.sub (cbfClip z l r) z) (RatQ.sub v (cbfClip z l r)))
                            RatQ.zero :=
        RatQ.eqv_trans (mul_eqv_congr hzero (RatQ.eqv_refl _)) (zero_mul_eqv _)
      exact le_congr (RatQ.eqv_refl _) (RatQ.eqv_symm hprod) (RatQ.le_refl RatQ.zero)

/-! ### 3. `sumFinRatQ` Linearity, Congruence & Strict Order Lemmas -/

theorem sumFinRatQ_eqv_congr {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, RatQ.eqv (f i) (g i)) :
    RatQ.eqv (sumFinRatQ f) (sumFinRatQ g) := by
  induction n with
  | zero => exact RatQ.eqv_refl RatQ.zero
  | succ n ih =>
    show RatQ.eqv
      (RatQ.add (sumFinRatQ (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (f ⟨n, Nat.lt_succ_self n⟩))
      (RatQ.add (sumFinRatQ (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (g ⟨n, Nat.lt_succ_self n⟩))
    exact add_eqv_congr (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumFinRatQ_le_sum {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, RatQ.le (f i) (g i)) :
    RatQ.le (sumFinRatQ f) (sumFinRatQ g) := by
  induction n with
  | zero => exact RatQ.le_refl RatQ.zero
  | succ n ih =>
    show RatQ.le
      (RatQ.add (sumFinRatQ (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (f ⟨n, Nat.lt_succ_self n⟩))
      (RatQ.add (sumFinRatQ (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (g ⟨n, Nat.lt_succ_self n⟩))
    exact RatQ.add_le_add (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumFinRatQ_lt_sum {n : Nat} {f g : Fin n → RatQ}
    (hle : ∀ i, RatQ.le (f i) (g i)) (i0 : Fin n) (hlt : RatQ.lt (f i0) (g i0)) :
    RatQ.lt (sumFinRatQ f) (sumFinRatQ g) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i0.val i0.isLt)
  | succ n ih =>
    cases hlast : Nat.decEq i0.val n with
    | isTrue heq =>
      have hi0 : i0 = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext heq
      rw [hi0] at hlt
      exact add_lt_add_of_le_of_lt
        (sumFinRatQ_le_sum (fun i : Fin n => hle ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) hlt
    | isFalse hne =>
      have hlt_n : i0.val < n :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i0.isLt) hne
      have ih_lt := ih
        (fun i : Fin n => hle ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        ⟨i0.val, hlt_n⟩ hlt
      exact add_lt_add_of_lt_of_le ih_lt (hle ⟨n, Nat.lt_succ_self n⟩)

theorem sumFinRatQ_zero {n : Nat} :
    RatQ.eqv (sumFinRatQ (fun _ : Fin n => RatQ.zero)) RatQ.zero := by
  induction n with
  | zero => exact RatQ.eqv_refl RatQ.zero
  | succ k ihk =>
    exact RatQ.eqv_trans (add_eqv_congr ihk (RatQ.eqv_refl RatQ.zero)) (add_zero_eqv RatQ.zero)

theorem sumFinRatQ_pos {n : Nat} {f : Fin n → RatQ}
    (hnn : ∀ i, RatQ.le RatQ.zero (f i)) (i0 : Fin n) (hpos : RatQ.lt RatQ.zero (f i0)) :
    RatQ.lt RatQ.zero (sumFinRatQ f) :=
  lt_congr sumFinRatQ_zero (RatQ.eqv_refl _) (sumFinRatQ_lt_sum hnn i0 hpos)

theorem sumFinRatQ_add {n : Nat} (f g : Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.add (f i) (g i)))
             (RatQ.add (sumFinRatQ f) (sumFinRatQ g)) := by
  induction n with
  | zero => exact RatQ.eqv_symm (add_zero_eqv RatQ.zero)
  | succ n ih =>
    let sf := sumFinRatQ (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let sg := sumFinRatQ (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let fn := f ⟨n, Nat.lt_succ_self n⟩
    let gn := g ⟨n, Nat.lt_succ_self n⟩
    have h1 := add_eqv_congr (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                                 (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (RatQ.eqv_refl (RatQ.add fn gn))
    -- (sf + sg) + (fn + gn) = (sf + fn) + (sg + gn)
    have s1 := add_assoc_eqv sf sg (RatQ.add fn gn)
    have s2 := add_eqv_congr (RatQ.eqv_refl sf) (RatQ.eqv_symm (add_assoc_eqv sg fn gn))
    have s3 := add_eqv_congr (RatQ.eqv_refl sf)
      (add_eqv_congr (RatQ.add_comm_eqv sg fn) (RatQ.eqv_refl gn))
    have s4 := add_eqv_congr (RatQ.eqv_refl sf) (add_assoc_eqv fn sg gn)
    have s5 := RatQ.eqv_symm (add_assoc_eqv sf fn (RatQ.add sg gn))
    exact RatQ.eqv_trans h1
      (RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 (RatQ.eqv_trans s4 s5))))

theorem sumFinRatQ_neg {n : Nat} (f : Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.neg (f i))) (RatQ.neg (sumFinRatQ f)) := by
  induction n with
  | zero => show (0 : Int) * 1 = (-0 : Int) * 1; rfl
  | succ n ih =>
    have h1 := add_eqv_congr (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (RatQ.eqv_refl (RatQ.neg (f ⟨n, Nat.lt_succ_self n⟩)))
    exact RatQ.eqv_trans h1 (RatQ.eqv_symm (neg_add_eqv _ _))

theorem sumFinRatQ_sub {n : Nat} (f g : Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.sub (f i) (g i)))
             (RatQ.sub (sumFinRatQ f) (sumFinRatQ g)) :=
  RatQ.eqv_trans (sumFinRatQ_add f (fun i => RatQ.neg (g i)))
    (add_eqv_congr (RatQ.eqv_refl _) (sumFinRatQ_neg g))

theorem sumFinRatQ_mul_left {n : Nat} (c : RatQ) (f : Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.mul c (f i))) (RatQ.mul c (sumFinRatQ f)) := by
  induction n with
  | zero => exact RatQ.eqv_symm (mul_zero_eqv c)
  | succ n ih =>
    have h1 := add_eqv_congr (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (RatQ.eqv_refl (RatQ.mul c (f ⟨n, Nat.lt_succ_self n⟩)))
    exact RatQ.eqv_trans h1 (RatQ.eqv_symm (mul_add_eqv c _ _))

/-! ### 4. Core Input-Constrained CBF-QP Definitions (`arXiv:2611.21075` Eqs. 3–12) -/

/-- Exact dot product `a^T u` over `Fin n → RatQ` via `ConstellationCore.LinAlg.sumFinRatQ`. -/
def dotRatQ {n : Nat} (a u : Fin n → RatQ) : RatQ :=
  sumFinRatQ (fun i => RatQ.mul (a i) (u i))

/-- Exact weighted quadratic objective `J(u) = (1/2) * sum_i w_i (u_i - u_nom_i)^2` (Eq. 4). -/
def quadObj {n : Nat} (w uNom u : Fin n → RatQ) : RatQ :=
  RatQ.mul halfQ (sumFinRatQ (fun i => RatQ.mul (w i) (RatQ.sq (RatQ.sub (u i) (uNom i)))))

/-- Well-posed pointwise input-constrained CBF-QP problem instance (`arXiv:2611.21075` Eq. 4). -/
structure CbfProblem (n : Nat) where
  a : Fin n → RatQ
  b : RatQ
  uMin : Fin n → RatQ
  uMax : Fin n → RatQ
  uNom : Fin n → RatQ
  w : Fin n → RatQ
  box_valid : ∀ i : Fin n, RatQ.lt (uMin i) (uMax i)
  w_pos : ∀ i : Fin n, RatQ.lt RatQ.zero (w i)

/-- Aligned bound `u_bar_i` (Eq. 5): `uMax i` if `a_i > 0`, `uMin i` if `a_i < 0`, else `clip(uNom_i)`. -/
def alignedBoundCoord (ai l r nom : RatQ) : RatQ :=
  match ratSign ai with
  | RatSign.pos => r
  | RatSign.neg => l
  | RatSign.zero => cbfClip nom l r

/-- Opposed bound `u_check_i` for `a_i != 0`: `uMin i` if `a_i > 0`, `uMax i` if `a_i < 0`. -/
def opposedBoundCoord (ai l r nom : RatQ) : RatQ :=
  match ratSign ai with
  | RatSign.pos => l
  | RatSign.neg => r
  | RatSign.zero => cbfClip nom l r

def alignedVec {n : Nat} (P : CbfProblem n) : Fin n → RatQ :=
  fun i => alignedBoundCoord (P.a i) (P.uMin i) (P.uMax i) (P.uNom i)

def opposedVec {n : Nat} (P : CbfProblem n) : Fin n → RatQ :=
  fun i => opposedBoundCoord (P.a i) (P.uMin i) (P.uMax i) (P.uNom i)

/-- Maximal attainable CBF value `M = sum_i max(a_i uMin_i, a_i uMax_i)` (Eq. 6). -/
def maxAuthority {n : Nat} (P : CbfProblem n) : RatQ :=
  sumFinRatQ (fun i => cbfMax (RatQ.mul (P.a i) (P.uMin i)) (RatQ.mul (P.a i) (P.uMax i)))

/-- Unclipped shifted coordinate `u_nom_i + lambda * a_i / w_i`. -/
def dualShiftCoord {n : Nat} (P : CbfProblem n) (lam : RatQ) (i : Fin n) : RatQ :=
  RatQ.add (P.uNom i) (RatQ.divPos (RatQ.mul lam (P.a i)) (P.w i) (P.w_pos i))

/-- Scalar dual path coordinate `u_i(lambda) = clip(u_nom_i + lambda a_i / w_i, uMin_i, uMax_i)` (Eq. 11). -/
def dualCoord {n : Nat} (P : CbfProblem n) (lam : RatQ) (i : Fin n) : RatQ :=
  cbfClip (dualShiftCoord P lam i) (P.uMin i) (P.uMax i)

def dualVec {n : Nat} (P : CbfProblem n) (lam : RatQ) : Fin n → RatQ :=
  fun i => dualCoord P lam i

/-- Scalar dual CBF functional `phi(lambda) = a^T u(lambda)` (Eq. 10). -/
def dualPhi {n : Nat} (P : CbfProblem n) (lam : RatQ) : RatQ :=
  dotRatQ P.a (dualVec P lam)

/-- Release breakpoint `lambda_i^rel = w_i (u_check_i - u_nom_i) / a_i` (Eq. 12). -/
def lamRel {n : Nat} (P : CbfProblem n) (i : Fin n) : RatQ :=
  divRaw (RatQ.mul (P.w i) (RatQ.sub (opposedVec P i) (P.uNom i))) (P.a i)

/-- Saturation breakpoint `lambda_i^sat = w_i (u_bar_i - u_nom_i) / a_i` (Eq. 12). -/
def lamSat {n : Nat} (P : CbfProblem n) (i : Fin n) : RatQ :=
  divRaw (RatQ.mul (P.w i) (RatQ.sub (alignedVec P i) (P.uNom i))) (P.a i)

/-- Coordinate slope `a_i^2 / w_i` (nonnegative, strictly positive when `a_i != 0`). -/
def coordSlope {n : Nat} (P : CbfProblem n) (i : Fin n) : RatQ :=
  RatQ.divPos (RatQ.sq (P.a i)) (P.w i) (P.w_pos i)

/-- Coordinate active test at `lambda` using Eq. (13) right-limit convention:
    `a_i != 0 ∧ lamRel_i <= lambda < lamSat_i`. -/
def isActiveAt {n : Nat} (P : CbfProblem n) (lam : RatQ) (i : Fin n) : Bool :=
  match ratSign (P.a i) with
  | RatSign.zero => false
  | RatSign.pos => RatQ.bleRat (lamRel P i) lam && RatQ.bltRat lam (lamSat P i)
  | RatSign.neg => RatQ.bleRat (lamRel P i) lam && RatQ.bltRat lam (lamSat P i)

/-- Right derivative `phi'_+(lambda) = sum_{active i} a_i^2 / w_i` (Eq. 13). -/
def rightDeriv {n : Nat} (P : CbfProblem n) (lam : RatQ) : RatQ :=
  sumFinRatQ (fun i =>
    match isActiveAt P lam i with
    | true => coordSlope P i
    | false => RatQ.zero)

end CbfFilterCert.Core
