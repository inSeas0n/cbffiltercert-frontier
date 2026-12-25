/-
  EmitGoldenVectors — Deterministic Pure-Init Lean 4.37.0 Golden-Vector Generator
  Emits 128 balanced exact-rational golden vectors across 8 families (16 each) using
  `ConstellationCore.WireJson`:
    1. away_from_boundary_admissible  (16 vectors: n in {4, 8, 16, 32}, Algo 1 + Algo 2)
    2. near_terminal_1e10             (16 vectors: n in {4, 8, 16, 32}, b = M - 1e-10 * max(1, |M|))
    3. exact_terminal_b_eq_M          (16 vectors: n in {4, 8, 16, 32}, exact terminal b = M)
    4. infeasible_b_gt_M              (16 vectors: n in {4, 8, 16, 32}, b = M + 1e-8 * max(1, |M|))
    5. inadmissible_unom_remark1      (16 vectors: Remark 1 W1 + n in {4, 8, 16, 32} u_nom not in U)
    6. tie_storm_and_degenerate       (16 vectors: 8 RT2 tie-storms + 8 RT4 a=0 / zero-slope plateaus)
    7. aoa_flight_envelope_sec7b      (16 vectors: Sec. VII-B n=4 AoA HOCBF position+rate reduction)
    8. verified_gate_and_channel1     (16 vectors: 8 Prop. 3 / Eq. 21 gate W2/W3 + 8 Channel-1 CBF)

  CLI: `lake exe emit_golden_vectors --stdout` or `lake env lean --run EmitGoldenVectors.lean --stdout`.
-/
import CbfFilterCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.WireJson
open CbfFilterCert.Core
open CbfFilterCert.Spec

/-! ### 1. Canonical Reduced Rational Formatting (`ConstellationCore.WireJson`) -/

private def mkQ (num : Int) (den : Nat) : RatQ :=
  if h : 0 < den then ⟨num, den, h⟩ else RatQ.ofInt num

private def reduceRat (q : RatQ) : RatQ :=
  if q.num == 0 then RatQ.zero
  else
    let g := Nat.gcd q.num.natAbs q.den
    if g == 0 then q
    else
      let d' := Nat.div q.den g
      if h : 0 < d' then ⟨q.num / (g : Int), d', h⟩ else q

private def normRatPair (q : RatQ) : Int × Nat :=
  let r := reduceRat q
  (r.num, r.den)

private def jRat (q : RatQ) : String :=
  let (nu, de) := normRatPair q
  jArr [jInt nu, jNat de]

private def finToList {n : Nat} (f : Fin n → α) : List α :=
  (List.finRange n).map f

private def jRatVec {n : Nat} (v : Fin n → RatQ) : String :=
  jArr ((finToList v).map jRat)

private def verdictStr : VerifyVerdict → String
  | VerifyVerdict.certifiedFeasible => "CERTIFIED_FEASIBLE"
  | VerifyVerdict.certifiedInfeasible => "CERTIFIED_INFEASIBLE"
  | VerifyVerdict.unresolvedNumerical => "UNRESOLVED_NUMERICAL"

/-! ### 2. Total `sorry`-Free `CbfProblem` Constructor -/

private def safeUpper (l r : RatQ) : RatQ :=
  match RatQ.bltRat l r with
  | true => r
  | false => RatQ.add l RatQ.one

private theorem lt_safeUpper (l r : RatQ) : RatQ.lt l (safeUpper l r) := by
  unfold safeUpper
  cases h : RatQ.bltRat l r with
  | true => exact (bltRat_true_iff l r).mp h
  | false => exact RatQ.lt_add_of_pos_right l RatQ.one (by decide)

private def safePosWeight (w : RatQ) : RatQ :=
  match RatQ.bltRat RatQ.zero w with
  | true => w
  | false => RatQ.one

private theorem zero_lt_safePosWeight (w : RatQ) : RatQ.lt RatQ.zero (safePosWeight w) := by
  unfold safePosWeight
  cases h : RatQ.bltRat RatQ.zero w with
  | true => exact (bltRat_true_iff RatQ.zero w).mp h
  | false => exact (by decide : RatQ.lt RatQ.zero RatQ.one)

private def mkSafeProblem (n : Nat) (a uMin uMax uNom w : Fin n → RatQ) (b : RatQ) :
    CbfProblem n where
  a := a
  b := b
  uMin := uMin
  uMax := fun i => safeUpper (uMin i) (uMax i)
  uNom := uNom
  w := fun i => safePosWeight (w i)
  box_valid := fun i => lt_safeUpper (uMin i) (uMax i)
  w_pos := fun i => zero_lt_safePosWeight (w i)

/-! ### 3. Deterministic Small-Denominator Problem Generators (`n in {4, 8, 16, 32}`) -/

private def detHash (seed k : Nat) : Nat :=
  (seed * 1103515245 + k * 2654435761 + 12345) % 997

private def genA (n seed i : Nat) : RatQ :=
  let h := detHash seed (i * 7 + 1)
  let mag : Int := ((h % 7 + 1 : Nat) : Int)
  let sgn : Int := if (h / 7) % 2 == 0 then 1 else -1
  let d := if n ≤ 8 then 4 else 2
  reduceRat (mkQ (sgn * mag) d)

private def genW (n seed i : Nat) : RatQ :=
  let h := detHash seed (i * 7 + 2)
  let d := if n ≤ 8 then 4 else 2
  reduceRat (mkQ ((h % 6 + 1 : Nat) : Int) d)

private def genUMin (n seed i : Nat) : RatQ :=
  let h := detHash seed (i * 7 + 3)
  let d := if n ≤ 8 then 4 else 2
  reduceRat (mkQ (-((h % 3 + 2 : Nat) : Int)) d)

private def genUMax (n seed i : Nat) : RatQ :=
  let h := detHash seed (i * 7 + 4)
  let d := if n ≤ 8 then 4 else 2
  reduceRat (mkQ ((h % 3 + 2 : Nat) : Int) d)

private def genUNomAdm (n seed i : Nat) : RatQ :=
  let h := detHash seed (i * 7 + 5)
  let off : Int := ((h % 3 : Nat) : Int) - 1
  let d := if n ≤ 8 then 4 else 2
  reduceRat (mkQ off d)

private def genUNomInadm (n seed i : Nat) : RatQ :=
  let h := detHash seed (i * 7 + 6)
  if i % 3 == 0 then mkQ (-((h % 4 + 3 : Nat) : Int)) 1
  else if i % 3 == 1 then mkQ ((h % 4 + 3 : Nat) : Int) 1
  else genUNomAdm n seed i

private def scaleMaxAbsM (M : RatQ) : RatQ :=
  let absM := RatQ.abs (reduceRat M)
  cbfMax RatQ.one absM

/-! ### 4. Vector Serialization Helpers -/

private def emitQpVector {n : Nat} (vid family : String) (P : CbfProblem n)
    (runAlgo2 : Bool) : String :=
  let sol1 := algo1BreakpointSweep P
  let M := reduceRat (maxAuthority P)
  let obj1 := reduceRat (quadObj P.w P.uNom sol1.u)
  let res1 := reduceRat (RatQ.sub (dotRatQ P.a sol1.u) P.b)
  let adm := isAdmissibleNominal P
  let baseFields : List String := [
    jField "id" (jStr vid),
    jField "family" (jStr family),
    jField "kind" (jStr "cbf_qp"),
    jField "n" (jNat n),
    jField "admissible_nominal" (jBool adm),
    jField "a" (jRatVec P.a),
    jField "b" (jRat P.b),
    jField "u_min" (jRatVec P.uMin),
    jField "u_max" (jRatVec P.uMax),
    jField "u_nom" (jRatVec P.uNom),
    jField "w" (jRatVec P.w),
    jField "max_authority_M" (jRat M),
    jField "algo1_feasible" (jBool sol1.feasible),
    jField "algo1_u" (jRatVec sol1.u),
    jField "algo1_lam" (jRat sol1.lam),
    jField "algo1_events" (jNat sol1.eventsProcessed),
    jField "algo1_obj" (jRat obj1),
    jField "algo1_residual" (jRat res1)
  ]
  let a2Fields : List String :=
    if runAlgo2 then
      let sol2 := algo2SaturationRedistribution P
      [
        jField "algo2_checked" (jBool true),
        jField "algo2_feasible" (jBool sol2.feasible),
        jField "algo2_u" (jRatVec sol2.u),
        jField "algo2_lam" (jRat sol2.lam),
        jField "algo2_passes" (jNat sol2.passes)
      ]
    else
      [
        jField "algo2_checked" (jBool false),
        jField "algo2_feasible" (jBool false),
        jField "algo2_u" (jArr []),
        jField "algo2_lam" (jRat RatQ.zero),
        jField "algo2_passes" (jNat 0)
      ]
  jObj (baseFields ++ a2Fields)

/-! ### 5. Family Builders (8 Families × 16 Vectors = 128 Golden Vectors) -/

private def dims16 : List (Nat × Nat) :=
  [(4, 0), (4, 1), (4, 2), (4, 3),
   (8, 0), (8, 1), (8, 2), (8, 3),
   (16, 0), (16, 1), (16, 2), (16, 3),
   (32, 0), (32, 1), (32, 2), (32, 3)]

-- Family 1: away_from_boundary_admissible (16 vectors, n in {4, 8, 16, 32})
private def buildFamily1 : List String :=
  dims16.map fun (n, k) =>
    let seed := 100 + n * 10 + k
    let a : Fin n → RatQ := fun i => genA n seed i.val
    let w : Fin n → RatQ := fun i => genW n seed i.val
    let uMin : Fin n → RatQ := fun i => genUMin n seed i.val
    let uMax : Fin n → RatQ := fun i => genUMax n seed i.val
    let uNom : Fin n → RatQ := fun i => genUNomAdm n seed i.val
    let p0 := mkSafeProblem n a uMin uMax uNom w RatQ.zero
    let M := reduceRat (maxAuthority p0)
    let phi0 := reduceRat (dotRatQ a uNom)
    -- Choose b strictly between phi0 and M (or below phi0 for k == 0 unconstrained case)
    let b :=
      if k == 0 then reduceRat (RatQ.sub phi0 (mkQ 1 2))
      else
        let frac := mkQ ((k : Int) + 1) 5
        reduceRat (RatQ.add phi0 (RatQ.mul frac (RatQ.sub M phi0)))
    let P := mkSafeProblem n a uMin uMax uNom w b
    emitQpVector s!"f1_away_n{n}_k{k}" "away_from_boundary_admissible" P true

-- Family 2: near_terminal_1e10 (16 vectors, n in {4, 8, 16, 32}, b = M - 1e-10 * max(1, |M|))
private def buildFamily2 : List String :=
  let eps10 := mkQ 1 10000000000
  dims16.map fun (n, k) =>
    let seed := 200 + n * 10 + k
    let a : Fin n → RatQ := fun i => genA n seed i.val
    let w : Fin n → RatQ := fun i => genW n seed i.val
    let uMin : Fin n → RatQ := fun i => genUMin n seed i.val
    let uMax : Fin n → RatQ := fun i => genUMax n seed i.val
    let uNom : Fin n → RatQ := fun i => genUNomAdm n seed i.val
    let p0 := mkSafeProblem n a uMin uMax uNom w RatQ.zero
    let M := reduceRat (maxAuthority p0)
    let delta := reduceRat (RatQ.mul eps10 (scaleMaxAbsM M))
    let b := reduceRat (RatQ.sub M delta)
    let P := mkSafeProblem n a uMin uMax uNom w b
    emitQpVector s!"f2_nearterm_n{n}_k{k}" "near_terminal_1e10" P true

-- Family 3: exact_terminal_b_eq_M (16 vectors, n in {4, 8, 16, 32}, b = M)
private def buildFamily3 : List String :=
  dims16.map fun (n, k) =>
    let seed := 300 + n * 10 + k
    let a : Fin n → RatQ := fun i => genA n seed i.val
    let w : Fin n → RatQ := fun i => genW n seed i.val
    let uMin : Fin n → RatQ := fun i => genUMin n seed i.val
    let uMax : Fin n → RatQ := fun i => genUMax n seed i.val
    let uNom : Fin n → RatQ := fun i =>
      if k % 2 == 0 then genUNomAdm n seed i.val else genUNomInadm n seed i.val
    let p0 := mkSafeProblem n a uMin uMax uNom w RatQ.zero
    let M := reduceRat (maxAuthority p0)
    let P := mkSafeProblem n a uMin uMax uNom w M
    emitQpVector s!"f3_terminal_n{n}_k{k}" "exact_terminal_b_eq_M" P (k % 2 == 0)

-- Family 4: infeasible_b_gt_M (16 vectors, n in {4, 8, 16, 32}, b = M + 1e-8 * max(1, |M|))
private def buildFamily4 : List String :=
  let eps8 := mkQ 1 100000000
  dims16.map fun (n, k) =>
    let seed := 400 + n * 10 + k
    let a : Fin n → RatQ := fun i => genA n seed i.val
    let w : Fin n → RatQ := fun i => genW n seed i.val
    let uMin : Fin n → RatQ := fun i => genUMin n seed i.val
    let uMax : Fin n → RatQ := fun i => genUMax n seed i.val
    let uNom : Fin n → RatQ := fun i =>
      if k % 2 == 0 then genUNomAdm n seed i.val else genUNomInadm n seed i.val
    let p0 := mkSafeProblem n a uMin uMax uNom w RatQ.zero
    let M := reduceRat (maxAuthority p0)
    let delta := reduceRat (RatQ.mul eps8 (scaleMaxAbsM M))
    let b := reduceRat (RatQ.add M delta)
    let P := mkSafeProblem n a uMin uMax uNom w b
    emitQpVector s!"f4_infeas_n{n}_k{k}" "infeasible_b_gt_M" P (k % 2 == 0)

-- Family 5: inadmissible_unom_remark1 (16 vectors: Remark 1 W1 + 15 multi-dim inadmissible instances)
private def buildFamily5 : List String :=
  let w1 := emitQpVector "f5_remark1_w1" "inadmissible_unom_remark1" remark1Problem false
  let specs : List (Nat × Nat) :=
    [(4, 0), (4, 1), (4, 2), (4, 3),
     (8, 0), (8, 1), (8, 2), (8, 3),
     (16, 0), (16, 1), (16, 2), (16, 3),
     (32, 0), (32, 1), (32, 2)]
  let rest := specs.map fun (n, k) =>
    let seed := 500 + n * 10 + k
    let a : Fin n → RatQ := fun i => genA n seed i.val
    let w : Fin n → RatQ := fun i => genW n seed i.val
    let uMin : Fin n → RatQ := fun i => genUMin n seed i.val
    let uMax : Fin n → RatQ := fun i => genUMax n seed i.val
    let uNom : Fin n → RatQ := fun i => genUNomInadm n seed i.val
    let p0 := mkSafeProblem n a uMin uMax uNom w RatQ.zero
    let M := reduceRat (maxAuthority p0)
    let phi0 := reduceRat (dualPhi p0 RatQ.zero)
    let frac := mkQ ((k : Int) + 1) 5
    let b := reduceRat (RatQ.add phi0 (RatQ.mul frac (RatQ.sub M phi0)))
    let P := mkSafeProblem n a uMin uMax uNom w b
    emitQpVector s!"f5_inadm_n{n}_k{k}" "inadmissible_unom_remark1" P false
  w1 :: rest

-- Family 6: tie_storm_and_degenerate (8 RT2 coincident breakpoint tie-storms + 8 RT4 a=0 / plateau)
private def buildFamily6 : List String :=
  -- 8 RT2 coincident tie-storm vectors (identical breakpoints across blocks of coordinates)
  let tieDims : List (Nat × Nat) :=
    [(4, 0), (4, 1), (8, 0), (8, 1), (16, 0), (16, 1), (32, 0), (32, 1)]
  let ties := tieDims.map fun (n, k) =>
    let a : Fin n → RatQ := fun i => if i.val % 2 == 0 then RatQ.one else RatQ.ofInt (-1)
    let w : Fin n → RatQ := fun _ => RatQ.one
    let uMin : Fin n → RatQ := fun _ => RatQ.ofInt (-1)
    let uMax : Fin n → RatQ := fun _ => RatQ.one
    let uNom : Fin n → RatQ := fun i =>
      if k == 0 then RatQ.zero
      else if i.val % 2 == 0 then RatQ.ofInt (-3) else RatQ.ofInt 3
    let p0 := mkSafeProblem n a uMin uMax uNom w RatQ.zero
    let M := reduceRat (maxAuthority p0)
    let b := reduceRat (RatQ.mul (mkQ 3 4) M)
    let P := mkSafeProblem n a uMin uMax uNom w b
    emitQpVector s!"f6_tiestorm_n{n}_k{k}" "tie_storm_and_degenerate" P (k == 0)
  -- 4 RT4 pure a = 0 vectors (2 feasible b <= 0, 2 infeasible b > 0)
  let zeros : List String :=
    [(4, 0), (4, 1), (8, 0), (8, 1)].map fun (n, k) =>
      let seed := 650 + n * 10 + k
      let a : Fin n → RatQ := fun _ => RatQ.zero
      let w : Fin n → RatQ := fun i => genW n seed i.val
      let uMin : Fin n → RatQ := fun i => genUMin n seed i.val
      let uMax : Fin n → RatQ := fun i => genUMax n seed i.val
      let uNom : Fin n → RatQ := fun i =>
        if k == 0 then genUNomInadm n seed i.val else genUNomAdm n seed i.val
      let b := if k == 0 then RatQ.ofInt (-1) else mkQ 1 10
      let P := mkSafeProblem n a uMin uMax uNom w b
      emitQpVector s!"f6_azero_n{n}_k{k}" "tie_storm_and_degenerate" P (k == 1)
  -- 4 RT4 mid-path zero-slope plateau vectors (active coord saturates before inadmissible coord releases)
  let plateaus : List String :=
    [(4, 0), (4, 1), (8, 0), (8, 1)].map fun (n, k) =>
      let a : Fin n → RatQ := fun i =>
        if i.val == 0 then RatQ.one
        else if i.val == 1 then RatQ.one
        else RatQ.zero
      let w : Fin n → RatQ := fun _ => RatQ.one
      let uMin : Fin n → RatQ := fun _ => RatQ.zero
      let uMax : Fin n → RatQ := fun _ => RatQ.one
      -- Coord 0 starts at 0 (lamRel=0, lamSat=1); Coord 1 starts at -5 (lamRel=5, lamSat=6)
      -- Between lam=1 and lam=5, slope s = 0 (mid-path zero-slope plateau!)
      let uNom : Fin n → RatQ := fun i =>
        if i.val == 0 then RatQ.zero
        else if i.val == 1 then RatQ.ofInt (-5)
        else mkQ ((i.val % 3 : Nat) : Int) 2
      let b := if k == 0 then mkQ 3 2 else RatQ.ofInt 2
      let P := mkSafeProblem n a uMin uMax uNom w b
      emitQpVector s!"f6_plateau_n{n}_k{k}" "tie_storm_and_degenerate" P false
  ties ++ zeros ++ plateaus

-- Family 7: aoa_flight_envelope_sec7b (16 vectors, Section VII-B n=4 longitudinal AoA HOCBF)
-- Exact paper parameters:
--   d = 9/10, K_alpha = 17/10, K_q = 14/5, k1 = 2, k2 = 3, alpha_max = 6/25 (0.24 rad),
--   c = [3/4, 13/20, -11/20, -7/10], W = diag(1, 1, 6/5, 6/5),
--   u_min/max = +/- 1/2 rad, u_dot_min/max = +/- 2 rad/s, T_s = 1/100 s.
--   HOCBF: -c^T u >= (k1 + k2 - d)*q - k1*k2*(alpha_max - alpha) = (41/10)*q - 6*(6/25 - alpha).
private def buildFamily7 : List String :=
  let cVec : Fin 4 → RatQ := fun i =>
    match i.val with
    | 0 => mkQ 3 4
    | 1 => mkQ 13 20
    | 2 => mkQ (-11) 20
    | _ => mkQ (-7) 10
  let aVec : Fin 4 → RatQ := fun i => RatQ.neg (cVec i)
  let wVec : Fin 4 → RatQ := fun i =>
    match i.val with
    | 0 => RatQ.one
    | 1 => RatQ.one
    | _ => mkQ 6 5
  let uMinPos : Fin 4 → RatQ := fun _ => mkQ (-1) 2
  let uMaxPos : Fin 4 → RatQ := fun _ => mkQ 1 2
  let uDotMin : Fin 4 → RatQ := fun _ => RatQ.ofInt (-2)
  let uDotMax : Fin 4 → RatQ := fun _ => RatQ.ofInt 2
  let ts := mkQ 1 100
  let alphaMax := mkQ 6 25
  -- 16 exact operating states (alpha_num/100, q_num/100, alpha_ref_num/100, u_prev_num/100)
  let states : List (Nat × Int × Int × Int × Int) := [
    (0, 10, 0, 10, 0),
    (1, 15, 10, 39, 10),
    (2, 20, 15, 39, 20),
    (3, 22, 12, 39, 30),
    (4, 23, 8, 39, 40),
    (5, 24, 2, 39, 45),
    (6, 24, 0, 39, 48),
    (7, 23, 20, 39, 49),
    (8, 22, 30, 39, 0),
    (9, 24, 10, 39, -20),
    (10, 21, 25, 39, 35),
    (11, 18, -5, 10, -30),
    (12, 23, 5, 39, 49),
    (13, 24, 1, 39, -49),
    (14, 19, 18, 39, 15),
    (15, 23, 14, 39, -10)
  ]
  -- Exact c^T W^{-1} c = (9/16)/1 + (169/400)/1 + (121/400)/(6/5) + (49/100)/(6/5)
  -- = 9/16 + 169/400 + 121/480 + 49/120 = (1350 + 1014 + 605 + 980) / 2400 = 3949 / 2400
  let cWinvC := mkQ 3949 2400
  states.map fun (idx, aNum, qNum, refNum, upNum) =>
    let alpha := mkQ aNum 100
    let q := mkQ qNum 100
    let alphaRef := mkQ refNum 100
    let qRef := reduceRat (RatQ.mul (mkQ 17 10) (RatQ.sub alphaRef alpha))
    let qDotDes := reduceRat (RatQ.mul (mkQ 14 5) (RatQ.sub qRef q))
    let nuDes := reduceRat (RatQ.add qDotDes (RatQ.mul (mkQ 9 10) q))
    let uNom : Fin 4 → RatQ := fun i =>
      reduceRat (divRaw (RatQ.mul (divRaw (cVec i) (wVec i)) nuDes) cWinvC)
    let uPrev : Fin 4 → RatQ := fun i =>
      let sgn : Int := if i.val < 2 then 1 else -1
      reduceRat (mkQ (sgn * upNum) 100)
    let hVal := reduceRat (RatQ.sub alphaMax alpha)
    let bOrig := reduceRat (RatQ.sub (RatQ.mul (mkQ 41 10) q) (RatQ.mul (RatQ.ofInt 6) hVal))
    let pr : PosRateProblem 4 := {
      a := aVec, b := bOrig, uMin := uMinPos, uMax := uMaxPos,
      uPrev := uPrev, uNom := uNom, uDotMin := uDotMin, uDotMax := uDotMax,
      w := wVec, ts := ts, ts_pos := (by decide : RatQ.lt RatQ.zero (mkQ 1 100)),
      w_pos := fun i => match i with
        | ⟨0, _⟩ => (by decide : RatQ.lt RatQ.zero RatQ.one)
        | ⟨1, _⟩ => (by decide : RatQ.lt RatQ.zero RatQ.one)
        | ⟨2, _⟩ => (by decide : RatQ.lt RatQ.zero (mkQ 6 5))
        | ⟨3, _⟩ => (by decide : RatQ.lt RatQ.zero (mkQ 6 5))
    }
    let vMin : Fin 4 → RatQ := fun i => reduceRat (incVMin pr i)
    let vMax : Fin 4 → RatQ := fun i => reduceRat (incVMax pr i)
    let vNom : Fin 4 → RatQ := fun i => reduceRat (incVNom pr i)
    let bInc := reduceRat (incB pr)
    let P := mkSafeProblem 4 aVec vMin vMax vNom wVec bInc
    emitQpVector s!"f7_aoa_s{idx}" "aoa_flight_envelope_sec7b" P (isAdmissibleNominal P)

-- Family 8: verified_gate_and_channel1 (8 Prop. 3 / Eq. 21 gate vectors + 8 Channel-1 CBF vectors)
private def emitGateVector (vid : String) (rLo rMaxHi dMinus dPlus : RatQ) : String :=
  let g : VerifiedGateBounds 1 := {
    rLo := rLo, rMaxHi := rMaxHi,
    dLoMinus := fun _ => dMinus, dLoPlus := fun _ => dPlus
  }
  let v := verifiedIntervalGate g
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "verified_gate_and_channel1"),
    jField "kind" (jStr "verified_gate"),
    jField "r_lo" (jRat rLo),
    jField "r_max_hi" (jRat rMaxHi),
    jField "d_lo_minus" (jArr [jRat dMinus]),
    jField "d_lo_plus" (jArr [jRat dPlus]),
    jField "verdict" (jStr (verdictStr v))
  ]

private def emitChannel1Vector (vid : String) (hNow alpha hNextNom uMin uMax : RatQ) : String :=
  let bCbf := reduceRat (RatQ.sub (RatQ.mul (RatQ.sub RatQ.one alpha) hNow) hNextNom)
  let uClosed := reduceRat (cbfClip (cbfMax RatQ.zero bCbf) uMin uMax)
  let P := mkSafeProblem 1 (fun _ => RatQ.one) (fun _ => uMin) (fun _ => uMax)
    (fun _ => RatQ.zero) (fun _ => RatQ.one) bCbf
  let sol1 := algo1BreakpointSweep P
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "verified_gate_and_channel1"),
    jField "kind" (jStr "channel1_cbf"),
    jField "h_now" (jRat hNow),
    jField "alpha" (jRat alpha),
    jField "h_next_nom" (jRat hNextNom),
    jField "u_min" (jRat uMin),
    jField "u_max" (jRat uMax),
    jField "b_cbf" (jRat bCbf),
    jField "u_closed_form" (jRat uClosed),
    jField "algo1_feasible" (jBool sol1.feasible),
    jField "algo1_u" (jRat (sol1.u ⟨0, Nat.zero_lt_one⟩))
  ]

private def buildFamily8 : List String :=
  let gates : List String := [
    emitGateVector "f8_gate_0_cert_feas" (mkQ 1 1000) (mkQ 2 1) (mkQ 1 10) (mkQ 1 10),
    emitGateVector "f8_gate_1_cert_feas_zero" RatQ.zero RatQ.zero RatQ.zero RatQ.zero,
    emitGateVector "f8_gate_2_cert_infeas" (mkQ (-1) 10) (mkQ (-1) 100000000) RatQ.zero RatQ.zero,
    emitGateVector "f8_gate_3_w2_mirage" w2OutwardRLo w2OutwardRMaxHi RatQ.one RatQ.one,
    emitGateVector "f8_gate_4_w3_terminal" w3OutwardLo w3OutwardHi RatQ.zero RatQ.zero,
    emitGateVector "f8_gate_5_slack_lo_fail" (mkQ 1 10) (mkQ 1 1) (mkQ (-1) 1000000) RatQ.one,
    emitGateVector "f8_gate_6_slack_hi_fail" (mkQ 1 10) (mkQ 1 1) RatQ.one (mkQ (-1) 1000000),
    emitGateVector "f8_gate_7_infeas_negative_slacks" (mkQ (-5) 1) (mkQ (-1) 2) (mkQ (-1) 10) RatQ.one
  ]
  let ch1 : List String := [
    emitChannel1Vector "f8_ch1_0_nominal_safe" (mkQ 3167 100) (mkQ 1 5) (mkQ 30 1) (mkQ (-5) 1) (mkQ 15 1),
    emitChannel1Vector "f8_ch1_1_active_intervene" (mkQ 3167 100) (mkQ 1 5) (mkQ 20 1) (mkQ (-5) 1) (mkQ 15 1),
    emitChannel1Vector "f8_ch1_2_boundary_tight" (mkQ 25 1) (mkQ 1 10) (mkQ 125 10) (mkQ (-2) 1) (mkQ 10 1),
    emitChannel1Vector "f8_ch1_3_alpha_one" (mkQ 20 1) RatQ.one (mkQ (-3) 1) (mkQ (-4) 1) (mkQ 10 1),
    emitChannel1Vector "f8_ch1_4_zero_hnow" RatQ.zero (mkQ 1 4) (mkQ (-2) 1) (mkQ (-5) 1) (mkQ 5 1),
    emitChannel1Vector "f8_ch1_5_exact_u_max" (mkQ 30 1) (mkQ 1 10) (mkQ 17 1) (mkQ (-5) 1) (mkQ 10 1),
    emitChannel1Vector "f8_ch1_6_small_decay" (mkQ 100 3) (mkQ 1 20) (mkQ 25 1) (mkQ (-5) 1) (mkQ 15 1),
    emitChannel1Vector "f8_ch1_7_infeasible_headroom" (mkQ 30 1) (mkQ 1 10) (mkQ 5 1) (mkQ (-5) 1) (mkQ 10 1)
  ]
  gates ++ ch1

private def renderGoldenVectorsJson : String :=
  let allVecs : List String :=
    buildFamily1 ++ buildFamily2 ++ buildFamily3 ++ buildFamily4 ++
    buildFamily5 ++ buildFamily6 ++ buildFamily7 ++ buildFamily8
  let lines := allVecs.map fun v => "    " ++ v
  let vecsBlock := "[\n" ++ String.intercalate ",\n" lines ++ "\n  ]"
  "{\n" ++
  "  \"schema_version\": \"cbffiltercert.golden_vectors.v1\",\n" ++
  "  \"paper_arxiv\": \"2611.21075\",\n" ++
  "  \"total_vectors\": " ++ toString allVecs.length ++ ",\n" ++
  "  \"families\": 8,\n" ++
  "  \"vectors_per_family\": 16,\n" ++
  "  \"vectors\": " ++ vecsBlock ++ "\n" ++
  "}\n"

def main (args : List String) : IO Unit := do
  let payload := renderGoldenVectorsJson
  if args.contains "--stdout" then
    IO.print payload
  else
    let outPath : System.FilePath := "../artifacts/golden_vectors.json"
    IO.FS.writeFile outPath payload
    IO.println s!"Wrote {outPath} ({payload.length} chars)"
