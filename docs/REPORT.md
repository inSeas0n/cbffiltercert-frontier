# CbfFilterCert Technical Report: Pure-`Init` Lean `4.37.0` Formal Verification of Finite-Step Input-Constrained CBF Safety Filters (`arXiv:2611.21075v1`)

**Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID `0009-0007-1081-324X` · `https://jordanendres.com`)  
**AI Verification Assistance:** Antigravity (`Gemini 4 Neon (XHigh)`); all Lean `4.37.0` theorems, negative controls, exact golden-vector parity checks, and independent kernel replays were machine-verified.  
**Date:** `2026-12-25` · **Toolchain:** `leanprover/lean4:v4.37.0` (Pure `Init`, `0` Mathlib, `0 sorryAx`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly $`\subseteq \{\mathrm{propext}\}`$) · **Compute:** `0 B` GPU  
**Primary Formalized Source:** Johannes Autenrieb, Mark Spiller, and Mayank S. Jha, *"Finite-Step Algorithms for Input-Constrained Control Barrier Function-Based Safety Filters,"* `arXiv:2611.21075v1` (2026-11-16) [1].  
**Non-Affiliation Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by the authors of `arXiv:2611.21075v1`, DLR, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.

---

## 1. Executive Summary

Control Barrier Function quadratic programs (CBF-QPs) [2] enforce pointwise forward invariance of a safe set by projecting a nominal control command onto a linear halfspace subject to actuator bounds. Autenrieb, Spiller, and Jha [1] replace iterative general-purpose QP solvers with two exact finite-step algorithms tailored to diagonal quadratic costs under box constraints, together with an outward-rounded floating-point verification gate inspired by verified numerical methods [4] and continuous quadratic knapsack breakpoint search [3].

`CbfFilterCert` provides a complete, zero-Mathlib, Pure-`Init` Lean `4.37.0` formalization of all five mathematical pillars of `arXiv:2611.21075v1` [1] over exact vendored `ConstellationCore v1.5.0` rationals (`ConstellationCoreSingle.lean`, LF SHA-256 `81612c0a66d0f6a78d5bf24e82d7f6deb6fae7819a8c57b4f40f1d01357256fc`, `225,993` B, `4,109` stripped code LOC, excluded from the project-owned Tier-1 TCB denominator), paired with a zero-dependency Python exact-rational and outward IEEE-754 interval reference engine (`python/cbf_filter.py`), a 4-class adversarial red-team suite (`tests/test_red_team.py`), a Section VII-B longitudinal angle-of-attack (AoA) flight-envelope protection replay, and a strictly read-only Channel-1 Connectome Evergreen surface-budget CBF audit (`scripts/channel1_connectome_cbf_audit.py`).

### Headline Verified Metrics

| Verification Gate | Verified Measurement | Primary Artifact |
| :--- | :--- | :--- |
| **Lean `4.37.0` Build (`lake_dir = "lean"`)** | **59 / 59** Lake jobs (`17` positive modules: `16` project-owned + `1` vendored canon), `0` warnings (`-DwarningAsError=true -Dwarn.sorry=true`), `0` Mathlib | `lean/lakefile.toml` |
| **Exhaustive Public Axiom Audit** | **166 / 166** project-owned public theorems audited (`10 []`, `156 [propext]`, `0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`) + **254** vendored canon = **420** public theorems total | `lean/VerifyAxioms.lean` |
| **Palomar `Challenge.lean` Mirror** | **33** anonymous `example` restatements, **36** `#guard_msgs` axiom pins (`5 []`, `31 [propext]`), `comparator_hash = c8bd6eba...399f34` | `lean/Challenge.lean`, `comparator.json` |
| **Lowercase Negative Controls** | **8 / 8** `lean/neg/neg_01..08.lean` fail genuinely (`rc = 1`, `0` import/syntax failures) | `lean/neg/` |
| **Lean-to-Python Golden Parity** | **128 / 128** balanced exact-rational vectors (`8` families × `16`, `55` Algorithm 2 cross-checked), `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0` | `artifacts/golden_vectors.json`, `artifacts/parity_receipt.json` |
| **Adversarial Red-Team & AoA Replay** | **4 / 4** red-team classes (`RT1`–`RT4`) pass; `2,200`-step Section VII-B AoA filter (`1,088` modified steps) keeps $`\max \alpha = 0.240000\,\mathrm{rad}`$ ($`\min h = 0.0\,\mathrm{rad}`$) vs. unfiltered $`0.411082\,\mathrm{rad}`$ | `tests/test_red_team.py`, `tests/test_cbffiltercert.py` |
| **Channel-1 Connectome Evergreen CBF** | Strictly read-only (`?mode=ro`, `0` external writes, `0 B` GPU); 1D exact $`u^\star = 11/3`$; 4-knob Algo 1 == Algo 2 $`u^\star = [17/7, 17/14, 17/7, 17/21]`$ | `artifacts/channel1_cbf_audit.json` |
| **Anti-Goodhart Dual TCB** | **Tier-1:** `38` LOC (**`0.4781%`** `<= 5.00%` of `7,948` project LOC); **Vendor (`4,109` LOC):** excluded (`12,057` full-repo LOC, `0.3152%`, `0`-LOC delta vs. `rc`) | `docs/TRUSTED_BASE.md`, `artifacts/trust_boundary_report.json` |

---

## 2. Exact Mathematical Problem Statement (`arXiv:2611.21075v1` Eqs. 1–21)

At a fixed state $x$, the pointwise input-constrained CBF-QP in Section II of [1] (Eqs. 1–4) is defined over exact rationals $`a \in \mathbb{Q}^n`$, $`b \in \mathbb{Q}`$, positive diagonal weights $`w_i > 0`$, nonempty actuator bounds $`u_{\min,i} < u_{\max,i}`$ defining the box $`\mathcal{U} = \prod_{i=1}^n [u_{\min,i}, u_{\max,i}]`$, and nominal command $`u_{\mathrm{nom}} \in \mathbb{Q}^n`$ (not assumed admissible in $`\mathcal{U}`$):

$$\min_{u \in \mathcal{U}} J(u) = \frac{1}{2} \sum_{i=1}^{n} w_i \bigl(u_i - u_{\mathrm{nom},i}\bigr)^2 \quad \text{subject to} \quad a^\top u \ge b.$$

Following Eqs. (5)–(6) and (10)–(12) of [1], each coordinate $i$ admits an aligned extreme bound $`\bar{u}_i`$ ($`u_{\max,i}`$ when $`a_i > 0`$, $`u_{\min,i}`$ when $`a_i < 0`$, and $`\mathrm{clip}(u_{\mathrm{nom},i}, u_{\min,i}, u_{\max,i})`$ when $`a_i = 0`$), maximal available CBF authority

$$M = a^\top \bar{u} = \sum_{i=1}^{n} \max\bigl(a_i u_{\min,i}, a_i u_{\max,i}\bigr),$$

and a scalar dual trajectory $`u_i(\lambda) = \mathrm{clip}\bigl(u_{\mathrm{nom},i} + \lambda a_i / w_i,\, u_{\min,i},\, u_{\max,i}\bigr)`$ with aggregate CBF authority $`\phi(\lambda) = a^\top u(\lambda)`$ for $`\lambda \ge 0`$. Whenever $`a_i \ne 0`$, letting $`\check{u}_i`$ denote the box bound opposite to $`\bar{u}_i`$, coordinate $i$ enters the active linear region at release breakpoint $`\lambda_i^{\mathrm{rel}} = w_i (\check{u}_i - u_{\mathrm{nom},i}) / a_i`$ and saturates at $`\lambda_i^{\mathrm{sat}} = w_i (\bar{u}_i - u_{\mathrm{nom},i}) / a_i`$.

---

## 3. Five-Pillar Pure-`Init` Lean `4.37.0` Proof Architecture

All five pillars connect to the 38-LOC declarative Tier-1 contract in `lean/CbfFilterCert/Spec/SecuritySpec.lean` (10 normative `Prop` definitions, zero `ite` inside `Prop`, zero orphaned predicates), culminating in the unified capstone theorem `CbfFilterCert.cbffiltercert_frontier_complete_pack`.

### Pillar 1 (P1): Pointwise Feasibility, Position+Rate Reduction, & Remark 1 Counterexample

- **Proposition 1 & Eq. (6) (`lean/CbfFilterCert/Proofs/PointwiseFeasibility.lean`):** `CbfFilterCert.Proofs.prop1_aligned_in_box` proves $`\bar{u} \in \mathcal{U}`$, `CbfFilterCert.Proofs.prop1_aligned_dot_eqv_M` proves $`a^\top \bar{u} = M`$, `CbfFilterCert.Proofs.prop1_dot_le_M` proves $`a^\top u \le M`$ for all $`u \in \mathcal{U}`$, and `CbfFilterCert.Proofs.prop1_pointwise_feasibility_iff` closes the exact equivalence $`(\exists u \in \mathcal{U},\, a^\top u \ge b) \iff b \le M`$. The degenerate zero-gradient case $`a = 0`$ is certified separately in `CbfFilterCert.Proofs.prop1_zero_a_feasibility_iff` ($`\text{feasible} \iff b \le 0`$).
- **Position & Rate Increment Reduction (Eqs. 7–9 of [1]):** `CbfFilterCert.Proofs.eq7_9_position_rate_increment_reduction` proves that shifting to $`v = u - u_{\mathrm{prev}}`$ with $`v_{\min,i} = \max(u_{\min,i} - u_{\mathrm{prev},i}, T_s \dot{u}_{\min,i})`$, $`v_{\max,i} = \min(u_{\max,i} - u_{\mathrm{prev},i}, T_s \dot{u}_{\max,i})`$, $`v_{\mathrm{nom}} = u_{\mathrm{nom}} - u_{\mathrm{prev}}`$, and $`\tilde{b} = b - a^\top u_{\mathrm{prev}}`$ preserves exact admissibility, the CBF halfspace inequality, and the exact quadratic objective $`J`$.
- **Remark 1 Pre-Clipping Suboptimality Witness (W1):** `CbfFilterCert.Proofs.remark1_preclipping_strictly_suboptimal` constructs an explicit 2D instance with $`a = (1, 1)`$, $`b = 1`$, $`W = (1, 1)`$, and inadmissible $`u_{\mathrm{nom}} = (-10, 0) \notin [0, 1]^2`$ where exact optimal command $`u^\star = (0, 1)`$ achieves cost $`J^\star = 101/2`$ (`CbfFilterCert.Proofs.remark1_opt_cost_eqv`, `0` axioms), strictly smaller than the pre-clipped filter command $`u_{\mathrm{pc}} = (1/2, 1/2)`$ with cost $`J_{\mathrm{preclip}} = 221/4`$ (`CbfFilterCert.Proofs.remark1_preclip_cost_eqv`, `0` axioms), matching Remark 1 of [1].

### Pillar 2 (P2): Scalar Dual Path, Piecewise Affinity, & Breakpoint Event Cap

- **Eq. (12) Breakpoint Ordering & Admissible Signs (`lean/CbfFilterCert/Proofs/ScalarDualPath.lean`):** `CbfFilterCert.Proofs.eq12_lamRel_lt_lamSat` proves $`\lambda_i^{\mathrm{rel}} < \lambda_i^{\mathrm{sat}}`$ for every $`a_i \ne 0`$, and `CbfFilterCert.Proofs.eq12_admissible_breakpoint_signs` proves $`\lambda_i^{\mathrm{rel}} \le 0 \le \lambda_i^{\mathrm{sat}}`$ whenever $`u_{\mathrm{nom}} \in \mathcal{U}`$.
- **Lemma 1 (Eq. 11) Piecewise Affinity & Monotonicity:** `CbfFilterCert.Proofs.lemma1_phi_affine_on_breakpoint_free_interval` proves $`\phi(\mu) = \phi(\lambda_1) + \phi'_+(\lambda_1)(\mu - \lambda_1)`$ on every breakpoint-free interval $`[\lambda_1, \lambda_2]`$; `CbfFilterCert.Proofs.lemma1_dual_lagrangian_excess` establishes the exact strong-convexity Lagrangian identity; and `CbfFilterCert.Proofs.lemma1_phi_nondecreasing` proves `MonotoneDualPathSpec` ($`\phi`$ is nondecreasing on $`[0, \infty)`$).
- **Lemma 2 Event Complexity Bounds:** `CbfFilterCert.Proofs.lemma2_positive_events_le_2n` proves strictly positive breakpoint events satisfy $`\le 2n`$ in general, `CbfFilterCert.Proofs.lemma2_admissible_events_le_n` proves $`\le n`$ pure saturation events when $`u_{\mathrm{nom}} \in \mathcal{U}`$, and `CbfFilterCert.Proofs.lemma2_finite_events_cap_spec` links both bounds to Tier-1 `FiniteEventsCapSpec`.

### Pillar 3 (P3): Algorithm 1 Exact Breakpoint Sweep, KKT Optimality, & Terminal Boundary

- **KKT Global Optimality & Strict Uniqueness (`lean/CbfFilterCert/Proofs/BreakpointSweep.lean`):** `CbfFilterCert.Proofs.thm1_kkt_objective_excess` and `CbfFilterCert.Proofs.thm1_kkt_global_optimality_and_uniqueness` prove that any $`\lambda^\star \ge 0`$ with $`\phi(\lambda^\star) = b`$ yields the unique global minimizer $`u(\lambda^\star)`$ satisfying Tier-1 `GlobalOptUniqueSpec`. The inactive-constraint branch $`\phi(0) \ge b`$ is closed by `CbfFilterCert.Proofs.thm1_unconstrained_clip_optimal`.
- **Exact Terminal Boundary $`b = M`$:** `CbfFilterCert.Proofs.thm1_terminal_boundary_b_eq_M_unique` proves that when $`b = M`$, every active coordinate ($`a_i \ne 0`$) is forced to its aligned extreme $`\bar{u}_i`$, while every inactive coordinate ($`a_i = 0`$) takes $`\mathrm{clip}(u_{\mathrm{nom},i}, u_{\min,i}, u_{\max,i})`$, so $`\bar{u}`$ is the unique global minimizer.
- **End-to-End Algorithm 1 Soundness (Theorem 1 & Eq. 14 of [1]):** `CbfFilterCert.Proofs.thm1_algo1_soundness_and_uniqueness` certifies the executable Lean breakpoint sweep `algo1BreakpointSweep` (including coincident-breakpoint deduplication, slope-plateau handling, and exact terminal boundary return) against `GlobalOptUniqueSpec` and `FiniteEventsCapSpec`.

### Pillar 4 (P4): Algorithm 2 Saturation–Redistribution Monotonicity & $`\le n`$ Pass Bound

- **Proposition 2 & Eq. (17) Arbitrary-n Redistribution Identity (`lean/CbfFilterCert/Proofs/SaturationRedistribution.lean`):** `CbfFilterCert.Proofs.prop2_eq17_redistribution_lambda_identity` proves the exact algebraic redistribution step for any active-set partition $(F, V)$ with $`V \subseteq F`$:

$$\lambda_{\mathrm{new}} - \lambda_{\mathrm{old}} = \frac{\sum_{i \in V} a_i (\tilde{u}_i - \bar{u}_i)}{\sum_{i \in F \setminus V} a_i^2 / w_i}.$$

- **Strict Multiplier Increase & Zero Actuator Release:** `CbfFilterCert.Proofs.prop2_eq17_strict_lambda_increase` proves $`\lambda_{\mathrm{old}} < \lambda_{\mathrm{new}}`$ whenever $`V \ne \emptyset`$ and remaining slope $`D_{F \setminus V} > 0`$; `CbfFilterCert.Proofs.prop2_zero_actuator_release` proves that once coordinate $i$ saturates ($`\lambda_i^{\mathrm{sat}} \le \lambda_{\mathrm{old}}`$), it remains permanently saturated at $`\bar{u}_i`$ under all subsequent strictly larger multipliers.
- **End-to-End Algorithm 2 Soundness & Pass Cap:** `CbfFilterCert.Proofs.prop2_algo2_soundness_optimality_and_pass_bound` proves that for any admissible $`u_{\mathrm{nom}} \in \mathcal{U}`$, the executable `algo2SaturationRedistribution` solver is feasible iff $`b \le M`$, satisfies `GlobalOptUniqueSpec` (hence agrees identically with Algorithm 1), and terminates in at most $n$ passes; `CbfFilterCert.Proofs.prop2_monotone_redistribution_spec` binds both guarantees to Tier-1 `MonotoneRedistributionSpec`.

### Pillar 5 (P5): Verified Outward-Interval Gate (Prop. 3, Eq. 21), Mirage Witnesses, & Channel-1 Connectome CBF

- **Outward Rational Interval Arithmetic (`lean/CbfFilterCert/Proofs/VerifiedIntervalGate.lean`):** `CbfFilterCert.Proofs.ivAdd_contains`, `CbfFilterCert.Proofs.ivSub_contains`, `CbfFilterCert.Proofs.ivMul_contains`, and `CbfFilterCert.Proofs.ivDot_contains` prove enclosure soundness of interval dot products and residual bounds.
- **Proposition 3 & Eq. (21) 3-Way Gate Soundness:** `CbfFilterCert.Proofs.prop3_eq21_verified_interval_gate_sound`, `CbfFilterCert.Proofs.prop3_certified_feasible_implies_exact_cbf`, `CbfFilterCert.Proofs.eq21_certified_infeasible_implies_no_feasible_u`, and `CbfFilterCert.Proofs.prop3_eq21_bounds_mutually_exclusive` prove that `CERTIFIED_FEASIBLE` implies exact feasibility $`u \in \mathcal{U} \land a^\top u \ge b`$, `CERTIFIED_INFEASIBLE` implies $`\forall u \in \mathcal{U},\, a^\top u < b`$, and both verdicts are mutually exclusive—leaving numerical boundary ambiguity honestly classified as `UNRESOLVED_NUMERICAL`.
- **Section V Mirage Witnesses (W2 & W3, `0` axioms):** `CbfFilterCert.Proofs.sec5_w2_float64_sign_flip_mirage_caught` formalizes a naive positive `float64` residual ($`+10^{-12}`$) masking a true negative violation ($`-5 \times 10^{-12}`$) whose outward lower bound ($`-8 \times 10^{-12}`$) forces `UNRESOLVED_NUMERICAL`. `CbfFilterCert.Proofs.sec5_w3_terminal_boundary_honest_unresolved` formalizes the exact terminal boundary $`b = M`$ where symmetric rounding brackets $0$ ($`[-10^{-12}, +10^{-12}]`$), certifying honest `UNRESOLVED_NUMERICAL` rather than silent acceptance or false infeasibility.
- **Channel-1 Connectome Evergreen CBF Equivalence:** `CbfFilterCert.Proofs.channel1_connectome_cbf_safety` and `CbfFilterCert.Proofs.channel1_connectome_cbf_qp_equivalence` prove that the scalar discrete-time Evergreen surface-budget filter $`h_{\mathrm{next}} \ge (1 - \alpha) h_{\mathrm{now}}`$ satisfies Tier-1 `Channel1BarrierSafeSpec` and coincides identically with the 1D `algo1BreakpointSweep` global minimizer.

---

## 4. Exhaustive Axiom Audit, Palomar Mirror, & Negative Controls

Every single project-owned public theorem across all 16 project Lean modules is pinned in `lean/VerifyAxioms.lean` via `#guard_msgs (whitespace := lax) in #print axioms`, verified under `-DwarningAsError=true -Dwarn.sorry=true`. Zero theorems depend on `Classical.choice`, `Quot.sound`, `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.

| Namespace / Module Group | Zero-Axiom (`[]`) | `[propext]` Only | Total Audited |
| :--- | :---: | :---: | :---: |
| `CbfFilterCert` (`lean/CbfFilterCert.lean`) | `1` | `1` | `2` |
| `CbfFilterCert.Core` (`Core.lean`) | `4` | `93` | `97` |
| `CbfFilterCert.Spec` (`Spec/VerifiedIntervalGate.lean`) | `1` | `0` | `1` |
| `CbfFilterCert.Proofs` — `PointwiseFeasibility.lean` | `2` | `12` | `14` |
| `CbfFilterCert.Proofs` — `ScalarDualPath.lean` | `0` | `21` | `21` |
| `CbfFilterCert.Proofs` — `BreakpointSweep.lean` | `0` | `6` | `6` |
| `CbfFilterCert.Proofs` — `SaturationRedistribution.lean` | `0` | `8` | `8` |
| `CbfFilterCert.Proofs` — `VerifiedIntervalGate.lean` | `2` | `15` | `17` |
| **Project-Owned Subtotal (`lean/VerifyAxioms.lean`)** | **`10`** | **`156`** | **`166`** |
| Vendored `ConstellationCore v1.5.0` Canon | — | — | `254` |
| **Combined Public Theorem Inventory** | — | — | **`420`** |

In `lean/Challenge.lean`, **33** anonymous `example` restatements and **36** `#guard_msgs` axiom pins (`5 []`, `31 [propext]`) mirror all five pillars and the `WireJson` LF-hygiene theorem (`CbfFilterCert.cbffiltercert_wire_json_lf_hygiene`), matched 1:1 by `comparator.json` and `comparator/cbffiltercert.json`. All **8 / 8** lowercase negative controls under `lean/neg/neg_01..08.lean` fail genuinely (`rc = 1`) on `decide` when falsified properties are asserted (`neg_01` infeasible `b > M` claimed feasible, `neg_02` Remark 1 pre-clipping claimed optimal, `neg_03` Lemma 1 dual path monotonicity reversed, `neg_04` Theorem 1 terminal `b = M` wrong command, `neg_05` Proposition 2 Algorithm 2 wrong pass bound, `neg_06` Proposition 3 W2 mirage claimed feasible, `neg_07` Eq. 21 W3 terminal boundary claimed infeasible, and `neg_08` Channel-1 unsafe zero action).

---

## 5. Exact Python Reference Engine, 128-Vector Parity, Red-Team Suite, & Simulations

### 5.1 128-Vector Exact Rational Parity (`python/verify_parity.py`)

`lean/EmitGoldenVectors.lean` emits **128** balanced exact-rational vectors (`artifacts/golden_vectors.json`, `138,238` B, 100% LF via `ConstellationCore.WireJson`) partitioned uniformly into **8 families × 16 vectors** spanning dimensions $`n \in \{1, 2, 4, 8, 16, 32\}`$: `away_from_boundary_admissible`, `inadmissible_unom_remark1`, `exact_terminal_b_eq_M`, `near_terminal_1e10`, `infeasible_b_gt_M`, `tie_storm_and_degenerate`, `aoa_flight_envelope_sec7b`, and `verified_gate_and_channel1`. Independent stdlib Python `python/cbf_filter.py` (`fractions.Fraction` + outward `math.nextafter` IEEE-754 interval gate) matches **128 / 128** vectors bit-for-bit (`55` admissible vectors cross-checked across both Algorithm 1 and Algorithm 2), achieving `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`, and `0` mismatches (`artifacts/parity_receipt.json`).

### 5.2 Four-Class Adversarial Red-Team Suite (`tests/test_red_team.py`)

| Class | Adversarial Scenario | Verified Fail-Closed Outcome |
| :--- | :--- | :--- |
| **RT1** | Remark 1 pre-clipping trap ($`u_{\mathrm{nom}} \notin \mathcal{U}`$) | Exact Algorithm 1 achieves $`J^\star = 101/2 < 221/4 = J_{\mathrm{preclip}}`$ |
| **RT2** | Coincident breakpoint tie-storm ($`\lambda_i^{\mathrm{sat}}`$ ties) | Atomic single-event sweep processes tied coordinates identically across Algorithm 1 & 2 |
| **RT3** | Near-terminal `float64` sign-flip mirage | Naive `float64` residual $`> 0`$ hides exact residual $`< 0`$; outward `float64` Prop. 3 gate rejects as `UNRESOLVED_NUMERICAL` and certifies aligned fallback $`\bar{u}`$ |
| **RT4** | Degenerate $`a = 0`$ & zero-slope plateau | Returns $`\mathrm{clip}(u_{\mathrm{nom}}, u_{\min}, u_{\max})`$ for $`b \le 0`$ and `CERTIFIED_INFEASIBLE` for $`b > 0`$ |

### 5.3 Section VII-B Angle-of-Attack (AoA) Flight-Envelope Protection

Reproducing the 4-actuator longitudinal AoA higher-order CBF-QP benchmark in Section VII-B of [1] (`2,200` discrete steps at $`T_s = 0.01\,\mathrm{s}`$, envelope limit $`\alpha_{\max} = 0.24\,\mathrm{rad}`$, position and rate box reduction via Eqs. 7–9), the exact filtered controller remains feasible on all `2,200` steps, intervenes on `1,088` active envelope steps, and keeps $`\max_k \alpha_k = 0.240000\,\mathrm{rad}`$ ($`\min_k h_k = 0.0\,\mathrm{rad}`$), whereas the unfiltered nominal controller breaches to $`\max_k \alpha_k = 0.411082\,\mathrm{rad}`$ ($`\min_k h_k = -0.171082\,\mathrm{rad}`$).

### 5.4 Channel-1 Connectome Evergreen Surface-Budget CBF Audit

Executing `scripts/channel1_connectome_cbf_audit.py` strictly read-only (`?mode=ro`, `0` external writes, `0 B` GPU) over live Evergreen telemetry ($`S^\star = 200/3`$, $`S_{\mathrm{eff}} = 35`$, $`h_{\mathrm{now}} = 95/3`$, $`\alpha = 1/5`$, target $`h_{\mathrm{next}} \ge 76/3`$) yields exact 1D filter equivalence $`u^\star = 11/3`$ and 4-knob optimal allocation $`u^\star = [17/7, 17/14, 17/7, 17/21]`$ (`lam = 17/7`, `4` Algorithm 1 events, `1` Algorithm 2 pass, exact Algorithm 1 == Algorithm 2). Demonstrating Proposition 3 directly on live data: exact rational evaluation certifies $`R(u^\star) = 0`$ as `CERTIFIED_FEASIBLE`, while binary `float64` rounding of the non-dyadic optimal command yields outward lower bound $`-3.552713678800502 \times 10^{-15}`$ (`UNRESOLVED_NUMERICAL`), triggering the aligned fallback $`\bar{u} = [4, 3, 4, 3]`$ which certifies `CERTIFIED_FEASIBLE` in `float64` with $`r_{\mathrm{lo}} = +6.333333333333327`$.

---

## 6. Anti-Goodhart Dual-TCB Accounting

Both `scripts/trust_audit.py` and `rc trust-audit boundary . --exclude-dir neg` scan the exact same **24** source files (`12,057` total stripped code LOC, **`0`-LOC delta**, `0 sorry`, `beta_audit = 0.0%`). Under Anti-Goodhart accounting, the vendored `ConstellationCore v1.5.0` canon (`4,109` LOC) is strictly excluded from the Tier-1 denominator (`8/8` hard-negative self-tests pass, including `anti_goodhart_vendor_excluded`):

- **Stratum 1 (Tier-1 Spec, `SecuritySpec.lean`):** `38` LOC (**`0.4781%`** `<= 5.00%` of `7,948` project-owned LOC; transitive Tier-1 import closure ex-vendor is `38` LOC).
- **Stratum 2 (Tier-2 Models, `Core.lean` + 5 `Spec/*.lean`):** `1,325` LOC (`16.6709%`).
- **Stratum 3 (Disjoint Proofs & Verification Harnesses, 9 Lean files):** `4,291` LOC (`53.9884%`).
- **Stratum 4 (Safe Host Python, 7 Python files):** `2,294` LOC (`28.8626%`).
- **Stratum 5 (Vendored Canon Excluded, `ConstellationCoreSingle.lean`):** `4,109` LOC (full-repo sum `12,057` LOC, full-repo Tier-1 ratio `0.3152%`).

Complete per-file breakdowns and scanner self-tests are recorded in `docs/TRUSTED_BASE.md` and `artifacts/trust_boundary_report.json`.

---

## 7. Modeling Boundaries & Explicit Assumptions

1. **Exact Rational Field $`\mathbb{Q}`$ vs. Continuous Reals $`\mathbb{R}`$:** All Lean `4.37.0` theorems are mechanized over exact vendored `ConstellationCore.RatQ` (`0` Mathlib). Because the objective $`J`$, linear constraint $`a^\top u \ge b`$, breakpoints $`\lambda_i^{\mathrm{rel}}, \lambda_i^{\mathrm{sat}}`$, and Algorithm 1/2 updates are purely rational algebraic operations, every rational instance has an exact rational global minimizer $`u^\star \in \mathbb{Q}^n`$ and dual multiplier $`\lambda^\star \in \mathbb{Q}_{\ge 0}`$. Continuous-time ODE existence/uniqueness between sampling instants and irrational state trajectories are outside the discrete rational filter boundary.
2. **Diagonal Positive-Definite Metric & Single Linear CBF Inequality:** Following Section II of [1], proofs assume diagonal positive-definite weights $`w_i > 0`$, strict actuator boxes $`u_{\min,i} < u_{\max,i}`$, and a single scalar CBF inequality $`a^\top u \ge b`$ per step. Coupled non-diagonal Hessians ($`W`$ non-diagonal) or simultaneous multi-barrier intersections ($`A u \ge b`$ with $`m \ge 2`$ rows) are outside scope.
3. **Outward Interval Gate Soundness Assumptions (Proposition 3):** Lean Theorem `CbfFilterCert.Proofs.prop3_eq21_verified_interval_gate_sound` proves soundness conditionally on valid outward enclosures (`rLo <= exactRes`, `dLo <= exactSlacks`, `maxGap <= rMaxHi`), which the Lean rational interval operations (`ivDot_contains`) establish unconditionally for rational bounds and the Python `float64` engine implements via IEEE-754 `math.nextafter` directed rounding with exact-zero guards (assuming IEEE-754 binary64 arithmetic without denormal flush-to-zero hardware overrides).
4. **Read-Only Telemetry Snapshot Scope:** Channel-1 Evergreen audits read local Connectome telemetry strictly read-only (`?mode=ro`, `0` writes) and verify the discrete single-step barrier update rather than claiming end-to-end closed-loop governance convergence across external human workflows.

---

## 8. References

1. Johannes Autenrieb, Mark Spiller, and Mayank S. Jha, "Finite-Step Algorithms for Input-Constrained Control Barrier Function-Based Safety Filters," `arXiv:2611.21075v1`, 2026. https://arxiv.org/abs/2611.21075v1
2. Aaron D. Ames, Xiangru Xu, Jessy W. Grizzle, and Paulo Tabuada, "Control Barrier Function Based Quadratic Programs for Safety Critical Systems," *IEEE Transactions on Automatic Control*, vol. 62, no. 8, pp. 3861–3876, 2017. https://doi.org/10.1109/TAC.2016.2638961
3. Krzysztof C. Kiwiel, "Breakpoint searching algorithms for the continuous quadratic knapsack problem," *Mathematical Programming*, vol. 112, no. 2, pp. 473–491, 2008. https://doi.org/10.1007/s10107-006-0050-z
4. Siegfried M. Rump, "Verification methods: Rigorous results using floating-point arithmetic," *Acta Numerica*, vol. 19, pp. 287–449, 2010. https://doi.org/10.1017/S096249291000005X
