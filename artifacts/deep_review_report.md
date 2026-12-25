# Adversarial Blind Deep Review: `CbfFilterCert` (`arXiv:2611.21075v1`)

## Final Executive Verdict: `PASS`

**Summary Judgment:** The Pure-`Init` Lean `4.37.0` mathematical proof tower (`P1`–`P5`), axiom hygiene (`166/166` project public theorems strictly $`\subseteq \{\mathrm{propext}\}`$, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `native_decide`), lowercase negative controls (`8/8` genuine `rc = 1` refutations), exact Lean-to-Python golden-vector parity (`128/128`, `r = 1.0`, `0.0` drift), Anti-Goodhart Dual-TCB accounting (`0.4781%`, `0`-LOC delta vs. `rc`), and read-only Channel-1 Connectome audit (`?mode=ro`, `0` external writes, `0 B` GPU) are **mathematically sound, non-vacuous, and independently verified**.

An initial blind pass surfaced two `MAJOR` documentation/CLI alignment defects (`MAJOR-1`, `MAJOR-2`) and two actionable `MINOR` items (`MINOR-1`, `MINOR-3`), with zero `CRITICAL` defects. All four actionable items were remediated on disk and independently re-verified read-only with **zero remaining `CRITICAL` or `MAJOR` findings**.

---

## Summary Table by Audit Dimension

| Audit Dimension | Status | Findings After Re-Verification | Key Evidence Verified |
| :--- | :---: | :--- | :--- |
| **1. Mathematical & Lean `4.37.0` Soundness / Anti-Vacuity** | **PASS** | `0` CRITICAL, `0` MAJOR, `1` benign packaging note (`MINOR-2`), `2` NOTE | `VerifyAxioms.lean` (`166/166`, `10 []` / `156 [propext]`) & `Challenge.lean` (`33` examples, `36` pins: `5 []` / `31 [propext]`) pass `-D warningAsError=true -D warn.sorry=true`; `10/10` Tier-1 predicates non-tautological & non-orphaned; `8/8` `lean/neg/neg_01..08.lean` fail genuinely (`rc = 1`) on Tier-2 functions. |
| **2. Python Engine, Outward IEEE-754 Rounding, Red-Team & Channel-1** | **PASS** | `0` CRITICAL, `0` MAJOR, `0` open MINOR (`MINOR-1` resolved), `1` NOTE | `0 / 20,000` randomized boundary trials and `0` subnormal/signed-zero/overflow/`NaN`/inverted-box failures in `f64_iv_*` and `verify_float64_candidate`; `128/128` golden parity (`r = 1.0`, `0.0` drift); `15/15` pytest, `0` ruff/ty; Sec. VII-B AoA (`1,088` modified steps, `max_alpha = 0.240000 rad`, `min_h = 0.0 rad` vs. `0.411082 rad` unfiltered); Channel-1 strictly `?mode=ro` via `TemporaryDirectory` snapshot (`0` writes, `0 B` GPU). |
| **3. Anti-Goodhart Dual-TCB, Comparator & Documentation Consistency** | **PASS** | `0` CRITICAL, `0` MAJOR (`MAJOR-1`/`MAJOR-2` resolved), `0` open MINOR (`MINOR-3` resolved) | Dual-TCB (`38 / 7,948 = 0.4781%`, vendor `4,109` LOC excluded, `12,057` full-repo LOC, `0.3152%`, `0`-LOC delta vs. `rc`, `8/8` self-tests), `comparator.json` SHA-256 & `comparator_hash`, LF/UTF-8 hygiene, DOIs, theorem names, `llms.txt` (`2,388 B`), and `AGENTS.md` (`1,880 B`) all match 1:1 with zero stale references. |

---

## Resolution Log (Initial Pass Findings -> Independent Re-Verification)

| Finding | Repo-Relative File(s) | Initial Issue -> Verified Resolution |
| :--- | :--- | :--- |
| **`MAJOR-1`** | `docs/REPORT.md:26,54,122` | **RESOLVED.** Updated Remark 1 W1 prose to exact formalized parameters (`a = (1, 1)`, `b = 1`, `W = (1, 1)`, `u_nom = (-10, 0) ∉ [0, 1]^2`, `u* = (0, 1)` cost `101/2`, `u_pc = (1/2, 1/2)` cost `221/4`, matching `lean/CbfFilterCert/Spec/PointwiseFeasibility.lean:55-76`) and exact Section VII-B AoA metrics (`1,088` modified steps, `max_alpha = 0.240000 rad`, `min_h = 0.0 rad` vs. unfiltered `0.411082 rad`, `min_h = -0.171082 rad`). |
| **`MAJOR-2`** | `README.md:55`, `python/verify_parity.py` | **RESOLVED.** Removed nonexistent `--no-write` flag from `README.md`; `python -B python/verify_parity.py --strict` executes cleanly (`rc = 0`, `128/128`, `r = 1.0`, `0.0` drift). |
| **`MINOR-1`** | `python/cbf_filter.py:527-576`, `tests/test_red_team.py:194-200` | **RESOLVED.** Hardened `verify_float64_candidate` with equal-length validation (`ValueError`) plus `inputs_well_posed` finiteness and `u_min[i] <= u_max[i]` gating both `CERTIFIED_FEASIBLE` and `CERTIFIED_INFEASIBLE` (failing closed to `UNRESOLVED_NUMERICAL` on `NaN` bounds, `NaN u_nom`, inverted boxes, or `-inf u_min`), backed by regression assertions in `tests/test_red_team.py`. |
| **`MINOR-3`** | `docs/TRUSTED_BASE.md:75`, `tests/test_red_team.py:36` | **RESOLVED.** Synced synthetic vendor self-test size (`600-LOC`, matching `scripts/trust_audit.py:295,308`) and replaced internal scratch comment with repo-relative reference `lean/CbfFilterCert/Spec/PointwiseFeasibility.lean (arXiv:2611.21075v1 Remark 1)`. |
| **TCB Sync** | `artifacts/{trust_boundary_report,rc_trust_boundary_receipt,verify_all_report}.json`, `README.md`, `docs/*.md`, `llms.txt`, `formalization.yaml`, `CITATION.cff`, `.zenodo.json`, `codemeta.json`, `assets/hero-{light,dark}.svg` | **VERIFIED (`0`-LOC delta, `0` stale counts).** All receipts, docs, metadata, and dual-theme hero SVGs agree bit-for-bit on `Tier-1 = 38` LOC (`0.4781%` of `7,948` project-owned LOC), `Vendor = 4,109` LOC excluded, and `Full Repo = 12,057` LOC (`0.3152%`). |

---

## Verification of Non-Vacuity, Soundness, and Residual Notes

### 1. Tier-1 Specification & Non-Vacuity Audit
- **Tier-1 Inventory (`lean/CbfFilterCert/Spec/SecuritySpec.lean`, `38` stripped LOC):** All `10` declarative `Prop` definitions import strictly `Vendor.ConstellationCoreSingle`, contain `0` `ite` expressions inside `Prop`, never reference Tier-2 solver implementations in hypotheses, and have `0` orphaned predicates (all `10/10` are discharged in `lean/CbfFilterCert/Proofs/*.lean` and mirrored in `lean/Challenge.lean`).
- **Proof Non-Vacuity (`P1`–`P5`):**
  - `P1`: `prop1_pointwise_feasibility_iff` constructively exhibits `alignedVec P` and bounds arbitrary `u` in box via `prop1_dot_le_M`; `eq7_9_position_rate_increment_reduction` proves exact bi-implication and objective preservation; `remark1_preclipping_strictly_suboptimal` proves exact costs `101/2 < 221/4`.
  - `P2`: `eq12_lamRel_lt_lamSat`, `eq12_admissible_breakpoint_signs`, `lemma1_dual_lagrangian_excess`, `lemma1_phi_affine_on_breakpoint_free_interval`, `lemma1_phi_nondecreasing`, and `lemma2_finite_events_cap_spec` hold non-vacuously for arbitrary `n`.
  - `P3`: `thm1_algo1_soundness_and_uniqueness` proves full executable soundness of `algo1BreakpointSweep` for arbitrary `n : Nat` (including `n = 0`, `a = 0`, coincident tie-storms via `insertUniqueSorted`, zero-slope plateaus, and exact terminal boundary `b = M`).
  - `P4`: `prop2_eq17_redistribution_lambda_identity`, `prop2_eq17_strict_lambda_increase`, `prop2_zero_actuator_release`, and `prop2_algo2_soundness_optimality_and_pass_bound` inductively close `<= n` passes and global optimality under `hadm`.
  - `P5`: `ivDot_contains`, `prop3_eq21_verified_interval_gate_sound`, `prop3_eq21_bounds_mutually_exclusive`, `sec5_w2_float64_sign_flip_mirage_caught`, `sec5_w3_terminal_boundary_honest_unresolved`, `channel1_connectome_cbf_safety`, and `channel1_connectome_cbf_qp_equivalence` close outward-interval soundness, mirage capture, and Connectome 1D CBF equivalence.

### 2. Residual Non-Blocking Notes
- **`MINOR-2` (Packaging Choice):** `CbfFilterCert.cbffiltercert_frontier_complete_pack` (`lean/CbfFilterCert.lean:42-85`) shares an admissible `P` across P1–P4 alongside inadmissible Witness W1, while all standalone P1–P3 theorems hold unconditionally without `hadm`.
- **`NOTE-1` (Mathematical vs. Syntactic Mutual Exclusivity):** Both syntactic verdict disjointness (`prop3_eq21_verified_interval_gate_sound`) and mathematical bound mutual exclusivity (`prop3_eq21_bounds_mutually_exclusive`) are proved.
- **`NOTE-2` (`Challenge.lean` 33 `example`s / 36 Axiom Pins):** All `36` `#guard_msgs` pins match `comparator.json` 1:1; all docs consistently report `33` examples and `36` pins.
- **`NOTE-3` (Conservative 1-ULP Widening):** `f64_iv_mul_points` short-circuits exact zero (`a == 0.0 or u == 0.0`) and conservatively widens non-zero products by 1 ULP—strictly sound and fail-closed.

**Final Sign-Off:** `PASS` — mathematically sound, non-vacuous, internally consistent, and ready for downstream archival/packaging gates.
