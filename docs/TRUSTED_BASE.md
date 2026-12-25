# CbfFilterCert Trusted Computing Base (Anti-Goodhart Dual-TCB)

This document audits the exact Trusted Computing Base (TCB) of `cbffiltercert-frontier` (`CbfFilterCert`, `arXiv:2611.21075v1`), reconciling `scripts/trust_audit.py` against Connectome `rc trust-audit boundary` (`0`-LOC delta across all `24` source files, `0 sorry`, `beta_audit = 0.0%`).

---

## 1. Anti-Goodhart Dual-TCB Summary

Under our **Anti-Goodhart Dual-TCB** rule, vendored shared libraries (`lean/Vendor/ConstellationCoreSingle.lean`, `ConstellationCore v1.5.0`, DOI [`10.5281/zenodo.25448872`](https://doi.org/10.5281/zenodo.25448872), LF SHA-256 `81612c0a66d0f6a78d5bf24e82d7f6deb6fae7819a8c57b4f40f1d01357256fc`, `225,993` B, `5,019` raw lines / `4,109` stripped code LOC) are **strictly excluded** from the project-owned Tier-1 denominator so vendored code can never artificially dilute the human-audited specification budget (`<= 5.00%`).

### 4-Strata Project-Owned Accounting (Normative Tier-1 Budget)

| Stratum | Scope | Files | Stripped Code LOC | Share of Project LOC |
| :---: | :--- | :---: | :---: | :---: |
| **Stratum 1** | **Tier-1 Normative Spec** (`lean/CbfFilterCert/Spec/SecuritySpec.lean`) | `1` | **`38`** | **`0.4781%`** (`<= 5.00%`) |
| **Stratum 2** | **Tier-2 Models & Pillar Specs** (`Core.lean` + `Spec/*.lean`) | `6` | `1,325` | `16.6709%` |
| **Stratum 3** | **Disjoint Lean Proofs & Harnesses** (`Proofs/*.lean`, `CbfFilterCert.lean`, `VerifyAxioms.lean`, `Challenge.lean`, `EmitGoldenVectors.lean`) | `9` | `4,291` | `53.9884%` |
| **Stratum 4** | **Safe Host Python** (`python/`, `scripts/`, `tests/`) | `7` | `2,294` | `28.8626%` |
| **Total (Project)** | **4-Strata Project-Owned Total** | **`23`** | **`7,948`** | **`100.0000%`** |

### 5-Strata Full-Repository Sum & `rc trust-audit boundary` Reconciliation

| Accounting View | Stripped Code LOC | Formula / Reconciliation |
| :--- | :---: | :--- |
| **Stratum 5 (Vendored Canon, Excluded)** | `4,109` | `lean/Vendor/ConstellationCoreSingle.lean` (`v1.5.0`, `PIN_VERIFIED`, `29` canon refs, `0` duplicates) |
| **5-Strata Full-Repo Total** | **`12,057`** | `7,948 + 4,109 = 12,057` (full-repo Tier-1 ratio `38 / 12,057 = 0.3152%`) |
| **`rc trust-audit boundary` (`machine_verified_loc`)** | `9,763` | `38 + 1,325 + 4,291 + 4,109 = 9,763` across `17` positive Lean files (`0 sorry`, `0` boundary items) |
| **`rc trust-audit boundary` (`safe_host_loc`)** | `2,294` | Exact match across `7` Python files (`0` `eval`/`exec`/`shell=True`/`os.system` calls) |
| **LOC Delta (`scripts/trust_audit.py` vs. `rc`)** | **`0`** | `files_scanned = 24`, `total_loc = 12,057`, `beta_audit = 0.0%`, verdict `PASS_BOUNDARY_WITHIN_BUDGET` |

---

## 2. Transitive Tier-1 Import Closure

`lean/CbfFilterCert/Spec/SecuritySpec.lean` imports **strictly** `Vendor.ConstellationCoreSingle` and zero project-owned Tier-2 modules. Consequently, the **transitive project-owned Tier-1 import closure** equals `SecuritySpec.lean` alone: **`38` LOC (`0.4781%`)**.

All 10 normative `Prop` definitions in `SecuritySpec.lean` (`InBoxSpec`, `FeasibleCbfSpec`, `PointwiseFeasibilityIffSpec`, `IncrementReductionSpec`, `MonotoneDualPathSpec`, `FiniteEventsCapSpec`, `GlobalOptUniqueSpec`, `MonotoneRedistributionSpec`, `VerifiedGateSoundSpec`, and `Channel1BarrierSafeSpec`) contain zero `ite` branches inside `Prop`, never call Tier-2 solver implementations in hypotheses, and have **0 orphaned predicates** (every predicate is discharged by universal theorems in `Proofs/` and mirrored in `lean/Challenge.lean`).

---

## 3. Complete Per-File LOC Ledger (`artifacts/trust_boundary_report.json`)

| File | Stratum | Stripped Code LOC |
| :--- | :--- | :---: |
| `lean/CbfFilterCert/Spec/SecuritySpec.lean` | Stratum 1 (Tier-1 Spec) | `38` |
| `lean/CbfFilterCert/Core.lean` | Stratum 2 (Tier-2 Model) | `952` |
| `lean/CbfFilterCert/Spec/PointwiseFeasibility.lean` | Stratum 2 (Tier-2 Model) | `53` |
| `lean/CbfFilterCert/Spec/ScalarDualPath.lean` | Stratum 2 (Tier-2 Model) | `68` |
| `lean/CbfFilterCert/Spec/BreakpointSweep.lean` | Stratum 2 (Tier-2 Model) | `52` |
| `lean/CbfFilterCert/Spec/SaturationRedistribution.lean` | Stratum 2 (Tier-2 Model) | `93` |
| `lean/CbfFilterCert/Spec/VerifiedIntervalGate.lean` | Stratum 2 (Tier-2 Model) | `107` |
| `lean/CbfFilterCert/Proofs/PointwiseFeasibility.lean` | Stratum 3 (Disjoint Proofs) | `224` |
| `lean/CbfFilterCert/Proofs/ScalarDualPath.lean` | Stratum 3 (Disjoint Proofs) | `991` |
| `lean/CbfFilterCert/Proofs/BreakpointSweep.lean` | Stratum 3 (Disjoint Proofs) | `689` |
| `lean/CbfFilterCert/Proofs/SaturationRedistribution.lean` | Stratum 3 (Disjoint Proofs) | `949` |
| `lean/CbfFilterCert/Proofs/VerifiedIntervalGate.lean` | Stratum 3 (Disjoint Proofs) | `364` |
| `lean/CbfFilterCert.lean` | Stratum 3 (Disjoint Proofs) | `63` |
| `lean/VerifyAxioms.lean` | Stratum 3 (Disjoint Proofs) | `333` |
| `lean/Challenge.lean` | Stratum 3 (Disjoint Proofs) | `259` |
| `lean/EmitGoldenVectors.lean` | Stratum 3 (Disjoint Proofs) | `419` |
| `lean/Vendor/ConstellationCoreSingle.lean` | Stratum 5 (Vendored Canon, Excluded) | `4,109` |
| `python/cbf_filter.py` | Stratum 4 (Safe Host) | `580` |
| `python/verify_parity.py` | Stratum 4 (Safe Host) | `206` |
| `scripts/channel1_connectome_cbf_audit.py` | Stratum 4 (Safe Host) | `246` |
| `scripts/trust_audit.py` | Stratum 4 (Safe Host) | `363` |
| `scripts/verify_all.py` | Stratum 4 (Safe Host) | `394` |
| `tests/test_cbffiltercert.py` | Stratum 4 (Safe Host) | `295` |
| `tests/test_red_team.py` | Stratum 4 (Safe Host) | `210` |

---

## 4. Scanner Hard-Negative Self-Tests & Negative Controls

- **Hard-Negative Scanner Self-Tests (`8 / 8` PASS via `scripts/trust_audit.py --self-test`):**
  1. `anti_goodhart_vendor_excluded`: proves a 600-LOC vendored canon file cannot dilute a project-owned Tier-1 breach below `5.0%`.
  2. `reject_lean_sorry_after_string_double_dash`: rejects `sorry` placed on the same line after `"--"` inside a Lean string literal.
  3. `reject_lean_sorry_after_quote_char_literal`: rejects `sorry` following a Lean `'"'` character literal.
  4. `reject_lean_hole_after_primed_ident`: ensures primed identifiers (`s'`) never mask subsequent `sorry` holes.
  5. `reject_lean_native_decide_after_nested_comment`: strips nested `/- ... /- ... -/ ... -/` comments and catches trailing `native_decide`.
  6. `reject_python_eval_after_string_literal`: stdlib `tokenize`-based Python audit catches `eval` after benign string literals with zero file exemptions.
  7. `reject_python_shell_true_and_os_system`: rejects `subprocess.run(..., shell=True)` and `os.system(...)`.
  8. `accept_benign_python_string_literal`: avoids false positives on harmless quoted strings.
- **Lean Negative Controls (`8 / 8` genuine `rc = 1` kernel refutations under `lean/neg/`):**
  - `neg_01_prop1_infeasible_claimed_feasible.lean`
  - `neg_02_remark1_preclip_claimed_optimal.lean`
  - `neg_03_lemma1_dual_path_reversed.lean`
  - `neg_04_thm1_terminal_b_eq_M_wrong_u.lean`
  - `neg_05_prop2_algo2_wrong_pass_bound.lean`
  - `neg_06_prop3_w2_mirage_claimed_feasible.lean`
  - `neg_07_eq21_w3_terminal_claimed_infeasible.lean`
  - `neg_08_channel1_connectome_unsafe_zero_action.lean`

---

## 5. Modeling Boundaries & Explicit Assumptions

1. **Lean Kernel & Multi-Kernel Replay TCB:** Trust in the mathematical proofs rests on the Lean `4.37.0` Pure-`Init` kernel independently cross-checked by the Palomar 5-kernel replay suite (`lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, `con-ron`) over axioms strictly $`\subseteq \{\mathrm{propext}\}`$.
2. **Exact Rational Representation (`ConstellationCore.RatQ`):** `RatQ` represents exact rationals with positive natural denominators (`den > 0`); proofs establish exact rational optimality and soundness without floating-point approximation inside the Lean solver models.
3. **Python Runtime & IEEE-754 Directed Rounding:** `python/cbf_filter.py` uses Python's standard library (`fractions.Fraction`, `math.nextafter`) with zero third-party runtime dependencies. The `float64` outward-interval verifier assumes standard IEEE-754 binary64 arithmetic (`FE_TONEAREST`) and guarantees fail-closed `UNRESOLVED_NUMERICAL` whenever directed rounding intervals straddle zero.
4. **Channel-1 Read-Only Isolation:** `scripts/channel1_connectome_cbf_audit.py` copies any local SQLite state into a disposable `TemporaryDirectory()` before opening `?mode=ro` and never mutates external Connectome databases or ledgers (`external_writes = 0`, `gpu_vram_mib = 0`).
