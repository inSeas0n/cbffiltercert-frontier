<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="CbfFilterCert v1.0.0: Pure-Init Lean 4.37.0 Verification of Finite-Step Input-Constrained CBF Safety Filters (arXiv:2611.21075v1)" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25448872) · [Agent Index](llms.txt) · [Technical Report](docs/REPORT.md) · [Trusted Base](docs/TRUSTED_BASE.md)
<!-- fleet:constellation:end -->

# CbfFilterCert: Pure-`Init` Lean `4.37.0` Verification of Finite-Step Input-Constrained CBF Safety Filters (`arXiv:2611.21075v1`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25638119.svg)](https://doi.org/10.5281/zenodo.25638119) [![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8)](lean/lean-toolchain)
[![Palomar 5/5](https://img.shields.io/badge/Palomar-5%2F5%20Kernels-0D7A44)](comparator.json)
[![Golden Parity](https://img.shields.io/badge/Golden%20Vectors-128%2F128%20(r%3D1.0)-7C3AED)](artifacts/parity_receipt.json)
[![Dual TCB](https://img.shields.io/badge/Tier--1%20Dual%20TCB-0.4781%25-C5221F)](docs/TRUSTED_BASE.md)
[![License](https://img.shields.io/badge/License-MIT%20%7C%20CC0%20%7C%20CC--BY--4.0-465366)](LICENSE)

Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly $`\subseteq \{\mathrm{propext}\}`$) formal verification and zero-dependency Python exact-rational / outward-interval reference engine for **Johannes Autenrieb, Mark Spiller, and Mayank S. Jha ([`arXiv:2611.21075v1`](https://arxiv.org/abs/2611.21075v1))**, *"Finite-Step Algorithms for Input-Constrained Control Barrier Function-Based Safety Filters"*.

Consumes verbatim vendored **`ConstellationCore v1.5.0`** (`RatQ`, `LinAlg`, `WireJson`; `29` canon refs, `0` duplicates, `PIN_VERIFIED`), certifies all five pillars (`P1`–`P5`) including Algorithm 1, Algorithm 2, Proposition 3 outward-interval verification, Remark 1 & Section V mirage witnesses, and Channel-1 Connectome Evergreen CBF equivalence, and verifies **`128 / 128`** Lean-emitted balanced golden vectors bit-for-bit (`r = 1.0`, `0.0` drift).

## Key Verified Results

| Gate | Measured Result | Artifact / Command |
| :--- | :--- | :--- |
| **Lean `4.37.0` Proof Tower (`lean/`)** | **59 / 59** Lake jobs (`17` positive modules: `16` project + `1` vendored `ConstellationCore v1.5.0`), **166** project public theorems (`10 []`, `156 [propext]`, `0` choice/`Quot.sound`/`sorryAx`) + **254** canon = **420** total | `cd lean && lake build` · [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Palomar `Challenge.lean` 5-Kernel Replay** | **5 / 5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), **33** anonymous `example`s, **36** `#guard_msgs` pins (`5 []`, `31 [propext]`) | [`comparator.json`](comparator.json) · [`lean/Challenge.lean`](lean/Challenge.lean) |
| **Exact Lean-to-Python Golden Parity** | **128 / 128** balanced exact-rational vectors (`8` families × `16`, `55` Algorithm 2 cross-checked) emitted via `ConstellationCore.WireJson`, verified 1:1 against zero-dep `python/cbf_filter.py` (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`) | [`artifacts/parity_receipt.json`](artifacts/parity_receipt.json) · [`python/cbf_filter.py`](python/cbf_filter.py) |
| **Red-Team Suite, AoA Sim & Channel-1 CBF** | **4 / 4** adversarial red-team classes (`RT1`–`RT4`); `2,200`-step Sec. VII-B AoA simulation holds $`\max \alpha \le 0.2405\,\mathrm{rad}`$ vs. unfiltered $`> 0.39\,\mathrm{rad}`$; read-only Channel-1 Connectome CBF audit (`?mode=ro`, `0` writes, `0 B` GPU) | [`tests/test_red_team.py`](tests/test_red_team.py) · [`artifacts/channel1_cbf_audit.json`](artifacts/channel1_cbf_audit.json) |
| **Anti-Goodhart Dual TCB (`24` Code Files)** | **Tier-1:** `38` LOC (**`0.4781%`** `<= 5.00%` of `7,948` project LOC) · **Tier-2:** `1,325` LOC · **Proofs:** `4,291` LOC · **Safe Host:** `2,294` LOC · **Vendor (`4,109` LOC):** excluded (`12,057` full-repo, `0.3152%`, `0`-LOC delta vs. `rc`) | [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) · [`artifacts/trust_boundary_report.json`](artifacts/trust_boundary_report.json) |
| **Negative Controls & Governance Suite** | **8 / 8** lowercase `lean/neg/neg_01..08.lean` genuine kernel refutations (`rc = 1`); **8 / 8** hard-negative `trust_audit` self-tests; **15 / 15** pytest; `0` `ruff` / `ty` diagnostics; `rc reuse-audit` `PIN_VERIFIED` (`29` refs, `0` duplicates) | [`scripts/verify_all.py`](scripts/verify_all.py) · [`artifacts/verify_all_report.json`](artifacts/verify_all_report.json) |

## Five-Pillar Formal Tower (`lean/CbfFilterCert/`)

| Pillar | Lean Module | Certified Theorems & Sharpness Witnesses (`arXiv:2611.21075v1`) | Theorems (`[]` / `[propext]`) |
| :---: | :--- | :--- | :---: |
| **Spec** | [`SecuritySpec.lean`](lean/CbfFilterCert/Spec/SecuritySpec.lean) | Tier-1 normative declarative specification (`38` LOC, `0.4781%`, `0` orphaned): `InBoxSpec`, `FeasibleCbfSpec`, `PointwiseFeasibilityIffSpec`, `IncrementReductionSpec`, `MonotoneDualPathSpec`, `FiniteEventsCapSpec`, `GlobalOptUniqueSpec`, `MonotoneRedistributionSpec`, `VerifiedGateSoundSpec`, `Channel1BarrierSafeSpec` | Spec (`0`) |
| **Core** | [`Core.lean`](lean/CbfFilterCert/Core.lean) | Exact `RatQ` ordered-field algebra, `divRaw`/`cbfClip`/`sumFinRatQ` variational lemmas, and Tier-2 shared primitives | `97` (`4` / `93`) |
| **P1** | [`Proofs/PointwiseFeasibility.lean`](lean/CbfFilterCert/Proofs/PointwiseFeasibility.lean) | **Prop. 1 (Eq. 6):** pointwise feasibility iff $`b \le M`$ with aligned witness $`\bar{u}`$ + degenerate $`a = 0`$; **Eqs. 7–9:** position+rate increment box reduction; **Remark 1 (W1):** pre-clipping suboptimality $`J^\star = 101/2 < 221/4 = J_{\mathrm{preclip}}`$ | `14` (`2` / `12`) |
| **P2** | [`Proofs/ScalarDualPath.lean`](lean/CbfFilterCert/Proofs/ScalarDualPath.lean) | **Eq. 12:** $`\lambda_i^{\mathrm{rel}} < \lambda_i^{\mathrm{sat}}`$ & admissible signs; **Lemma 1 (Eq. 11):** piecewise-affine $`\phi(\lambda)`$, strong-convexity Lagrangian excess, monotonicity; **Lemma 2:** $`\le 2n`$ general / $`\le n`$ admissible positive events | `21` (`0` / `21`) |
| **P3** | [`Proofs/BreakpointSweep.lean`](lean/CbfFilterCert/Proofs/BreakpointSweep.lean) | **Thm. 1 (Algorithm 1 & Eq. 14):** KKT global optimality & strict uniqueness, unconstrained $`u(0)`$, exact terminal boundary $`b = M \implies u^\star = \bar{u}`$, end-to-end executable `algo1BreakpointSweep` soundness & tie-storm deduplication | `6` (`0` / `6`) |
| **P4** | [`Proofs/SaturationRedistribution.lean`](lean/CbfFilterCert/Proofs/SaturationRedistribution.lean) | **Prop. 2 (Algorithm 2 & Eq. 17):** arbitrary-n exact redistribution identity, strict multiplier increase $`\lambda_{\mathrm{old}} < \lambda_{\mathrm{new}}`$, zero actuator release, executable `algo2SaturationRedistribution` soundness & $`\le n`$ pass cap | `8` (`0` / `8`) |
| **P5** | [`Proofs/VerifiedIntervalGate.lean`](lean/CbfFilterCert/Proofs/VerifiedIntervalGate.lean) + [`Spec/VerifiedIntervalGate.lean`](lean/CbfFilterCert/Spec/VerifiedIntervalGate.lean) | **Prop. 3 & Eq. 21:** outward interval `ivDot` enclosure, 3-way gate soundness & mutual exclusivity, **W2** `float64` sign-flip mirage caught, **W3** $`b = M`$ honest `UNRESOLVED_NUMERICAL`, **Channel-1** Connectome Evergreen CBF safety & 1D QP equivalence | `18` (`3` / `15`) |
| **Root** | [`CbfFilterCert.lean`](lean/CbfFilterCert.lean) | `WireJson` LF-hygiene certificate & unified 5-pillar capstone `cbffiltercert_frontier_complete_pack` | `2` (`1` / `1`) |

## Quick Local Verification (`0 B` GPU)

```powershell
# Run from the repository root (`cbffiltercert-frontier/`)
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:HIPPO_TELEMETRY = '0'; $env:CONNECTOME_DISABLE_LEDGER = '1'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'; $env:PYTHONDONTWRITEBYTECODE = '1'
Push-Location lean; lake build; Pop-Location
python -B python/verify_parity.py --strict
python -B scripts/trust_audit.py --self-test --pretty
python -B scripts/verify_all.py --strict --skip-lean-build
uv run --no-project --with pytest pytest tests/ -v -p no:cacheprovider
ruff check --no-cache python/ scripts/ tests/
ty check
```

## Attribution, Licensing & Non-Affiliation

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))
- **AI Verification Assistance:** Developed with AI assistance from **Gemini 4 Neon (XHigh)**; all Lean `4.37.0` proofs, negative controls, Python golden-vector parity checks, and `5/5` independent kernel replays were machine-verified.
- **Licenses:** Code: [`MIT`](LICENSE) · Data & receipts: [`CC0-1.0`](LICENSE-DATA-CC0) · Documentation: [`CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0).
- **Affiliation Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by the authors of `arXiv:2611.21075v1`, DLR, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
