# Security Policy

## Scope & Defensive-Only Verification Posture

`CbfFilterCert` is a defensive-only formal verification and cross-language parity repository certifying finite-step input-constrained Control Barrier Function (CBF) safety-filter algorithms (`arXiv:2611.21075`) in Pure-`Init` Lean `4.37.0` paired with a zero-dependency exact-rational and outward-interval Python reference engine.

- **Fail-closed safety gate:** The Proposition 3 & Eq. (21) verified outward-interval acceptance gate rejects floating-point sign-flip mirages (`fl(a^T u - b) >= 0` when exact `a^T u - b < 0`) by returning `UNRESOLVED_NUMERICAL` and exposing the aligned maximizer fallback `u_bar`.
- **Read-only local telemetry audit:** `scripts/channel1_connectome_cbf_audit.py` operates strictly read-only (`?mode=ro`, `0` mutations to external state or SQLite stores, `0 B` GPU) and emits path-redacted receipts.
- **Zero external network calls:** All proofs, parity checks, red-team tests, and verification scripts run deterministically offline (`0` network mutations, `0` exploit or DoS payloads).

## Reporting a Security or Soundness Issue

For soundness bugs, TCB scanner gaps, or reproducibility defects in `CbfFilterCert` verification artifacts, please contact **Jordan D. Endres** (`jdendres93@gmail.com`).
