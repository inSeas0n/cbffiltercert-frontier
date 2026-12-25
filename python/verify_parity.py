#!/usr/bin/env python3
"""Bit-exact Lean-to-Python golden-vector parity verifier for CbfFilterCert (`arXiv:2611.21075`).

Checks all 128 golden vectors emitted by `lean/EmitGoldenVectors.lean` against `python/cbf_filter.py`
in exact `fractions.Fraction` arithmetic (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`).
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT / "python") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "python"))

from cbf_filter import (  # noqa: E402
    CbfInstance,
    VerifyVerdict,
    connectome_evergreen_1d_filter,
    solve_breakpoint_sweep,
    solve_saturation_redistribution,
    verified_interval_gate,
)


def _to_frac(pair: list[int]) -> Fraction:
    return Fraction(int(pair[0]), int(pair[1]))


def _to_frac_vec(items: list[list[int]]) -> tuple[Fraction, ...]:
    return tuple(_to_frac(p) for p in items)


def _pearson(xs: list[float], ys: list[float]) -> float:
    n = len(xs)
    if n < 2:
        return 1.0
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys, strict=True))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx == 0.0 or dy == 0.0:
        return 1.0 if xs == ys else 0.0
    return num / (dx * dy)


def verify_golden_vectors(golden_path: Path) -> dict[str, Any]:
    """Verify every Lean-emitted golden vector 1:1 against independent Python reference engine."""
    data = json.loads(golden_path.read_text(encoding="utf-8"))
    vectors: list[dict[str, Any]] = data["vectors"]
    exact_matches = 0
    mismatches: list[dict[str, Any]] = []
    lean_scalars: list[float] = []
    py_scalars: list[float] = []
    max_abs_drift = 0.0
    family_counts: Counter[str] = Counter()
    algo2_checked_count = 0

    for row in vectors:
        vid = str(row["id"])
        fam = str(row["family"])
        kind = str(row["kind"])
        family_counts[fam] += 1

        if kind == "cbf_qp":
            inst = CbfInstance(
                a=_to_frac_vec(row["a"]),
                b=_to_frac(row["b"]),
                u_min=_to_frac_vec(row["u_min"]),
                u_max=_to_frac_vec(row["u_max"]),
                u_nom=_to_frac_vec(row["u_nom"]),
                w=_to_frac_vec(row["w"]),
            )
            sol1 = solve_breakpoint_sweep(inst)
            lean_m = _to_frac(row["max_authority_M"])
            lean_feas = bool(row["algo1_feasible"])
            lean_u = _to_frac_vec(row["algo1_u"])
            lean_lam = _to_frac(row["algo1_lam"])
            lean_events = int(row["algo1_events"])
            lean_obj = _to_frac(row["algo1_obj"])
            lean_res = _to_frac(row["algo1_residual"])

            ok = (
                sol1.max_authority_m == lean_m
                and sol1.feasible == lean_feas
                and sol1.u == lean_u
                and sol1.lam == lean_lam
                and sol1.events_processed == lean_events
                and sol1.obj == lean_obj
                and sol1.residual == lean_res
            )

            if row.get("algo2_checked"):
                algo2_checked_count += 1
                sol2 = solve_saturation_redistribution(inst)
                lean_a2_feas = bool(row["algo2_feasible"])
                lean_a2_u = _to_frac_vec(row["algo2_u"])
                lean_a2_lam = _to_frac(row["algo2_lam"])
                lean_a2_passes = int(row["algo2_passes"])
                ok = (
                    ok
                    and sol2.feasible == lean_a2_feas
                    and sol2.u == lean_a2_u
                    and sol2.lam == lean_a2_lam
                    and sol2.passes == lean_a2_passes
                    and sol2.passes <= inst.n
                    and (not sol2.feasible or sol2.u == sol1.u)
                )

            # Collect scalar summaries for Pearson r and max_abs_drift
            ls = float(lean_obj) + (1.0 if lean_feas else -1.0)
            ps = float(sol1.obj) + (1.0 if sol1.feasible else -1.0)
            lean_scalars.append(ls)
            py_scalars.append(ps)
            drift = abs(ls - ps)
            for lu_i, pu_i in zip(lean_u, sol1.u, strict=True):
                drift = max(drift, float(abs(lu_i - pu_i)))
            max_abs_drift = max(max_abs_drift, drift)

            if ok:
                exact_matches += 1
            else:
                mismatches.append({"id": vid, "kind": kind, "detail": "cbf_qp exact mismatch"})

        elif kind == "verified_gate":
            r_lo = _to_frac(row["r_lo"])
            r_max_hi = _to_frac(row["r_max_hi"])
            d_lo_minus = _to_frac_vec(row["d_lo_minus"])
            d_lo_plus = _to_frac_vec(row["d_lo_plus"])
            verdict = verified_interval_gate(r_lo, r_max_hi, d_lo_minus, d_lo_plus)
            lean_verdict = VerifyVerdict(str(row["verdict"]))
            code_map = {
                VerifyVerdict.CERTIFIED_FEASIBLE: 1.0,
                VerifyVerdict.UNRESOLVED_NUMERICAL: 0.0,
                VerifyVerdict.CERTIFIED_INFEASIBLE: -1.0,
            }
            ls = code_map[lean_verdict]
            ps = code_map[verdict]
            lean_scalars.append(ls)
            py_scalars.append(ps)
            max_abs_drift = max(max_abs_drift, abs(ls - ps))
            if verdict == lean_verdict:
                exact_matches += 1
            else:
                mismatches.append(
                    {"id": vid, "kind": kind, "lean": lean_verdict.value, "py": verdict.value}
                )

        elif kind == "channel1_cbf":
            h_now = _to_frac(row["h_now"])
            alpha = _to_frac(row["alpha"])
            h_next_nom = _to_frac(row["h_next_nom"])
            u_min = _to_frac(row["u_min"])
            u_max = _to_frac(row["u_max"])
            b_cbf, u_closed, sol1 = connectome_evergreen_1d_filter(
                h_now, alpha, h_next_nom, u_min, u_max
            )
            lean_b = _to_frac(row["b_cbf"])
            lean_uc = _to_frac(row["u_closed_form"])
            lean_feas = bool(row["algo1_feasible"])
            lean_u1 = _to_frac(row["algo1_u"])
            ok = (
                b_cbf == lean_b
                and u_closed == lean_uc
                and sol1.feasible == lean_feas
                and sol1.u[0] == lean_u1
                and (not sol1.feasible or sol1.u[0] == u_closed)
            )
            ls = float(lean_u1)
            ps = float(sol1.u[0])
            lean_scalars.append(ls)
            py_scalars.append(ps)
            max_abs_drift = max(max_abs_drift, float(abs(sol1.u[0] - lean_u1)))
            if ok:
                exact_matches += 1
            else:
                mismatches.append({"id": vid, "kind": kind, "detail": "channel1 exact mismatch"})
        else:
            mismatches.append({"id": vid, "kind": kind, "detail": "unknown vector kind"})

    total = len(vectors)
    agreement_rate = (exact_matches / total) if total > 0 else 0.0
    pearson_r = _pearson(lean_scalars, py_scalars)
    passed = (
        total == int(data["total_vectors"])
        and total >= 128
        and exact_matches == total
        and agreement_rate == 1.0
        and abs(pearson_r - 1.0) <= 1e-12
        and max_abs_drift == 0.0
        and len(mismatches) == 0
    )
    return {
        "schema_version": "cbffiltercert.parity_receipt.v1",
        "ok": passed,
        "pass": passed,
        "total_vectors": total,
        "exact_matches": exact_matches,
        "algo2_checked_vectors": algo2_checked_count,
        "agreement_rate": agreement_rate,
        "pearson_r": round(pearson_r, 12),
        "max_abs_drift": max_abs_drift,
        "families": dict(sorted(family_counts.items())),
        "mismatches": mismatches,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="CbfFilterCert Exact Golden-Vector Parity Verifier")
    ap.add_argument(
        "--golden",
        default=str(REPO_ROOT / "artifacts" / "golden_vectors.json"),
        help="Path to Lean-emitted golden_vectors.json",
    )
    ap.add_argument("--write", default="", help="Optional path to write parity receipt JSON")
    ap.add_argument("--strict", action="store_true")
    args = ap.parse_args(argv)

    res = verify_golden_vectors(Path(args.golden))
    payload = json.dumps(res, indent=2) + "\n"
    if args.write:
        out = Path(args.write)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(payload, encoding="utf-8", newline="\n")
    print(payload, end="")
    if args.strict and not res["pass"]:
        return 2
    return 0 if res["pass"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
