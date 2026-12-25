#!/usr/bin/env python3
"""Strictly read-only Channel-1 Connectome Evergreen CBF safety-filter audit (`?mode=ro`, `0` writes).

Reads Connectome Evergreen lifecycle telemetry (`evergreen_lifecycle_ledger.json`) and
snapshots `%LOCALAPPDATA%\\connectome\\ledger.sqlite` into a disposable `TemporaryDirectory()`
opened strictly via SQLite URI `?mode=ro` (`0` mutations to live Connectome state, `0 B` GPU),
runs exact Algorithm 1 / Algorithm 2 and Proposition 3 outward-interval acceptance over the
Evergreen surface-budget barrier:
    h_now = S* - S_eff,   h_next >= (1 - alpha) * h_now
and 4-knob weighted headroom allocation, emitting a path-redacted JSON receipt.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import sqlite3
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT / "python") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "python"))

from cbf_filter import (  # noqa: E402
    CbfInstance,
    VerifyVerdict,
    aligned_bound,
    connectome_evergreen_1d_filter,
    solve_breakpoint_sweep,
    solve_saturation_redistribution,
    verified_interval_gate,
    verify_float64_candidate,
)

DEFAULT_SURFACE_CAP = Fraction(200, 3)  # S* = 66.67 (200/3)
DEFAULT_ALPHA_DECAY = Fraction(1, 5)  # alpha = 0.20 discrete CBF decay rate


def _read_sqlite_ro_snapshot(db_path: Path) -> dict[str, Any]:
    """Read SQLite row counts strictly read-only via a disposable TemporaryDirectory snapshot."""
    if not db_path.is_file():
        return {"available": False, "uri_mode": "ro", "runs_count": 0, "events_count": 0}
    with tempfile.TemporaryDirectory() as td:
        tmp_db = Path(td) / db_path.name
        shutil.copy2(db_path, tmp_db)
        for suffix in ("-wal", "-shm"):
            sidecar = db_path.parent / (db_path.name + suffix)
            if sidecar.is_file():
                shutil.copy2(sidecar, Path(td) / sidecar.name)
        uri = f"file:{tmp_db.as_posix()}?mode=ro"
        con = sqlite3.connect(uri, uri=True)
        try:
            con.execute("PRAGMA query_only = ON")
            tables = {
                r[0]
                for r in con.execute(
                    "SELECT name FROM sqlite_master WHERE type='table'"
                ).fetchall()
            }
            runs_cnt = (
                int(con.execute("SELECT COUNT(*) FROM runs").fetchone()[0])
                if "runs" in tables
                else 0
            )
            events_cnt = (
                int(con.execute("SELECT COUNT(*) FROM events").fetchone()[0])
                if "events" in tables
                else 0
            )
        finally:
            con.close()
    return {
        "available": True,
        "uri_mode": "ro",
        "runs_count": runs_cnt,
        "events_count": events_cnt,
    }


def run_channel1_audit(
    evergreen_ledger_path: Path | None = None,
    connectome_dir: Path | None = None,
) -> dict[str, Any]:
    """Execute read-only Channel-1 Connectome Evergreen CBF audit and return redacted receipt."""
    if evergreen_ledger_path is None:
        evergreen_ledger_path = (
            REPO_ROOT.parent / "Research" / "decision_workbench" / "evergreen_lifecycle_ledger.json"
        )
    if connectome_dir is None:
        local_app = os.environ.get("LOCALAPPDATA", "")
        connectome_dir = Path(local_app) / "connectome" if local_app else Path()

    # 1. Read Evergreen ledger strictly read-only (zero mutations)
    if evergreen_ledger_path.is_file():
        raw_bytes = evergreen_ledger_path.read_bytes()
        ledger_sha = hashlib.sha256(raw_bytes).hexdigest()
        ledger_data = json.loads(raw_bytes.decode("utf-8"))
        summary = ledger_data.get("summary", {})
        s_eff = int(summary.get("active_surface_count", 35))
        by_state = summary.get("by_state", {})
        total_specs = int(summary.get("total_root_md", 243))
        alerts_count = len(summary.get("alerts", []))
        dag_acyclic = bool(summary.get("dag_acyclic", True))
        source_mode = "live_read_only"
    else:
        ledger_sha = "offline_synthetic_fallback"
        s_eff = 35
        by_state = {
            "ACTIVE_IN_FLIGHT": 24,
            "EVERGREEN_CANON": 3,
            "FROZEN_BLUEPRINT": 70,
            "HISTORICAL_IMPLEMENTED": 106,
            "LOCKED_QUEUED": 8,
            "SUPERSEDED_RETIRED": 32,
        }
        total_specs = 243
        alerts_count = 0
        dag_acyclic = True
        source_mode = "offline_fallback"

    # 2. Read-only SQLite snapshot (?mode=ro, 0 writes)
    sqlite_summary = (
        _read_sqlite_ro_snapshot(connectome_dir / "ledger.sqlite")
        if str(connectome_dir)
        else {"available": False, "uri_mode": "ro", "runs_count": 0, "events_count": 0}
    )

    # 3. Evergreen surface-budget barrier: h_now = S* - S_eff = 200/3 - s_eff
    h_now = DEFAULT_SURFACE_CAP - Fraction(s_eff)
    alpha = DEFAULT_ALPHA_DECAY
    target_h_next = (Fraction(1) - alpha) * h_now

    # Scenario A (1D scalar barrier under a +10 spec intake burst: h_next_nom = h_now - 10)
    h_next_nom_burst = h_now - Fraction(10)
    b_1d, u_1d_closed, sol_1d = connectome_evergreen_1d_filter(
        h_now=h_now,
        alpha=alpha,
        h_next_nom=h_next_nom_burst,
        u_min=Fraction(-5),
        u_max=Fraction(15),
    )

    # Scenario B (4-knob weighted Connectome headroom allocation):
    # Knobs u = [retire_superseded, consolidate_in_flight, demote_stale_current, defer_locked_queue]
    a_mk = (Fraction(1), Fraction(1), Fraction(1, 2), Fraction(1))
    w_mk = (Fraction(1), Fraction(2), Fraction(1, 2), Fraction(3))
    u_min_mk = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
    u_max_mk = (Fraction(4), Fraction(3), Fraction(4), Fraction(3))
    u_nom_mk = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
    b_mk = target_h_next - (h_now - Fraction(12))
    inst_mk = CbfInstance(
        a=a_mk,
        b=b_mk,
        u_min=u_min_mk,
        u_max=u_max_mk,
        u_nom=u_nom_mk,
        w=w_mk,
    )
    sol_mk_a1 = solve_breakpoint_sweep(inst_mk)
    sol_mk_a2 = solve_saturation_redistribution(inst_mk)
    u_bar_mk = aligned_bound(inst_mk)

    # Exact rational Prop. 3 gate on u* (R == 0 >= 0 => CERTIFIED_FEASIBLE)
    exact_gate_mk = verified_interval_gate(
        r_lo=sol_mk_a1.residual,
        r_max_hi=sol_mk_a1.max_authority_m - b_mk,
        d_lo_minus=tuple(sol_mk_a1.u[i] - u_min_mk[i] for i in range(4)),
        d_lo_plus=tuple(u_max_mk[i] - sol_mk_a1.u[i] for i in range(4)),
    )
    # Outward float64 Prop. 3 gate on exact active u* (repeating binary 17/7 -> honest UNRESOLVED)
    gate_mk_active = verify_float64_candidate(
        a=tuple(float(x) for x in a_mk),
        b=float(b_mk),
        u_min=tuple(float(x) for x in u_min_mk),
        u_max=tuple(float(x) for x in u_max_mk),
        u_nom=tuple(float(x) for x in u_nom_mk),
        u_hat=tuple(float(x) for x in sol_mk_a1.u),
    )
    # Outward float64 Prop. 3 gate on aligned fallback u_bar (strict interior margin => CERTIFIED_FEASIBLE)
    gate_mk_fallback = verify_float64_candidate(
        a=tuple(float(x) for x in a_mk),
        b=float(b_mk),
        u_min=tuple(float(x) for x in u_min_mk),
        u_max=tuple(float(x) for x in u_max_mk),
        u_nom=tuple(float(x) for x in u_nom_mk),
        u_hat=tuple(float(x) for x in u_bar_mk),
    )

    h_next_1d = h_next_nom_burst + sol_1d.u[0]
    h_next_mk = (h_now - Fraction(12)) + sum(
        (a_mk[i] * sol_mk_a1.u[i] for i in range(4)), Fraction(0)
    )

    ok = (
        h_now >= 0
        and sol_1d.feasible
        and sol_1d.u[0] == u_1d_closed
        and h_next_1d >= target_h_next
        and sol_mk_a1.feasible
        and sol_mk_a2.feasible
        and sol_mk_a1.u == sol_mk_a2.u
        and sol_mk_a2.passes <= 4
        and h_next_mk >= target_h_next
        and exact_gate_mk == VerifyVerdict.CERTIFIED_FEASIBLE
        and gate_mk_fallback.verdict == VerifyVerdict.CERTIFIED_FEASIBLE
    )

    return {
        "schema_version": "cbffiltercert.channel1_cbf_audit.v1",
        "ok": ok,
        "read_only_enforced": True,
        "external_writes": 0,
        "gpu_vram_mib": 0,
        "source_mode": source_mode,
        "evergreen_telemetry": {
            "ledger_sha256": ledger_sha,
            "surface_cap_S_star": [DEFAULT_SURFACE_CAP.numerator, DEFAULT_SURFACE_CAP.denominator],
            "active_surface_S_eff": s_eff,
            "total_specs": total_specs,
            "alerts_count": alerts_count,
            "dag_acyclic": dag_acyclic,
            "by_state": {k: int(v) for k, v in sorted(by_state.items())},
            "h_now": [h_now.numerator, h_now.denominator],
            "alpha_decay": [alpha.numerator, alpha.denominator],
            "target_h_next_min": [target_h_next.numerator, target_h_next.denominator],
        },
        "connectome_sqlite_ro": sqlite_summary,
        "scalar_1d_cbf": {
            "b_cbf": [b_1d.numerator, b_1d.denominator],
            "u_closed_form": [u_1d_closed.numerator, u_1d_closed.denominator],
            "algo1_u": [sol_1d.u[0].numerator, sol_1d.u[0].denominator],
            "exact_equivalence": sol_1d.u[0] == u_1d_closed,
            "h_next_after_filter": [h_next_1d.numerator, h_next_1d.denominator],
            "barrier_preserved": h_next_1d >= target_h_next,
        },
        "multiknob_4d_cbf": {
            "knobs": [
                "retire_superseded",
                "consolidate_in_flight",
                "demote_stale_current",
                "defer_locked_queue",
            ],
            "b_cbf": [b_mk.numerator, b_mk.denominator],
            "max_authority_M": [
                sol_mk_a1.max_authority_m.numerator,
                sol_mk_a1.max_authority_m.denominator,
            ],
            "algo1_feasible": sol_mk_a1.feasible,
            "algo1_u": [[x.numerator, x.denominator] for x in sol_mk_a1.u],
            "algo1_lam": [sol_mk_a1.lam.numerator, sol_mk_a1.lam.denominator],
            "algo1_events": sol_mk_a1.events_processed,
            "algo2_feasible": sol_mk_a2.feasible,
            "algo2_u": [[x.numerator, x.denominator] for x in sol_mk_a2.u],
            "algo2_passes": sol_mk_a2.passes,
            "algo1_algo2_exact_match": sol_mk_a1.u == sol_mk_a2.u,
            "h_next_after_filter": [h_next_mk.numerator, h_next_mk.denominator],
            "barrier_preserved": h_next_mk >= target_h_next,
            "prop3_exact_rational_verdict": exact_gate_mk.value,
            "prop3_float64_active_verdict": gate_mk_active.verdict.value,
            "prop3_float64_active_r_lo": gate_mk_active.outward_r_lo,
            "prop3_float64_fallback_verdict": gate_mk_fallback.verdict.value,
            "prop3_float64_fallback_r_lo": gate_mk_fallback.outward_r_lo,
        },
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Read-Only Channel-1 Connectome Evergreen CBF Audit")
    ap.add_argument("--write", default="", help="Optional path to write redacted receipt JSON")
    ap.add_argument("--pretty", action="store_true")
    args = ap.parse_args(argv)

    receipt = run_channel1_audit()
    payload = json.dumps(receipt, indent=2 if args.pretty else None) + "\n"
    if args.write:
        out = Path(args.write)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(payload, encoding="utf-8", newline="\n")
    print(payload, end="")
    return 0 if receipt["ok"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
