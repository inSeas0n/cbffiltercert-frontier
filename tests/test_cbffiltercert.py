#!/usr/bin/env python3
"""Comprehensive archival, parity, simulation, and governance test suite for CbfFilterCert."""

from __future__ import annotations

import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path

from cbf_filter import (
    CbfInstance,
    VerifyVerdict,
    aoa_hocbf_increment_instance,
    dot_q,
    is_in_box,
    quad_obj,
    reduce_position_rate,
    simulate_aoa_flight_envelope,
    solve_breakpoint_sweep,
    solve_saturation_redistribution,
)
from verify_parity import verify_golden_vectors

from scripts.channel1_connectome_cbf_audit import run_channel1_audit
from scripts.trust_audit import (
    run_hard_negative_self_tests,
    scan_trust_boundary,
    strip_lean_comments_and_strings,
)

REPO_ROOT = Path(__file__).resolve().parent.parent

EXPECTED_CORE_SHA256 = "81612c0a66d0f6a78d5bf24e82d7f6deb6fae7819a8c57b4f40f1d01357256fc"
EXPECTED_CORE_BYTES = 225993
EXPECTED_TOTAL_VECTORS = 128
EXPECTED_CHALLENGE_PINS = 36
EXPECTED_VERIFY_AXIOMS_PINS = 166
EXPECTED_NEG_FILES = 8
EXPECTED_NAMESPACE_AXIOMS = {
    "CbfFilterCert": (1, 1),
    "CbfFilterCert.Core": (4, 93),
    "CbfFilterCert.Proofs": (4, 62),
    "CbfFilterCert.Spec": (1, 0),
}

HOST_LEAK_RE = re.compile(
    r"(?:[A-Za-z]:[/\\](?:Users|Anti" + r"gravity)"
    + r"|/mnt/[a-z]/(?:Users|Anti" + r"gravity)"
    + r"|AppData[/\\]Local[/\\]Temp"
    + r"|\b" + "jd" + "end" + r"\b)",
    re.IGNORECASE,
)

FORBIDDEN_LABELS = (
    "Google " + "Research",
    "Anthro" + "pic",
    "NATURE " + "2-COL",
    "Nature " + "Preprint PDF",
)


def _sha256_lf(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def _parse_axiom_pins(lean_file: Path) -> dict[str, str]:
    txt = lean_file.read_text(encoding="utf-8")
    pins: dict[str, str] = {}
    for m in re.finditer(
        r"/--\s*info:\s*'([^']+)'\s+(does not depend on any axioms|depends on axioms: \[[^\]]+\])\s*-/",
        txt,
    ):
        pins[m.group(1)] = m.group(2)
    return pins


def test_constellation_core_v150_pin_exact() -> None:
    vendor = REPO_ROOT / "lean" / "Vendor" / "ConstellationCoreSingle.lean"
    pin_path = REPO_ROOT / "artifacts" / "constellation_core_pin.json"
    assert vendor.is_file() and pin_path.is_file()
    raw = vendor.read_bytes()
    assert b"\r\n" not in raw
    assert len(raw) == EXPECTED_CORE_BYTES
    assert hashlib.sha256(raw).hexdigest() == EXPECTED_CORE_SHA256
    pin = json.loads(pin_path.read_text(encoding="utf-8"))
    assert pin["version"] == "1.5.0"
    assert pin["sha256"] == EXPECTED_CORE_SHA256
    assert pin["bytes"] == EXPECTED_CORE_BYTES


def test_golden_vectors_128_exact_parity() -> None:
    golden_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    assert golden_path.is_file()
    res = verify_golden_vectors(golden_path)
    assert res["pass"] is True
    assert res["total_vectors"] == EXPECTED_TOTAL_VECTORS
    assert res["exact_matches"] == EXPECTED_TOTAL_VECTORS
    assert res["agreement_rate"] == 1.0
    assert res["pearson_r"] == 1.0
    assert res["max_abs_drift"] == 0.0
    assert res["mismatches"] == []
    assert len(res["families"]) == 8
    assert all(cnt == 16 for cnt in res["families"].values())


def test_eq7_9_position_rate_reduction_exact() -> None:
    a = (Fraction(3, 4), Fraction(-1, 2), Fraction(1), Fraction(-2, 3))
    b = Fraction(1, 50)
    u_min = (Fraction(-1, 2),) * 4
    u_max = (Fraction(1, 2),) * 4
    u_prev = (Fraction(1, 10), Fraction(-1, 5), Fraction(0), Fraction(3, 10))
    u_nom = (Fraction(2, 5), Fraction(1, 5), Fraction(-1, 2), Fraction(-2, 5))
    u_dot_min = (Fraction(-2),) * 4
    u_dot_max = (Fraction(2),) * 4
    w = (Fraction(1), Fraction(1), Fraction(6, 5), Fraction(6, 5))
    ts = Fraction(1, 100)

    inc_inst = reduce_position_rate(a, b, u_min, u_max, u_prev, u_nom, u_dot_min, u_dot_max, w, ts)
    sol_v = solve_breakpoint_sweep(inc_inst)
    assert sol_v.feasible is True
    u_cmd = tuple(u_prev[i] + sol_v.u[i] for i in range(4))
    for i in range(4):
        assert u_min[i] <= u_cmd[i] <= u_max[i]
        assert ts * u_dot_min[i] <= u_cmd[i] - u_prev[i] <= ts * u_dot_max[i]
    assert dot_q(a, u_cmd) >= b
    orig_inst = CbfInstance(a=a, b=b, u_min=u_min, u_max=u_max, u_nom=u_nom, w=w)
    assert quad_obj(orig_inst, u_cmd) == quad_obj(inc_inst, sol_v.u)


def test_algo2_strict_lambda_monotonicity_and_pass_cap() -> None:
    # Cascading 4-coord admissible instance forcing multi-pass redistribution
    inst = CbfInstance(
        a=(Fraction(4), Fraction(3), Fraction(2), Fraction(1)),
        b=Fraction(19, 2),  # M = 10, requires 3 coordinates to saturate in sequence!
        u_min=(Fraction(0),) * 4,
        u_max=(Fraction(1),) * 4,
        u_nom=(Fraction(0),) * 4,
        w=(Fraction(1),) * 4,
    )
    sol1 = solve_breakpoint_sweep(inst)
    sol2 = solve_saturation_redistribution(inst)
    assert sol1.feasible and sol2.feasible
    assert sol1.u == sol2.u
    assert sol1.lam == sol2.lam
    assert 2 <= sol2.passes <= inst.n
    # Eq. (17): lambda trace is strictly increasing across every violating pass
    for prev_l, next_l in zip(sol2.lambda_trace, sol2.lambda_trace[1:], strict=False):
        assert prev_l < next_l


def test_section7b_aoa_flight_envelope_simulation() -> None:
    # Spot check exact rational increment instance
    inc0 = aoa_hocbf_increment_instance(
        alpha=Fraction(23, 100),
        q=Fraction(8, 100),
        alpha_ref=Fraction(39, 100),
        u_prev=(Fraction(-1, 10), Fraction(-1, 10), Fraction(1, 10), Fraction(1, 10)),
    )
    s0 = solve_breakpoint_sweep(inc0)
    assert s0.feasible is True
    assert is_in_box(inc0, s0.u)

    # Full 2,200-step Section VII-B simulation (filtered preserves AoA <= 0.24 rad, unfiltered breaches)
    sim = simulate_aoa_flight_envelope(steps=2200)
    flt = sim["filtered"]
    unf = sim["unfiltered"]
    assert isinstance(flt, dict) and isinstance(unf, dict)
    assert flt["all_feasible"] is True
    assert int(flt["modified_steps"]) > 500
    assert float(flt["max_alpha_rad"]) <= 0.2405
    assert float(unf["max_alpha_rad"]) > 0.39  # Unfiltered severely breaches alpha_max = 0.24 rad


def test_channel1_connectome_cbf_read_only_audit() -> None:
    # Verify offline deterministic execution with zero writes
    receipt = run_channel1_audit(
        evergreen_ledger_path=REPO_ROOT / "nonexistent_offline_check.json",
        connectome_dir=REPO_ROOT / "nonexistent_dir",
    )
    assert receipt["ok"] is True
    assert receipt["read_only_enforced"] is True
    assert receipt["external_writes"] == 0
    assert receipt["gpu_vram_mib"] == 0
    assert receipt["scalar_1d_cbf"]["exact_equivalence"] is True
    assert receipt["multiknob_4d_cbf"]["algo1_algo2_exact_match"] is True
    assert receipt["multiknob_4d_cbf"]["prop3_exact_rational_verdict"] == VerifyVerdict.CERTIFIED_FEASIBLE.value
    assert receipt["multiknob_4d_cbf"]["prop3_float64_fallback_verdict"] == VerifyVerdict.CERTIFIED_FEASIBLE.value

    # Verify tracked artifact receipt if generated
    art_path = REPO_ROOT / "artifacts" / "channel1_cbf_audit.json"
    assert art_path.is_file()
    art = json.loads(art_path.read_text(encoding="utf-8"))
    assert art["ok"] is True
    assert art["read_only_enforced"] is True
    assert art["external_writes"] == 0
    assert art["gpu_vram_mib"] == 0


def test_verify_axioms_and_challenge_pins_strictly_propext() -> None:
    va_pins = _parse_axiom_pins(REPO_ROOT / "lean" / "VerifyAxioms.lean")
    ch_pins = _parse_axiom_pins(REPO_ROOT / "lean" / "Challenge.lean")
    assert len(va_pins) == EXPECTED_VERIFY_AXIOMS_PINS
    assert len(ch_pins) == EXPECTED_CHALLENGE_PINS

    for name, msg in {**va_pins, **ch_pins}.items():
        assert "Classical.choice" not in msg, f"Disallowed Classical.choice in {name}"
        assert "Quot.sound" not in msg, f"Disallowed Quot.sound in {name}"
        assert "sorryAx" not in msg, f"Disallowed sorryAx in {name}"
        assert msg in (
            "does not depend on any axioms",
            "depends on axioms: [propext]",
        ), f"Unexpected axioms for {name}: {msg}"

    # Verify per-namespace splits match exact locked counts
    splits: dict[str, list[int]] = {}
    for name, msg in va_pins.items():
        ns = name.rsplit(".", 1)[0]
        pair = splits.setdefault(ns, [0, 0])
        if msg == "does not depend on any axioms":
            pair[0] += 1
        else:
            pair[1] += 1
    assert {k: tuple(v) for k, v in splits.items()} == EXPECTED_NAMESPACE_AXIOMS

    # Verify every project-owned public theorem in lean/ is audited in VerifyAxioms.lean
    lean_dir = REPO_ROOT / "lean"
    found_pub: set[str] = set()
    for lf in sorted(lean_dir.rglob("*.lean")):
        if "Vendor" in lf.parts or "neg" in lf.parts:
            continue
        if lf.name in ("VerifyAxioms.lean", "Challenge.lean", "EmitGoldenVectors.lean"):
            continue
        stripped = strip_lean_comments_and_strings(lf.read_text(encoding="utf-8"))
        ns = ""
        for line in stripped.splitlines():
            mns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)", line)
            if mns:
                ns = mns.group(1)
            mt = re.match(r"^\s*theorem\s+([A-Za-z0-9_']+)", line)
            if mt:
                found_pub.add(f"{ns}.{mt.group(1)}" if ns else mt.group(1))
    assert found_pub == set(va_pins.keys())


def test_negative_controls_lowercase_ntfs_safe() -> None:
    neg_dir = REPO_ROOT / "lean" / "neg"
    assert neg_dir.is_dir()
    all_names = sorted(p.name for p in neg_dir.glob("*.lean"))
    # Case-sensitive check (Windows NTFS safe)
    assert [name for name in all_names if name.startswith("Neg")] == []
    assert [name for name in all_names if name.startswith("neg_")] == all_names
    assert len(all_names) == EXPECTED_NEG_FILES


def test_anti_goodhart_dual_tcb_and_self_tests() -> None:
    rep = scan_trust_boundary(REPO_ROOT, max_tier1_ratio=0.05)
    assert rep["ok"] is True
    assert rep["passed"] is True
    assert rep["anti_goodhart_vendor_excluded"] is True
    assert rep["lean_holes_count"] == 0
    assert rep["python_violations_count"] == 0
    s4 = rep["strata_4_project_owned"]
    s5 = rep["stratum_5_vendored_canon"]
    assert s4["tier1_ratio"] <= 0.05
    assert (
        s4["tier1_spec_loc"]
        + s4["tier2_model_loc"]
        + s4["disjoint_proof_lean_loc"]
        + s4["safe_host_python_loc"]
        == s4["total_project_owned_loc"]
    )
    assert s4["total_project_owned_loc"] + s5["vendored_canon_loc"] == s5["full_repo_loc"]

    st = run_hard_negative_self_tests()
    assert st["ok"] is True
    assert st["passed_cases"] == 8
    assert st["total_cases"] == 8


def test_comparator_parity_and_hash() -> None:
    comp_path = REPO_ROOT / "comparator.json"
    mirror_path = REPO_ROOT / "comparator" / "cbffiltercert.json"
    assert comp_path.is_file() and mirror_path.is_file()
    assert comp_path.read_bytes() == mirror_path.read_bytes()
    comp = json.loads(comp_path.read_text(encoding="utf-8"))
    assert comp["lake_dir"] == "lean"
    assert comp["challenge_module"] == "Challenge"
    assert comp["solution_module"] == "CbfFilterCert"
    assert comp["permitted_axioms"] == ["propext"]
    assert len(comp["theorem_names"]) == EXPECTED_CHALLENGE_PINS

    # Verify canonical comparator-hash-v1
    h = hashlib.sha256()
    h.update(b"comparator-hash-v1\x00")
    for rel in sorted(["lean/lake-manifest.json", "lean/lakefile.toml", "lean/lean-toolchain"]):
        h.update(rel.encode("utf-8") + b"\x00")
        h.update((REPO_ROOT / rel).read_bytes().replace(b"\r\n", b"\n") + b"\x00")
    assert comp["comparator_hash"] == h.hexdigest()

    for rel, expected_sha in comp["file_sha256"].items():
        p = REPO_ROOT / rel
        assert p.is_file(), f"Missing comparator file: {rel}"
        assert _sha256_lf(p) == expected_sha, f"SHA mismatch for {rel}"


def test_docs_and_metadata_lock_and_zero_leaks() -> None:
    # Check required docs & theorem-name guard in docs/REPORT.md
    report_path = REPO_ROOT / "docs" / "REPORT.md"
    tb_path = REPO_ROOT / "docs" / "TRUSTED_BASE.md"
    readme_path = REPO_ROOT / "README.md"
    form_path = REPO_ROOT / "formalization.yaml"
    llms_path = REPO_ROOT / "llms.txt"
    agents_path = REPO_ROOT / "AGENTS.md"
    for req in (report_path, tb_path, readme_path, form_path, llms_path, agents_path):
        assert req.is_file(), f"Missing required doc: {req.name}"

    assert len(llms_path.read_bytes()) <= 2560
    assert len(agents_path.read_bytes()) <= 2048
    assert not (REPO_ROOT / "lean-toolchain").exists()

    # Every backticked Lean theorem name (CbfFilterCert.* or *_*) referenced as a theorem in REPORT.md
    va_pins = _parse_axiom_pins(REPO_ROOT / "lean" / "VerifyAxioms.lean")
    va_short = {k.rsplit(".", 1)[-1] for k in va_pins}
    report_txt = report_path.read_text(encoding="utf-8")
    for m in re.finditer(r"`(CbfFilterCert(?:\.[A-Za-z0-9_']+)+)`", report_txt):
        full = m.group(1)
        # Check leaf theorem names (skip module/namespace names starting with uppercase)
        leaf = full.rsplit(".", 1)[-1]
        if leaf and leaf[0].islower():
            assert full in va_pins or leaf in va_short, f"Stale theorem name in REPORT.md: {full}"

    # Verify total_vectors count locked across README.md, llms.txt, REPORT.md, formalization.yaml
    for doc_p in (readme_path, llms_path, report_path, form_path):
        assert str(EXPECTED_TOTAL_VECTORS) in doc_p.read_text(encoding="utf-8")

    # Verify LF hygiene and zero host-path or forbidden-label leaks across tracked text files
    skip = {".git", ".lake", ".pytest_cache", ".ruff_cache", ".venv", "__pycache__"}
    text_exts = {
        ".lean", ".py", ".sh", ".json", ".sha256", ".toml", ".yaml", ".yml", ".md", ".txt", ".svg", ".cff"
    }
    for p in sorted(REPO_ROOT.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(REPO_ROOT)
        if any(part in skip for part in rel.parts):
            continue
        if p.suffix in text_exts:
            raw = p.read_bytes()
            assert b"\r\n" not in raw, f"CRLF detected in {rel.as_posix()}"
            txt = raw.decode("utf-8")
            assert not HOST_LEAK_RE.search(txt), f"Host-path leak in {rel.as_posix()}"
            for lbl in FORBIDDEN_LABELS:
                assert lbl not in txt, f"Forbidden label {lbl!r} in {rel.as_posix()}"

    # Verify verify_all_report.json has zero volatile elapsed_sec
    va_rep = REPO_ROOT / "artifacts" / "verify_all_report.json"
    if va_rep.is_file():
        rep_txt = va_rep.read_text(encoding="utf-8")
        assert "elapsed_sec" not in rep_txt
