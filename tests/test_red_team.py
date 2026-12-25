#!/usr/bin/env python3
"""4-Class Red-Team Mirage Suite (`RT1-RT4`) for CbfFilterCert (`arXiv:2611.21075`).

Exercises:
- RT1 (Remark 1 Pre-Clipping Trap): Proves exact `J* < J_preclip` when `u_nom not in U`.
- RT2 (Coincident Breakpoint Tie-Storm): Multiple coordinates sharing identical `lam_sat`/`lam_rel`
  processed atomically in one sweep event; verifies exact KKT optimality and Algo 1 == Algo 2.
- RT3 (Near-Terminal `float64` Sign-Flip Mirage): Constructs an IEEE-754 `float64` instance with
  naive `fl(a^T u - b) >= 0` masking true exact residual `R < 0` (`~ -5e-12`) and verifies the
  Prop. 3 outward-interval gate rejects it fail-closed (`UNRESOLVED_NUMERICAL`) with aligned fallback `u_bar`.
- RT4 (Degenerate `a = 0` & Mid-Path Zero-Slope Plateau): Verifies `clip(u_nom)` when `a = 0, b <= 0`,
  `CERTIFIED_INFEASIBLE` when `a = 0, b > 0`, and exact sweep recovery across zero-slope plateaus.
"""

from __future__ import annotations

from fractions import Fraction

from cbf_filter import (
    CbfInstance,
    VerifyVerdict,
    aligned_bound,
    clip_q,
    dot_q,
    is_in_box,
    quad_obj,
    solve_breakpoint_sweep,
    solve_saturation_redistribution,
    verified_interval_gate,
    verify_float64_candidate,
)


def test_rt1_remark1_preclipping_trap_exact_and_family() -> None:
    """RT1: Pre-clipping an inadmissible `u_nom` strictly degrades true `J(u)` (Remark 1 & Witness W1)."""
    # Exact Witness W1 from lean/CbfFilterCert/Spec/PointwiseFeasibility.lean (arXiv:2611.21075v1 Remark 1)
    inst = CbfInstance(
        a=(Fraction(1), Fraction(1)),
        b=Fraction(1),
        u_min=(Fraction(0), Fraction(0)),
        u_max=(Fraction(1), Fraction(1)),
        u_nom=(Fraction(-10), Fraction(0)),
        w=(Fraction(1), Fraction(1)),
    )
    sol_true = solve_breakpoint_sweep(inst)
    assert sol_true.feasible is True
    assert sol_true.u == (Fraction(0), Fraction(1))
    assert sol_true.obj == Fraction(101, 2)

    # Solve with pre-clipped nominal command clip(u_nom) = (0, 0)
    u_nom_clipped = tuple(clip_q(inst.u_nom[i], inst.u_min[i], inst.u_max[i]) for i in range(inst.n))
    inst_preclip = CbfInstance(
        a=inst.a,
        b=inst.b,
        u_min=inst.u_min,
        u_max=inst.u_max,
        u_nom=u_nom_clipped,
        w=inst.w,
    )
    sol_preclip = solve_breakpoint_sweep(inst_preclip)
    assert sol_preclip.feasible is True
    assert sol_preclip.u == (Fraction(1, 2), Fraction(1, 2))
    true_j_of_preclip = quad_obj(inst, sol_preclip.u)
    assert true_j_of_preclip == Fraction(221, 4)
    assert sol_true.obj < true_j_of_preclip  # 50.5 < 55.25

    # Scaled higher-dimensional RT1 family (`n in {4, 8, 16}`): true optimum strictly beats pre-clipping
    for n in (4, 8, 16):
        u_nom_hi = tuple(Fraction(-8) if i % 2 == 0 else Fraction(0) for i in range(n))
        inst_n = CbfInstance(
            a=(Fraction(1),) * n,
            b=Fraction(n // 2),
            u_min=(Fraction(0),) * n,
            u_max=(Fraction(1),) * n,
            u_nom=u_nom_hi,
            w=(Fraction(1),) * n,
        )
        s_true = solve_breakpoint_sweep(inst_n)
        inst_n_pc = CbfInstance(
            a=inst_n.a,
            b=inst_n.b,
            u_min=inst_n.u_min,
            u_max=inst_n.u_max,
            u_nom=(Fraction(0),) * n,
            w=inst_n.w,
        )
        s_pc = solve_breakpoint_sweep(inst_n_pc)
        assert s_true.feasible and s_pc.feasible
        assert s_true.obj < quad_obj(inst_n, s_pc.u)


def test_rt2_coincident_breakpoint_tie_storm() -> None:
    """RT2: Multiple coordinates sharing identical `lam_sat`/`lam_rel` processed atomically."""
    # Case A: Admissible 16-coord tie-storm where 8 coords share lam_sat = 1 and 8 share lam_sat = 2
    n = 16
    a = tuple(Fraction(1) if i % 2 == 0 else Fraction(-1) for i in range(n))
    w = tuple(Fraction(1) if i < 8 else Fraction(2) for i in range(n))
    inst_adm = CbfInstance(
        a=a,
        b=Fraction(12),  # Saturates first 8 coords simultaneously at lam=1, then puts 1/2 on next 8
        u_min=(Fraction(-1),) * n,
        u_max=(Fraction(1),) * n,
        u_nom=(Fraction(0),) * n,
        w=w,
    )
    sol1 = solve_breakpoint_sweep(inst_adm)
    sol2 = solve_saturation_redistribution(inst_adm)
    assert sol1.feasible and sol2.feasible
    assert sol1.u == sol2.u
    assert sol1.lam == sol2.lam == Fraction(1)
    assert sol1.events_processed == 16
    assert sol1.distinct_events == 2  # All 16 ties merged into 2 atomic events!
    assert sol2.passes <= n
    assert sol1.residual == Fraction(0)

    # Case B: Inadmissible 8-coord tie-storm where release AND saturation collide at exact lam = 2
    # Coords 0..3: a=1, w=1, [0,1], u_nom=-2 => lam_rel = 2, lam_sat = 3
    # Coords 4..7: a=1, w=1, [0,2], u_nom=0  => lam_rel = 0, lam_sat = 2  (collides with rel at lam=2!)
    inst_collide = CbfInstance(
        a=(Fraction(1),) * 8,
        b=Fraction(10),  # 4*2 + 4*0.5 = 10 at lam = 2.5
        u_min=(Fraction(0),) * 8,
        u_max=(Fraction(1),) * 4 + (Fraction(2),) * 4,
        u_nom=(Fraction(-2),) * 4 + (Fraction(0),) * 4,
        w=(Fraction(1),) * 8,
    )
    sol_c = solve_breakpoint_sweep(inst_collide)
    assert sol_c.feasible is True
    assert sol_c.lam == Fraction(5, 2)
    assert sol_c.u == (Fraction(1, 2),) * 4 + (Fraction(2),) * 4
    assert sol_c.residual == Fraction(0)
    assert sol_c.events_processed == 12  # 4 rel + 4 sat + 4 sat <= 2*8
    assert sol_c.distinct_events == 2  # Atomic merge at t=2 (4 rel + 4 sat) and t=3 (4 sat)


def test_rt3_near_terminal_float64_sign_flip_mirage() -> None:
    """RT3: Naive `fl(a^T u - b) >= 0` hides true `R < 0`; Prop. 3 outward gate rejects fail-closed."""
    # Construct a genuine IEEE-754 float64 catastrophic-cancellation sign-flip mirage:
    # Exact inner product uses large canceling terms of magnitude ~1e5 so float64 rounding produces
    # naive fl(a^T u - b) >= 0 while the exact Fraction residual a^T u - b is strictly negative.
    eps_big = 2.0 ** -52  # 2.220446049250313e-16
    a_mir = (1.0e5, -1.0e5, 1.0)
    u_mir = (1.0, 1.0, 0.0)
    exact_val = Fraction(0)
    naive_sum = 0.0
    b_mir = 0.0
    found = False
    for k in range(1, 200):
        u0 = 1.0 + k * eps_big
        u_try = (u0, 1.0, 0.0)
        ex = sum(Fraction(ai) * Fraction(ui) for ai, ui in zip(a_mir, u_try, strict=True))
        fl = (a_mir[0] * u_try[0] + a_mir[1] * u_try[1]) + a_mir[2] * u_try[2]
        if Fraction(fl) > ex:
            u_mir = u_try
            exact_val = ex
            naive_sum = fl
            b_mir = fl
            found = True
            break
    assert found, "Expected float64 upward-rounding sign-flip mirage"
    exact_res = exact_val - Fraction(b_mir)
    assert naive_sum - b_mir >= 0.0  # Naive float64 FALSELY claims feasible!
    assert exact_res < 0  # True exact residual is strictly negative!
    assert -1e-10 < float(exact_res) < 0.0

    gate_res = verify_float64_candidate(
        a=a_mir,
        b=b_mir,
        u_min=(-2.0, -2.0, -2.0),
        u_max=(2.0, 2.0, 2.0),
        u_nom=(0.0, 0.0, 0.0),
        u_hat=u_mir,
    )
    assert gate_res.naive_float_residual >= 0.0
    assert gate_res.outward_r_lo < 0.0  # Outward lower bound catches the negative exact residual!
    assert gate_res.verdict == VerifyVerdict.UNRESOLVED_NUMERICAL
    assert gate_res.accepted_u == gate_res.fallback_u_bar
    assert gate_res.fallback_u_bar == (2.0, -2.0, 2.0)

    # Also verify exact Witness W2 & Witness W3 through the exact rational gate
    w2_verdict = verified_interval_gate(
        r_lo=Fraction(-8, 10**12),
        r_max_hi=Fraction(2, 10**12),
        d_lo_minus=(Fraction(1),),
        d_lo_plus=(Fraction(1),),
    )
    assert w2_verdict == VerifyVerdict.UNRESOLVED_NUMERICAL

    w3_verdict = verified_interval_gate(
        r_lo=Fraction(-1, 10**12),
        r_max_hi=Fraction(1, 10**12),
        d_lo_minus=(Fraction(0),),
        d_lo_plus=(Fraction(0),),
    )
    assert w3_verdict == VerifyVerdict.UNRESOLVED_NUMERICAL

    # Fail-closed guard on NaN non-aligned bounds / NaN u_nom / inverted boxes
    nan_min = verify_float64_candidate((1.0,), 2.0, (float("nan"),), (1.0,), (0.0,), (0.0,))
    assert nan_min.verdict == VerifyVerdict.UNRESOLVED_NUMERICAL
    nan_nom = verify_float64_candidate((0.0,), 1.0, (-1.0,), (1.0,), (float("nan"),), (0.0,))
    assert nan_nom.verdict == VerifyVerdict.UNRESOLVED_NUMERICAL
    inv_box = verify_float64_candidate((1.0,), 2.0, (1.0,), (-1.0,), (0.0,), (0.0,))
    assert inv_box.verdict == VerifyVerdict.UNRESOLVED_NUMERICAL


def test_rt4_degenerate_a_zero_and_zero_slope_plateau() -> None:
    """RT4: `a = 0` returns `clip(u_nom)` when `b <= 0`, infeasible when `b > 0`; mid-path plateau."""
    # Case A: a = 0, b <= 0 with inadmissible u_nom => returns exact box-clipped nominal
    inst_zero_feas = CbfInstance(
        a=(Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        b=Fraction(-1, 2),
        u_min=(Fraction(-1), Fraction(0), Fraction(-2), Fraction(1)),
        u_max=(Fraction(1), Fraction(2), Fraction(2), Fraction(3)),
        u_nom=(Fraction(-5), Fraction(1), Fraction(7), Fraction(0)),
        w=(Fraction(1), Fraction(2), Fraction(3), Fraction(4)),
    )
    sol_zf = solve_breakpoint_sweep(inst_zero_feas)
    expected_clip = (Fraction(-1), Fraction(1), Fraction(2), Fraction(1))
    assert sol_zf.feasible is True
    assert sol_zf.u == expected_clip
    assert sol_zf.events_processed == 0
    assert is_in_box(inst_zero_feas, sol_zf.u)

    # Case B: a = 0, b > 0 => infeasible AND Prop. 3 / Eq. 21 certifies CERTIFIED_INFEASIBLE
    inst_zero_infeas = CbfInstance(
        a=(Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        b=Fraction(1, 100),
        u_min=(Fraction(-1),) * 4,
        u_max=(Fraction(1),) * 4,
        u_nom=(Fraction(0),) * 4,
        w=(Fraction(1),) * 4,
    )
    sol_zi = solve_breakpoint_sweep(inst_zero_infeas)
    sol_zi2 = solve_saturation_redistribution(inst_zero_infeas)
    assert sol_zi.feasible is False
    assert sol_zi2.feasible is False
    gate_zi = verify_float64_candidate(
        a=(0.0, 0.0, 0.0, 0.0),
        b=0.01,
        u_min=(-1.0,) * 4,
        u_max=(1.0,) * 4,
        u_nom=(0.0,) * 4,
        u_hat=(0.0,) * 4,
    )
    assert gate_zi.verdict == VerifyVerdict.CERTIFIED_INFEASIBLE

    # Case C: Mid-path zero-slope plateau (coord 0 saturates at lam=1 before coord 1 releases at lam=5)
    inst_plateau = CbfInstance(
        a=(Fraction(1), Fraction(1), Fraction(0), Fraction(0)),
        b=Fraction(3, 2),
        u_min=(Fraction(0),) * 4,
        u_max=(Fraction(1),) * 4,
        u_nom=(Fraction(0), Fraction(-5), Fraction(2), Fraction(-3)),
        w=(Fraction(1),) * 4,
    )
    sol_pl = solve_breakpoint_sweep(inst_plateau)
    assert sol_pl.feasible is True
    assert sol_pl.lam == Fraction(11, 2)  # Crosses zero-slope gap [1, 5] cleanly to lam = 5.5!
    assert sol_pl.u == (Fraction(1), Fraction(1, 2), Fraction(1), Fraction(0))
    assert sol_pl.residual == Fraction(0)
    assert dot_q(inst_plateau.a, sol_pl.u) == Fraction(3, 2)
    assert aligned_bound(inst_plateau) == (Fraction(1), Fraction(1), Fraction(1), Fraction(0))
