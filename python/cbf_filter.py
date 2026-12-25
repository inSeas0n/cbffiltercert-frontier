#!/usr/bin/env python3
"""Exact rational and outward-interval CBF safety filter reference engine (`arXiv:2611.21075`).

Zero external dependencies (Python stdlib only: `fractions.Fraction`, `math`, `dataclasses`, `enum`).
Implements:
- Proposition 1 exact pointwise feasibility test & maximal authority `M = a^T u_bar` (Eq. 6).
- Section II-B actuator position + rate increment-box reduction (Eqs. 7-9).
- Algorithm 1 exact breakpoint sweep (`O(n log n)`, `<= 2n` positive events, atomic tie-storm handling).
- Algorithm 2 exact saturation-redistribution for admissible `u_nom in U` (`<= n` passes, Eq. 17 trace).
- Proposition 3 & Eq. (21) 3-way verified outward-interval acceptance gate (exact `Fraction` and
  outward-widened IEEE-754 `float64` via `math.nextafter`).
- Section VII-B longitudinal Angle-of-Attack (AoA) HOCBF flight-envelope protection model.
- Channel-1 Connectome Evergreen surface-budget CBF filter.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass
from enum import StrEnum
from fractions import Fraction


class VerifyVerdict(StrEnum):
    """Three-way numerical verification outcome (`arXiv:2611.21075` Section V-B)."""

    CERTIFIED_FEASIBLE = "CERTIFIED_FEASIBLE"
    CERTIFIED_INFEASIBLE = "CERTIFIED_INFEASIBLE"
    UNRESOLVED_NUMERICAL = "UNRESOLVED_NUMERICAL"


@dataclass(frozen=True)
class CbfInstance:
    """Pointwise input-constrained CBF-QP instance (`arXiv:2611.21075` Eq. 4)."""

    a: tuple[Fraction, ...]
    b: Fraction
    u_min: tuple[Fraction, ...]
    u_max: tuple[Fraction, ...]
    u_nom: tuple[Fraction, ...]
    w: tuple[Fraction, ...]

    def __post_init__(self) -> None:
        n = len(self.a)
        if not (
            len(self.u_min) == n
            and len(self.u_max) == n
            and len(self.u_nom) == n
            and len(self.w) == n
        ):
            raise ValueError("All vectors must share dimension n")
        for i in range(n):
            if not (self.u_min[i] < self.u_max[i]):
                raise ValueError(f"Empty or degenerate actuator box at coord {i}")
            if not (self.w[i] > 0):
                raise ValueError(f"Non-positive diagonal weight at coord {i}")

    @property
    def n(self) -> int:
        return len(self.a)


@dataclass(frozen=True)
class SweepResult:
    """Exact output of Algorithm 1 (breakpoint sweep)."""

    feasible: bool
    u: tuple[Fraction, ...]
    lam: Fraction
    events_processed: int
    distinct_events: int
    max_authority_m: Fraction
    obj: Fraction
    residual: Fraction


@dataclass(frozen=True)
class RedistResult:
    """Exact output of Algorithm 2 (saturation-redistribution for `u_nom in U`)."""

    feasible: bool
    u: tuple[Fraction, ...]
    lam: Fraction
    passes: int
    lambda_trace: tuple[Fraction, ...]
    max_authority_m: Fraction
    obj: Fraction
    residual: Fraction


@dataclass(frozen=True)
class RatInterval:
    """Closed exact rational interval `[lo, hi]`."""

    lo: Fraction
    hi: Fraction

    def __post_init__(self) -> None:
        if self.lo > self.hi:
            raise ValueError(f"Invalid interval [{self.lo}, {self.hi}]")


@dataclass(frozen=True)
class Float64Interval:
    """Outward-rounded IEEE-754 `float64` interval enclosure `[lo, hi]`."""

    lo: float
    hi: float


@dataclass(frozen=True)
class Float64GateResult:
    """Section V verified floating-point acceptance result with aligned fallback."""

    verdict: VerifyVerdict
    naive_float_residual: float
    outward_r_lo: float
    outward_r_max_hi: float
    outward_d_lo_minus: tuple[float, ...]
    outward_d_lo_plus: tuple[float, ...]
    accepted_u: tuple[float, ...]
    fallback_u_bar: tuple[float, ...]


def clip_q(z: Fraction, lo: Fraction, hi: Fraction) -> Fraction:
    """Exact box projection `clip(z, lo, hi) = min(hi, max(lo, z))`."""
    if z < lo:
        return lo
    if z > hi:
        return hi
    return z


def dot_q(x: Sequence[Fraction], y: Sequence[Fraction]) -> Fraction:
    """Exact rational inner product."""
    return sum((xi * yi for xi, yi in zip(x, y, strict=True)), Fraction(0))


def quad_obj(inst: CbfInstance, u: Sequence[Fraction]) -> Fraction:
    """Exact quadratic objective `J(u) = (1/2) * sum_i w_i (u_i - u_nom_i)^2` (Eq. 4)."""
    total = sum(
        (inst.w[i] * (u[i] - inst.u_nom[i]) * (u[i] - inst.u_nom[i]) for i in range(inst.n)),
        Fraction(0),
    )
    return total / 2


def is_in_box(inst: CbfInstance, u: Sequence[Fraction]) -> bool:
    """Exact box membership test `u in U`."""
    return all(inst.u_min[i] <= u[i] <= inst.u_max[i] for i in range(inst.n))


def is_admissible_nominal(inst: CbfInstance) -> bool:
    """Return True iff `u_nom in U`."""
    return is_in_box(inst, inst.u_nom)


def aligned_bound(inst: CbfInstance) -> tuple[Fraction, ...]:
    """Aligned maximizer `u_bar` (Eq. 5)."""
    out: list[Fraction] = []
    for i in range(inst.n):
        ai = inst.a[i]
        if ai > 0:
            out.append(inst.u_max[i])
        elif ai < 0:
            out.append(inst.u_min[i])
        else:
            out.append(clip_q(inst.u_nom[i], inst.u_min[i], inst.u_max[i]))
    return tuple(out)


def opposed_bound(inst: CbfInstance) -> tuple[Fraction, ...]:
    """Opposed bound `u_check` (Section III)."""
    out: list[Fraction] = []
    for i in range(inst.n):
        ai = inst.a[i]
        if ai > 0:
            out.append(inst.u_min[i])
        elif ai < 0:
            out.append(inst.u_max[i])
        else:
            out.append(clip_q(inst.u_nom[i], inst.u_min[i], inst.u_max[i]))
    return tuple(out)


def max_authority(inst: CbfInstance) -> Fraction:
    """Maximal attainable CBF value `M = a^T u_bar = sum_i max(a_i u_min_i, a_i u_max_i)` (Eq. 6)."""
    return sum(
        (max(inst.a[i] * inst.u_min[i], inst.a[i] * inst.u_max[i]) for i in range(inst.n)),
        Fraction(0),
    )


def dual_vec(inst: CbfInstance, lam: Fraction) -> tuple[Fraction, ...]:
    """Scalar dual path `u_i(lam) = clip(u_nom_i + lam * a_i / w_i, u_min_i, u_max_i)` (Eq. 11)."""
    return tuple(
        clip_q(inst.u_nom[i] + lam * inst.a[i] / inst.w[i], inst.u_min[i], inst.u_max[i])
        for i in range(inst.n)
    )


def dual_phi(inst: CbfInstance, lam: Fraction) -> Fraction:
    """Scalar dual functional `phi(lam) = a^T u(lam)` (Eq. 10)."""
    return dot_q(inst.a, dual_vec(inst, lam))


def breakpoints(inst: CbfInstance) -> tuple[list[tuple[Fraction, Fraction, int]], Fraction]:
    """Compute strictly positive `(t, slope_delta, coord)` events and right derivative `phi'_+(0)` (Eqs. 12-13)."""
    u_bar = aligned_bound(inst)
    u_opp = opposed_bound(inst)
    events: list[tuple[Fraction, Fraction, int]] = []
    slope0 = Fraction(0)
    for i in range(inst.n):
        ai = inst.a[i]
        if ai == 0:
            continue
        slope_i = (ai * ai) / inst.w[i]
        lam_rel = inst.w[i] * (u_opp[i] - inst.u_nom[i]) / ai
        lam_sat = inst.w[i] * (u_bar[i] - inst.u_nom[i]) / ai
        if lam_rel <= 0 < lam_sat:
            slope0 += slope_i
        if lam_rel > 0:
            events.append((lam_rel, slope_i, i))
        if lam_sat > 0:
            events.append((lam_sat, -slope_i, i))
    return events, slope0


def reduce_position_rate(
    a: Sequence[Fraction],
    b: Fraction,
    u_min: Sequence[Fraction],
    u_max: Sequence[Fraction],
    u_prev: Sequence[Fraction],
    u_nom: Sequence[Fraction],
    u_dot_min: Sequence[Fraction],
    u_dot_max: Sequence[Fraction],
    w: Sequence[Fraction],
    ts: Fraction,
) -> CbfInstance:
    """Section II-B exact actuator position + discrete rate increment-box reduction (Eqs. 7-9)."""
    if ts <= 0:
        raise ValueError("Sampling period ts must be positive")
    n = len(a)
    v_min = tuple(max(u_min[i] - u_prev[i], ts * u_dot_min[i]) for i in range(n))
    v_max = tuple(min(u_max[i] - u_prev[i], ts * u_dot_max[i]) for i in range(n))
    v_nom = tuple(u_nom[i] - u_prev[i] for i in range(n))
    b_inc = b - dot_q(a, u_prev)
    return CbfInstance(
        a=tuple(a),
        b=b_inc,
        u_min=v_min,
        u_max=v_max,
        u_nom=v_nom,
        w=tuple(w),
    )


def solve_breakpoint_sweep(inst: CbfInstance) -> SweepResult:
    """**Algorithm 1 (`arXiv:2611.21075` Section IV):** Exact-arithmetic breakpoint sweep.

    Processes coincident positive breakpoints atomically in a single sweep step (`<= 2n` events,
    reducing to `<= n` when `u_nom in U`). Handles exact terminal boundary `b == M` and `a == 0`.
    """
    u_bar = aligned_bound(inst)
    m_val = max_authority(inst)
    u0 = dual_vec(inst, Fraction(0))
    phi = dot_q(inst.a, u0)
    if phi >= inst.b:
        return SweepResult(
            feasible=True,
            u=u0,
            lam=Fraction(0),
            events_processed=0,
            distinct_events=0,
            max_authority_m=m_val,
            obj=quad_obj(inst, u0),
            residual=phi - inst.b,
        )
    if m_val < inst.b:
        return SweepResult(
            feasible=False,
            u=u_bar,
            lam=Fraction(0),
            events_processed=0,
            distinct_events=0,
            max_authority_m=m_val,
            obj=quad_obj(inst, u_bar),
            residual=m_val - inst.b,
        )

    raw_events, s = breakpoints(inst)
    raw_events.sort(key=lambda item: item[0])

    # Group coincident breakpoint values atomically (RT2 tie-storm safety)
    grouped: list[tuple[Fraction, Fraction]] = []
    for t_val, delta_s, _ in raw_events:
        if grouped and grouped[-1][0] == t_val:
            grouped[-1] = (t_val, grouped[-1][1] + delta_s)
        else:
            grouped.append((t_val, delta_s))

    lam = Fraction(0)
    for t_val, delta_s in grouped:
        phi_next = phi + s * (t_val - lam)
        if s > 0 and inst.b <= phi_next:
            lam_star = lam + (inst.b - phi) / s
            u_star = dual_vec(inst, lam_star)
            res = dot_q(inst.a, u_star) - inst.b
            return SweepResult(
                feasible=True,
                u=u_star,
                lam=lam_star,
                events_processed=len(raw_events),
                distinct_events=len(grouped),
                max_authority_m=m_val,
                obj=quad_obj(inst, u_star),
                residual=res,
            )
        phi = phi_next
        lam = t_val
        s = s + delta_s

    return SweepResult(
        feasible=True,
        u=u_bar,
        lam=lam,
        events_processed=len(raw_events),
        distinct_events=len(grouped),
        max_authority_m=m_val,
        obj=quad_obj(inst, u_bar),
        residual=m_val - inst.b,
    )


def solve_saturation_redistribution(inst: CbfInstance) -> RedistResult:
    """**Algorithm 2 (`arXiv:2611.21075` Section IV-A):** Exact saturation-redistribution (`u_nom in U`).

    Requires admissible nominal command `u_nom in U`; terminates in at most `n` passes with
    strictly increasing multiplier `lambda` (Eq. 17) and zero actuator release.
    """
    if not is_admissible_nominal(inst):
        raise ValueError("Algorithm 2 requires admissible nominal command u_nom in U")

    u_bar = aligned_bound(inst)
    m_val = max_authority(inst)
    phi0 = dot_q(inst.a, inst.u_nom)
    if phi0 >= inst.b:
        return RedistResult(
            feasible=True,
            u=inst.u_nom,
            lam=Fraction(0),
            passes=0,
            lambda_trace=(),
            max_authority_m=m_val,
            obj=quad_obj(inst, inst.u_nom),
            residual=phi0 - inst.b,
        )
    if m_val < inst.b:
        return RedistResult(
            feasible=False,
            u=u_bar,
            lam=Fraction(0),
            passes=0,
            lambda_trace=(),
            max_authority_m=m_val,
            obj=quad_obj(inst, u_bar),
            residual=m_val - inst.b,
        )

    free: set[int] = {i for i in range(inst.n) if inst.a[i] != 0}
    sat: set[int] = set()
    lam_trace: list[Fraction] = []

    for pass_idx in range(1, inst.n + 1):
        d_sum = sum((inst.a[i] * inst.a[i] / inst.w[i] for i in free), Fraction(0))
        if d_sum == 0:
            return RedistResult(
                feasible=True,
                u=u_bar,
                lam=lam_trace[-1] if lam_trace else Fraction(0),
                passes=pass_idx - 1,
                lambda_trace=tuple(lam_trace),
                max_authority_m=m_val,
                obj=quad_obj(inst, u_bar),
                residual=m_val - inst.b,
            )
        sat_contrib = sum((inst.a[i] * u_bar[i] for i in sat), Fraction(0))
        free_contrib = sum((inst.a[i] * inst.u_nom[i] for i in free), Fraction(0))
        lam = (inst.b - sat_contrib - free_contrib) / d_sum
        lam_trace.append(lam)

        u_tilde = {i: inst.u_nom[i] + lam * inst.a[i] / inst.w[i] for i in free}
        violating = {i for i in free if inst.a[i] * (u_tilde[i] - u_bar[i]) > 0}
        if not violating:
            u_list = [inst.u_nom[i] for i in range(inst.n)]
            for i in free:
                u_list[i] = u_tilde[i]
            for i in sat:
                u_list[i] = u_bar[i]
            u_sol = tuple(u_list)
            return RedistResult(
                feasible=True,
                u=u_sol,
                lam=lam,
                passes=pass_idx,
                lambda_trace=tuple(lam_trace),
                max_authority_m=m_val,
                obj=quad_obj(inst, u_sol),
                residual=dot_q(inst.a, u_sol) - inst.b,
            )
        sat |= violating
        free -= violating

    return RedistResult(
        feasible=True,
        u=u_bar,
        lam=lam_trace[-1] if lam_trace else Fraction(0),
        passes=inst.n,
        lambda_trace=tuple(lam_trace),
        max_authority_m=m_val,
        obj=quad_obj(inst, u_bar),
        residual=m_val - inst.b,
    )


# ---------------------------------------------------------------------------
# Proposition 3 & Eq. (21): Exact Rational & Outward-Rounded Float64 Gate
# ---------------------------------------------------------------------------


def verified_interval_gate(
    r_lo: Fraction,
    r_max_hi: Fraction,
    d_lo_minus: Sequence[Fraction],
    d_lo_plus: Sequence[Fraction],
) -> VerifyVerdict:
    """Exact 3-way verified interval gate matching Lean `verifiedIntervalGate` bit-for-bit."""
    if r_lo >= 0 and all(d >= 0 for d in d_lo_minus) and all(d >= 0 for d in d_lo_plus):
        return VerifyVerdict.CERTIFIED_FEASIBLE
    if r_max_hi < 0:
        return VerifyVerdict.CERTIFIED_INFEASIBLE
    return VerifyVerdict.UNRESOLVED_NUMERICAL


def _down(x: float) -> float:
    """Guaranteed IEEE-754 downward outward bound for a finite float result."""
    if not math.isfinite(x):
        return -math.inf
    return math.nextafter(x, -math.inf)


def _up(x: float) -> float:
    """Guaranteed IEEE-754 upward outward bound for a finite float result."""
    if not math.isfinite(x):
        return math.inf
    return math.nextafter(x, math.inf)


def f64_iv_add(x: Float64Interval, y: Float64Interval) -> Float64Interval:
    if not (math.isfinite(x.lo) and math.isfinite(y.lo)):
        lo = -math.inf
    elif x.lo == 0.0:
        lo = y.lo
    elif y.lo == 0.0:
        lo = x.lo
    else:
        lo = _down(x.lo + y.lo)
    if not (math.isfinite(x.hi) and math.isfinite(y.hi)):
        hi = math.inf
    elif x.hi == 0.0:
        hi = y.hi
    elif y.hi == 0.0:
        hi = x.hi
    else:
        hi = _up(x.hi + y.hi)
    return Float64Interval(lo=lo, hi=hi)


def f64_iv_sub(x: Float64Interval, y: Float64Interval) -> Float64Interval:
    if not (math.isfinite(x.lo) and math.isfinite(y.hi)):
        lo = -math.inf
    elif x.lo == y.hi:
        lo = 0.0
    elif y.hi == 0.0:
        lo = x.lo
    else:
        lo = _down(x.lo - y.hi)
    if not (math.isfinite(x.hi) and math.isfinite(y.lo)):
        hi = math.inf
    elif x.hi == y.lo:
        hi = 0.0
    elif y.lo == 0.0:
        hi = x.hi
    else:
        hi = _up(x.hi - y.lo)
    return Float64Interval(lo=lo, hi=hi)


def f64_iv_mul_points(a: float, u: float) -> Float64Interval:
    if not (math.isfinite(a) and math.isfinite(u)):
        return Float64Interval(-math.inf, math.inf)
    if a == 0.0 or u == 0.0:
        return Float64Interval(0.0, 0.0)
    prod = a * u
    # Exact product of two finite float64 numbers lies within 1 ULP of `prod`
    return Float64Interval(lo=_down(prod), hi=_up(prod))


def f64_iv_dot(a: Sequence[float], u: Sequence[float]) -> Float64Interval:
    acc = Float64Interval(0.0, 0.0)
    for ai, ui in zip(a, u, strict=True):
        acc = f64_iv_add(acc, f64_iv_mul_points(ai, ui))
    return acc


def verify_float64_candidate(
    a: Sequence[float],
    b: float,
    u_min: Sequence[float],
    u_max: Sequence[float],
    u_nom: Sequence[float],
    u_hat: Sequence[float],
) -> Float64GateResult:
    """Section V Prop. 3 & Eq. (21) outward-rounded IEEE-754 `float64` candidate verifier.

    Computes rigorous outward enclosures for `R(u_hat) = a^T u_hat - b`, box slacks `d_i^-, d_i^+`,
    and maximal residual `M - b = a^T u_bar - b`. Rejects sign-flip mirages fail-closed.
    """
    n = len(a)
    if not (len(u_min) == len(u_max) == len(u_nom) == len(u_hat) == n):
        raise ValueError("verify_float64_candidate: all input vectors must have equal length")
    inputs_well_posed = (
        math.isfinite(b)
        and all(math.isfinite(x) for x in (*a, *u_min, *u_max, *u_nom))
        and all(u_min[i] <= u_max[i] for i in range(n))
    )
    u_bar: list[float] = []
    for i in range(n):
        if a[i] > 0.0:
            u_bar.append(u_max[i])
        elif a[i] < 0.0:
            u_bar.append(u_min[i])
        else:
            u_bar.append(min(u_max[i], max(u_min[i], u_nom[i])))
    u_bar_t = tuple(u_bar)

    # Naive float64 residual (for diagnostic comparison against outward gate)
    naive_dot = 0.0
    for ai, ui in zip(a, u_hat, strict=True):
        naive_dot += ai * ui
    naive_res = naive_dot - b

    # Rigorous outward enclosure of R(u_hat) = a^T u_hat - b
    b_iv = Float64Interval(b, b)
    r_iv = f64_iv_sub(f64_iv_dot(a, u_hat), b_iv)
    r_max_iv = f64_iv_sub(f64_iv_dot(a, u_bar_t), b_iv)

    d_lo_minus: list[float] = []
    d_lo_plus: list[float] = []
    for i in range(n):
        dm = f64_iv_sub(Float64Interval(u_hat[i], u_hat[i]), Float64Interval(u_min[i], u_min[i]))
        dp = f64_iv_sub(Float64Interval(u_max[i], u_max[i]), Float64Interval(u_hat[i], u_hat[i]))
        d_lo_minus.append(dm.lo)
        d_lo_plus.append(dp.lo)

    all_finite = (
        inputs_well_posed
        and all(math.isfinite(x) for x in u_hat)
        and math.isfinite(r_iv.lo)
        and all(math.isfinite(x) for x in d_lo_minus)
        and all(math.isfinite(x) for x in d_lo_plus)
    )

    if all_finite and r_iv.lo >= 0.0 and all(x >= 0.0 for x in d_lo_minus) and all(x >= 0.0 for x in d_lo_plus):
        verdict = VerifyVerdict.CERTIFIED_FEASIBLE
        accepted = tuple(u_hat)
    elif inputs_well_posed and math.isfinite(r_max_iv.hi) and r_max_iv.hi < 0.0:
        verdict = VerifyVerdict.CERTIFIED_INFEASIBLE
        accepted = u_bar_t
    else:
        verdict = VerifyVerdict.UNRESOLVED_NUMERICAL
        accepted = u_bar_t

    return Float64GateResult(
        verdict=verdict,
        naive_float_residual=naive_res,
        outward_r_lo=r_iv.lo,
        outward_r_max_hi=r_max_iv.hi,
        outward_d_lo_minus=tuple(d_lo_minus),
        outward_d_lo_plus=tuple(d_lo_plus),
        accepted_u=accepted,
        fallback_u_bar=u_bar_t,
    )


# ---------------------------------------------------------------------------
# Section VII-B: Longitudinal Angle-of-Attack (AoA) Flight-Envelope Protection
# ---------------------------------------------------------------------------


def aoa_hocbf_increment_instance(
    alpha: Fraction,
    q: Fraction,
    alpha_ref: Fraction,
    u_prev: Sequence[Fraction],
) -> CbfInstance:
    """Exact rational Section VII-B longitudinal AoA HOCBF-QP in increment form (Eqs. 7-9, 24-27)."""
    c = (Fraction(3, 4), Fraction(13, 20), Fraction(-11, 20), Fraction(-7, 10))
    a = tuple(-ci for ci in c)
    w = (Fraction(1), Fraction(1), Fraction(6, 5), Fraction(6, 5))
    d = Fraction(9, 10)
    k_alpha = Fraction(17, 10)
    k_q = Fraction(14, 5)
    k1 = Fraction(2)
    k2 = Fraction(3)
    alpha_max = Fraction(6, 25)
    ts = Fraction(1, 100)

    q_ref = k_alpha * (alpha_ref - alpha)
    q_dot_des = k_q * (q_ref - q)
    nu_des = q_dot_des + d * q
    c_winv_c = sum((c[i] * c[i] / w[i] for i in range(4)), Fraction(0))
    u_nom = tuple((c[i] / w[i]) * nu_des / c_winv_c for i in range(4))

    h_val = alpha_max - alpha
    b_orig = (k1 + k2 - d) * q - (k1 * k2) * h_val
    return reduce_position_rate(
        a=a,
        b=b_orig,
        u_min=(Fraction(-1, 2),) * 4,
        u_max=(Fraction(1, 2),) * 4,
        u_prev=u_prev,
        u_nom=u_nom,
        u_dot_min=(Fraction(-2),) * 4,
        u_dot_max=(Fraction(2),) * 4,
        w=w,
        ts=ts,
    )


def simulate_aoa_flight_envelope(steps: int = 2200) -> dict[str, object]:
    """Run Section VII-B 2,200-step longitudinal AoA simulation (filtered vs unfiltered)."""
    c = (0.75, 0.65, -0.55, -0.70)
    w = (1.0, 1.0, 1.2, 1.2)
    d = 0.9
    k_alpha = 1.7
    k_q = 2.8
    k1 = 2.0
    k2 = 3.0
    alpha_max = 0.24
    ts = 0.01
    c_winv_c = sum(c[i] * c[i] / w[i] for i in range(4))

    def _run(use_cbf: bool) -> dict[str, float | int | bool]:
        alpha = 0.10
        q = 0.0
        u_prev = (0.0, 0.0, 0.0, 0.0)
        max_alpha = alpha
        min_h = alpha_max - alpha
        all_feasible = True
        modified_steps = 0
        min_cbf_residual = math.inf

        for k in range(steps):
            t = k * ts
            alpha_ref = 0.39 if (3.0 <= t < 14.0) else 0.10
            q_ref = k_alpha * (alpha_ref - alpha)
            q_dot_des = k_q * (q_ref - q)
            nu_des = q_dot_des + d * q
            u_nom = tuple((c[i] / w[i]) * nu_des / c_winv_c for i in range(4))

            v_min = tuple(max(-0.5 - u_prev[i], -2.0 * ts) for i in range(4))
            v_max = tuple(min(0.5 - u_prev[i], 2.0 * ts) for i in range(4))
            v_nom = tuple(u_nom[i] - u_prev[i] for i in range(4))

            if use_cbf:
                h_val = alpha_max - alpha
                b_orig = (k1 + k2 - d) * q - (k1 * k2) * h_val
                inst = CbfInstance(
                    a=tuple(Fraction(-ci) for ci in c),
                    b=Fraction(b_orig) - sum(Fraction(-c[i]) * Fraction(u_prev[i]) for i in range(4)),
                    u_min=tuple(Fraction(x) for x in v_min),
                    u_max=tuple(Fraction(x) for x in v_max),
                    u_nom=tuple(Fraction(x) for x in v_nom),
                    w=tuple(Fraction(wi) for wi in w),
                )
                sol = solve_breakpoint_sweep(inst)
                if not sol.feasible:
                    all_feasible = False
                v_cmd = tuple(float(x) for x in sol.u)
                v_clipped_nom = tuple(min(v_max[i], max(v_min[i], v_nom[i])) for i in range(4))
                if any(abs(v_cmd[i] - v_clipped_nom[i]) > 1e-12 for i in range(4)):
                    modified_steps += 1
                res_exact = float(sol.residual)
                if res_exact < min_cbf_residual:
                    min_cbf_residual = res_exact
            else:
                v_cmd = tuple(min(v_max[i], max(v_min[i], v_nom[i])) for i in range(4))

            u_cmd = tuple(u_prev[i] + v_cmd[i] for i in range(4))
            # RK4 integration over [t, t + ts] with piecewise-constant u_cmd
            cu = sum(c[i] * u_cmd[i] for i in range(4))
            k1_a, k1_q = q, -d * q + cu
            k2_a, k2_q = q + 0.5 * ts * k1_q, -d * (q + 0.5 * ts * k1_q) + cu
            k3_a, k3_q = q + 0.5 * ts * k2_q, -d * (q + 0.5 * ts * k2_q) + cu
            k4_a, k4_q = q + ts * k3_q, -d * (q + ts * k3_q) + cu
            alpha = alpha + (ts / 6.0) * (k1_a + 2.0 * k2_a + 2.0 * k3_a + k4_a)
            q = q + (ts / 6.0) * (k1_q + 2.0 * k2_q + 2.0 * k3_q + k4_q)
            u_prev = u_cmd

            if alpha > max_alpha:
                max_alpha = alpha
            h_cur = alpha_max - alpha
            if h_cur < min_h:
                min_h = h_cur

        return {
            "steps": steps,
            "all_feasible": all_feasible,
            "modified_steps": modified_steps,
            "max_alpha_rad": round(max_alpha, 6),
            "min_h_rad": round(min_h, 6),
            "min_cbf_residual": 0.0 if min_cbf_residual == math.inf else min_cbf_residual,
        }

    return {"filtered": _run(True), "unfiltered": _run(False)}


# ---------------------------------------------------------------------------
# Channel-1 Connectome Evergreen Surface-Budget CBF Safety Filter
# ---------------------------------------------------------------------------


def connectome_evergreen_1d_filter(
    h_now: Fraction,
    alpha: Fraction,
    h_next_nom: Fraction,
    u_min: Fraction,
    u_max: Fraction,
) -> tuple[Fraction, Fraction, SweepResult]:
    """Channel-1 Connectome Evergreen 1D barrier filter matching Lean `channel1FilterU` & `CF10`."""
    b_cbf = (Fraction(1) - alpha) * h_now - h_next_nom
    u_closed = clip_q(max(Fraction(0), b_cbf), u_min, u_max)
    inst = CbfInstance(
        a=(Fraction(1),),
        b=b_cbf,
        u_min=(u_min,),
        u_max=(u_max,),
        u_nom=(Fraction(0),),
        w=(Fraction(1),),
    )
    sol = solve_breakpoint_sweep(inst)
    return b_cbf, u_closed, sol
