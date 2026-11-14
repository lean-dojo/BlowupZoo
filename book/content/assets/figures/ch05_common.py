"""Numerical integration of the reduced ODE of one stage, shared by the chapter 05 and 06 figures.

Everything here transcribes Lean definitions into floating point. Nothing is fitted or estimated.

* `BoussinesqBlowup.Reduced`: `flatZ`, `flatStep`, `flatControl`, `torque`, `overTilt`,
  `feedDen`, `rsField`, `rsInit`, `holdControl`, `coastSigma`, `bProfile`, `InBox`.
* `BoussinesqBlowup.ReducedSystem.Dressed.Manoeuvre`: `u0 = 1/5`, `flatHump`, `flatBeta`,
  `flatOverTiltControl`, `flatOverTiltField` with the trivial dressing, `FlatLandingSlope`,
  `IsFlatFirstRoot`, `IsFlatT3Sensitivity` and `FlatManoeuvre.control`.

The ODE is integrated with scipy's `solve_ivp`. The state (C, Phi, Theta, V) of `rsField` is
integrated in the equivalent form (C, Phi, r, log Theta) with r = V/Theta, because Theta grows by
many orders of magnitude while r stays of order one. Differentiating r = V/Theta along `rsField`
gives r' = torque - r^2 / feedDen and (log Theta)' = r / feedDen, which is exactly the third row of
the certificate field `Num.preRhsB`. The sensitivity delta of `IsFlatT3Sensitivity` is carried as
a fifth component. The smooth step is the Lean integral, evaluated by adaptive quadrature on 4096
cells and interpolated by a cubic Hermite spline with the exact derivative exp(-1/(y(1-y)))/flatZ.
"""

from __future__ import annotations

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.interpolate import CubicHermiteSpline
from scipy.optimize import brentq

# ---------------------------------------------------------------- the smooth step (Reduced)

def _bump_scalar(y: float) -> float:
    if y <= 0.0 or y >= 1.0:
        return 0.0
    return float(np.exp(-1.0 / (y * (1.0 - y))))


def bump(y):
    y = np.asarray(y, dtype=float)
    out = np.zeros_like(y)
    m = (y > 0) & (y < 1)
    out[m] = np.exp(-1.0 / (y[m] * (1.0 - y[m])))
    return out


_NCELL = 4096
_nodes = np.linspace(0.0, 1.0, _NCELL + 1)
_pieces = np.array([quad(_bump_scalar, _nodes[i], _nodes[i + 1], epsabs=1e-18, epsrel=1e-13)[0]
                    for i in range(_NCELL)])
FLAT_Z = float(_pieces.sum())                 # flatZ = integral of exp(-1/(y(1-y))) over [0, 1]
_cum = np.concatenate([[0.0], np.cumsum(_pieces)]) / FLAT_Z
_spline = CubicHermiteSpline(_nodes, _cum, bump(_nodes) / FLAT_Z)


def flat_step(x):
    """flatStep x = (integral from 0 to min (max x 0) 1 of the bump) / flatZ."""
    return _spline(np.clip(x, 0.0, 1.0))


def flat_step_d1(x):
    return bump(x) / FLAT_Z


def flat_step_d2(x):
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    m = (x > 0) & (x < 1)
    xm = x[m]
    out[m] = np.exp(-1.0 / (xm * (1 - xm))) * (1 - 2 * xm) / (xm * (1 - xm)) ** 2 / FLAT_Z
    return out


def fs(x: float) -> float:
    return float(flat_step(x))


# ---------------------------------------------------------------- reduced field (Reduced, ReducedSystem.Dressed)

U0 = 0.2                                      # ReducedSystem.u0


def torque(psi, p, C):
    return np.cos(psi * p) - C * np.sin(psi * p) / psi


def over_tilt(psi, p, C):
    return C * np.tan(psi * p) / psi


def feed_den(psi, C):
    return psi ** 2 + C ** 2


def hold_control(psi, C):
    return np.arctan(psi / C) / psi


def coast_sigma(psi, Phi):
    return Phi * np.tan(psi) / psi


def b_profile(sig, D, u):
    return sig * u * (1 - u / D) ** 2


def flat_hump(sig, D, u):
    return b_profile(sig, D, u) * (1 - fs((u - D + U0) / U0))


def flat_beta(psi, sig, D, u, C):
    h = fs(u / U0)
    return (C * np.tan(psi) / psi) * (1 - h) + (1 + flat_hump(sig, D, u)) * h


def flat_over_tilt_control(psi, sig, D, u, C):
    return np.arctan(psi * flat_beta(psi, sig, D, u, C) / C) / psi


def _pre_rhs(psi):
    def f(s, y):
        C, Phi, r, _L, dl = y
        p = fs(s)
        m = feed_den(psi, C)
        sn = np.sin(psi * p) / psi
        return [Phi, sn, torque(psi, p, C) - r * r / m, r / m,
                -(2 * r / m) * dl + C * sn - r * r * (C * C - psi * psi) / m ** 2]
    return f


def _ot_rhs(psi, sig, D):
    def f(u, y):
        C, Phi, r, _L, dl = y
        beta = flat_beta(psi, sig, D, u, C)
        den = np.sqrt(C * C + psi * psi * beta * beta)
        m = feed_den(psi, C)
        return [Phi, beta / den, C * (1 - beta) / den - r * r / m, r / m,
                -(2 * r / m) * dl + C * beta / den - r * r * (C * C - psi * psi) / m ** 2]
    return f


def _hold_rhs(psi):
    def f(s, y):
        C, Phi, r, _L = y
        m = feed_den(psi, C)
        return [Phi, 1.0 / np.sqrt(C * C + psi * psi), -r * r / m, r / m]
    return f


RTOL, ATOL = 1e-10, 1e-12


def pre_crossing(psi, c0, w):
    """rsField with p = flatControl from rsInit psi c0 1 w, stopped where overTilt reaches 1."""
    def ev(s, y):
        return over_tilt(psi, fs(s), y[0]) - 1.0
    ev.terminal, ev.direction = True, 1
    y0 = [psi * c0, 0.0, psi * w, 0.0, 0.0]
    sol = solve_ivp(_pre_rhs(psi), (0.0, 4.0), y0, method="LSODA", rtol=RTOL, atol=ATOL,
                    events=ev, dense_output=True)
    sv = float(sol.t_events[0][0])
    xv = sol.y_events[0][0]
    return sv, xv, sol


def over_tilt_run(psi, sig, D, xv, dense=False):
    return solve_ivp(_ot_rhs(psi, sig, D), (0.0, D), list(xv), method="DOP853", rtol=RTOL,
                     atol=ATOL, dense_output=dense)


def landing_slope(psi, sig, D, xv):
    """FlatLandingSlope: V/Theta at the end of the over-tilt window of length D."""
    return float(over_tilt_run(psi, sig, D, xv).y[2, -1])


def hold_run(psi, x_land, length=1.0):
    return solve_ivp(_hold_rhs(psi), (0.0, length), list(x_land[:4]), method="DOP853", rtol=RTOL,
                     atol=ATOL, dense_output=True)


def stage(psi, c0, w, need_w5=True, need_w8=True):
    """One stage at a box point: crossing, landing root, and the quantities the windows bound."""
    sv, xv, pre = pre_crossing(psi, c0, w)
    sig = coast_sigma(psi, xv[1])
    # The landing slope is positive for short humps and negative for long ones. Bracket the
    # first sign change on a grid from 0.3 and refine it with brentq.
    grid = np.arange(0.3, 1.80, 0.05)
    vals = [landing_slope(psi, sig, D, xv) for D in grid]
    k = next(i for i in range(len(vals) - 1) if vals[i] > 0 >= vals[i + 1])
    D_land = brentq(lambda D: landing_slope(psi, sig, D, xv), grid[k], grid[k + 1], xtol=1e-13)
    ot = over_tilt_run(psi, sig, D_land, xv, dense=True)
    x_land = ot.y[:, -1]
    ss = np.linspace(0.0, sv, 4001)
    r_pre = pre.sol(ss)[2]
    uu = np.linspace(0.0, D_land, 8001)
    yy = ot.sol(uu)
    beta = np.array([flat_beta(psi, sig, D_land, u, C) for u, C in zip(uu, yy[0])])
    out = dict(psi=psi, c0=c0, w=w, sv=sv, sigma=sig, r_cross=float(xv[2]),
               sup_r_pre=float(r_pre.max()), D_land=D_land, SD=sv + D_land,
               Phi_land=float(x_land[1]), C_land=float(x_land[0]),
               hold_land=float(hold_control(psi, x_land[0])),
               excess=float(beta.max() - 1), J=float(x_land[4]),
               bhat=4 * sig * D_land / 27, pre=pre, ot=ot, xv=xv, x_land=x_land)
    if need_w8:
        h = 1e-4
        out["dr_dD"] = (landing_slope(psi, sig, D_land + h, xv)
                        - landing_slope(psi, sig, D_land - h, xv)) / (2 * h)
    if need_w5:
        p_ot = np.array([flat_over_tilt_control(psi, sig, D_land, u, C) for u, C in zip(uu, yy[0])])
        du = uu[1] - uu[0]
        p2_ot = np.gradient(np.gradient(p_ot, du), du)[2:-2]
        p2_pre = np.abs(flat_step_d2(np.linspace(0, 1, 20001))).max()
        out["sup_p2"] = float(max(p2_pre, np.abs(p2_ot).max()))
    return out


def box_grid(n_psi=3, n_c=3, n_w=3):
    """Points of the Lean box InBox: 0 < psi0 <= 1/100, c0 in [0, 1], w in [0, 3/2]."""
    psis = np.linspace(0.002, 0.01, n_psi)
    cs = np.linspace(0.0, 1.0, n_c)
    ws = np.linspace(0.0, 1.5, n_w)
    return [(float(p), float(c), float(w)) for p in psis for c in cs for w in ws]


if __name__ == "__main__":
    import time
    print("flatZ", repr(FLAT_Z), "Lean encloses it in [0.0070298584066, 0.0070298584068]")
    t = time.time()
    st = stage(0.01, 0.0, 0.0)
    print({k: v for k, v in st.items() if isinstance(v, float)}, time.time() - t)
