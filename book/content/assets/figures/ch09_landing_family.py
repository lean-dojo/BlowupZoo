"""The landing slope as a function of the landing parameter D (chapter 09, figure ch09-landing-family).

Data sources, all transcribed from the Lean definitions and integrated in floating point:

* `BoussinesqBlowup.Reduced`: `flatZ`, `flatStep` (the smooth step, the integral of
  exp(-1/(y(1-y))) normalised by flatZ), `torque`, `overTilt`, `feedDen`, `rsField`, `rsInit`,
  `coastSigma`, `bProfile`.
* `BoussinesqBlowup.ReducedSystem.Dressed.Manoeuvre`: `u0 = 1/5`, `flatHump`, `flatBeta`, `flatOverTiltField`
  with the trivial dressing, and `FlatLandingSlope` (V/Theta at the end of an over-tilt of length
  D).
* `BoussinesqBlowup.ReducedSystem.LandingWindows`: the undressed windows `FlatWindowsUndressed` (crossing
  sv in [1.90026, 1.90748], coastSigma in [1.40024, 1.40752], V/Theta at the crossing in
  [0.29240, 0.29652]; landing slope positive for D in [0.0005, 1.51] and negative for D in
  [1.56, 1.75]; landing root in [1.47, 1.60]) and the dressed Big-box cut points `rbZlo` and
  `rbZhi` (1.50597 and 1.55397, the constants of the first cell), used by `Tower.hii_of_W`.

The state (C, Phi, Theta, V) of `rsField` is integrated as (C, Phi, r) with r = V/Theta, since
Theta grows by orders of magnitude while r stays of order one: r' = torque - r^2/feedDen. The
pre-crossing run uses p = flatStep(s) from rsInit psi0 c0 1 w and stops where
overTilt = C tan(psi0 p)/psi0 reaches 1. The over-tilt run of length D then uses flatBeta with
sigma = coastSigma. The script asserts that every box point lands inside the Lean windows.
"""

from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.interpolate import CubicHermiteSpline
from scipy.optimize import brentq

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402


# ------------------------------------------------------------------ flatStep (Reduced)

def _bump(y: float) -> float:
    return float(np.exp(-1.0 / (y * (1.0 - y)))) if 0.0 < y < 1.0 else 0.0


def _bump_vec(y):
    y = np.asarray(y, dtype=float)
    out = np.zeros_like(y)
    m = (y > 0) & (y < 1)
    out[m] = np.exp(-1.0 / (y[m] * (1.0 - y[m])))
    return out


_NODES = np.linspace(0.0, 1.0, 4097)
_PIECES = np.array([quad(_bump, a, b, epsabs=1e-18, epsrel=1e-13)[0]
                    for a, b in zip(_NODES[:-1], _NODES[1:])])
FLAT_Z = float(_PIECES.sum())
_CUM = np.concatenate([[0.0], np.cumsum(_PIECES)]) / FLAT_Z
_STEP = CubicHermiteSpline(_NODES, _CUM, _bump_vec(_NODES) / FLAT_Z)


def step(x: float) -> float:
    return float(_STEP(min(max(x, 0.0), 1.0)))


U0 = 0.2                      # ReducedSystem.u0


# ------------------------------------------------------------------ the two runs

def pre_crossing(psi: float, c0: float, w: float):
    """rsField with p = flatStep s, stopped at overTilt = 1. Returns sv and (C, Phi, r)."""
    def rhs(s, y):
        C, Phi, r = y
        p = step(s)
        feed = psi ** 2 + C ** 2
        torque = np.cos(psi * p) - C * np.sin(psi * p) / psi
        return [Phi, np.sin(psi * p) / psi, torque - r * r / feed]

    def crossing(s, y):
        return y[0] * np.tan(psi * step(s)) / psi - 1.0
    crossing.terminal, crossing.direction = True, 1
    sol = solve_ivp(rhs, (0.0, 4.0), [psi * c0, 0.0, psi * w], method="LSODA",
                    rtol=1e-10, atol=1e-12, events=crossing)
    return float(sol.t_events[0][0]), sol.y_events[0][0]


def landing_slope(psi: float, sigma: float, D: float, xv) -> float:
    """FlatLandingSlope: r = V/Theta after an over-tilt of length D from the crossing state."""
    def beta(u, C):
        h = step(u / U0)
        hump = sigma * u * (1 - u / D) ** 2 * (1 - step((u - D + U0) / U0))
        return (C * np.tan(psi) / psi) * (1 - h) + (1 + hump) * h

    def rhs(u, y):
        C, Phi, r = y
        b = beta(u, C)
        den = np.sqrt(C * C + psi * psi * b * b)
        feed = psi ** 2 + C ** 2
        return [Phi, b / den, C * (1 - b) / den - r * r / feed]
    sol = solve_ivp(rhs, (0.0, D), list(xv), method="DOP853", rtol=1e-10, atol=1e-12)
    return float(sol.y[2, -1])


# ------------------------------------------------------------------ sweep and checks

BOX_POINTS = [  # (psi0, c0, w, label)
    (1 / 800, 0.0, 0.0, r"$\psi_0 = 1/800,\ c_0 = 0$"),
    (1 / 800, 1.0, 1.5, r"$\psi_0 = 1/800,\ c_0 = 1,\ w = 3/2$"),
    (1 / 100, 1.0, 1.5, r"$\psi_0 = 1/100,\ c_0 = 1,\ w = 3/2$"),
]
D_GRID = np.linspace(0.2, 1.75, 63)
D_ZOOM = np.linspace(1.44, 1.64, 41)

runs = []
for psi, c0, w, label in BOX_POINTS:
    sv, xv = pre_crossing(psi, c0, w)
    sigma = xv[1] * np.tan(psi) / psi          # coastSigma
    assert 1.90026 <= sv <= 1.90748, sv
    assert 1.40024 <= sigma <= 1.40752, sigma
    assert 0.29240 <= xv[2] <= 0.29652, xv[2]
    r_grid = np.array([landing_slope(psi, sigma, D, xv) for D in D_GRID])
    r_zoom = np.array([landing_slope(psi, sigma, D, xv) for D in D_ZOOM])
    for D, r in zip(np.concatenate([D_GRID, D_ZOOM]), np.concatenate([r_grid, r_zoom])):
        if D <= 1.51:
            assert r > 0, (D, r)
        if D >= 1.56:
            assert r < 0, (D, r)
    root = brentq(lambda D: landing_slope(psi, sigma, D, xv), 1.47, 1.60, xtol=1e-10)
    print(f"psi0={psi:.5f} c0={c0} w={w}: sv={sv:.5f} sigma={sigma:.5f} "
          f"r(sv)={xv[2]:.5f} root D={root:.5f}")
    runs.append((label, r_grid, r_zoom, root))


# ------------------------------------------------------------------ figure

fs.setup()
fig, (ax, az) = fs.figure(3.9, ncols=2, gridspec_kw={"width_ratios": [1.35, 1.0]})
colours = [fs.BLUE, fs.ORANGE, fs.GREEN]
styles = ["-", "--", ":"]

az.axvspan(1.47, 1.60, color=fs.PAPER_2, zorder=0)
for ax_ in (ax, az):
    ax_.axhline(0, color=fs.INK, lw=0.8)

ax.axvspan(0.2, 1.51, color=fs.SKY, alpha=0.10, zorder=0)
ax.axvspan(1.56, 1.75, color=fs.VERMILION, alpha=0.10, zorder=0)
for (label, r_grid, _, _), c, ls in zip(runs, colours, styles):
    ax.plot(D_GRID, r_grid, color=c, ls=ls, label=label)
ax.set_xlim(0.2, 1.75)
ax.set_ylim(-0.11, 0.30)
ax.set_xlabel("landing parameter D")
ax.set_ylabel(r"landing slope $V/\Theta$ at the end of the over-tilt")
ax.text(0.80, 0.06, "certified positive\nfor D up to 1.51", fontsize=9, color=fs.BLUE, ha="center")
ax.text(1.655, 0.12, "certified\nnegative\nfrom 1.56", fontsize=9, color=fs.VERMILION, ha="center")
ax.plot([1.47, 1.47, 1.60, 1.60], [0.225, 0.235, 0.235, 0.225], color=fs.INK, lw=1.0)
ax.text(1.535, 0.245, "root window\n[1.47, 1.60]", fontsize=9, color=fs.INK, ha="center")
ax.legend(loc="lower left")
ax.set_title("The family of stages, one run per D")

for (label, _, r_zoom, root), c, ls in zip(runs, colours, styles):
    az.plot(D_ZOOM, r_zoom * 1e3, color=c, ls=ls)
    az.plot([root], [0], "o", color=c, ms=5)
for x, name in [(1.50597, "1.5060"), (1.55397, "1.5540")]:
    az.axvline(x, color=fs.PURPLE, lw=1.1, ls="-.")
    az.text(x, 21, name, rotation=90, va="top", ha="right", fontsize=9, color=fs.PURPLE)
az.set_xlim(1.44, 1.64)
az.set_ylim(-35, 25)
az.set_xlabel("landing parameter D")
az.set_ylabel(r"$V/\Theta$ (units of $10^{-3}$)")
az.set_title("Near the root, with the dressed cut points")

fig.tight_layout()
print(fs.save(fig, "ch09-landing-family.png"))
