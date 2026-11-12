"""The reduction integral I(1) >= 0.625739 and the uniform slope bound it gives.

Left: the integrand 1/(D V0^2) of (4.26) in the Euler paper, with D = 1 + (eps^2 s^2)^2 and V0 the
zero-slope solution of ((1 + (eps^2 s^2)^2) V')' = 2 (1 - eps^2 (eps^2 s^2)) V, for eps = 1/4 (the
largest value allowed by Euler.PacketGrowth.scalarODE_slope_uniform_lower_rational) and
eps = 1/20, against the pointwise lower bound (256/257) sech^2(sqrt 2 s) of the paper's proof.  The
bound integrates to (256/257) tanh(sqrt 2)/sqrt 2, which
Core.CertifiedBounds.euler_reduction_integral_lower shows exceeds 625739/1000000.

Right: V_lambda/(V0 (1 + lambda)) = (1 + lambda I(tau))/(1 + lambda) for several slopes lambda,
with eps = 1/4.  For tau >= 1 it stays above 0.625739, which is
Euler.PacketGrowth.scalarODE_slope_uniform_lower_rational.

Writes ch30-reduction-integral.png.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp, cumulative_trapezoid

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

C = 0.625739


def solve(eps, lam, tmax, n=2000):
    def rhs(t, y):
        V, flux = y
        D = 1 + (eps**2 * t**2) ** 2
        return [flux / D, 2 * (1 - eps**2 * (eps**2 * t**2)) * V]
    ts = np.linspace(0, tmax, n)
    s = solve_ivp(rhs, [0, tmax], [1.0, lam], t_eval=ts, rtol=1e-11, atol=1e-13)
    return ts, s.y[0]


if __name__ == "__main__":
    fs.setup()
    fig, (ax, bx) = fs.figure(3.9, ncols=2)
    bound = 256 / 257 * np.tanh(np.sqrt(2)) / np.sqrt(2)
    for eps, col, ls in [(0.25, fs.BLUE, "-"), (0.05, fs.ORANGE, "--")]:
        ts, V0 = solve(eps, 0.0, 1.0)
        D = 1 + (eps**2 * ts**2) ** 2
        integrand = 1 / (D * V0**2)
        I1 = np.trapezoid(integrand, ts)
        ax.plot(ts, integrand, color=col, ls=ls, label=rf"$\varepsilon = {eps}$:  $I(1) = {I1:.6f}$")
        print("eps", eps, "I(1)", I1)
    ts = np.linspace(0, 1, 400)
    ax.plot(ts, 256 / 257 / np.cosh(np.sqrt(2) * ts) ** 2, color=fs.GREEN, ls=":", lw=2.2,
            label=rf"$\frac{{256}}{{257}}\,\mathrm{{sech}}^2(\sqrt{{2}}\,s)$:  area ${bound:.6f}$")
    ax.set_xlabel(r"scaled time $s$")
    ax.set_title(r"integrand $1/(D\,V_0^2)$ on $[0, 1]$")
    ax.set_ylim(0, 1.05)
    ax.legend(loc="lower left")

    eps = 0.25
    tmax = 1 / eps + 2
    ts, V0 = solve(eps, 0.0, tmax)
    for lam, col, ls in [(0.5, fs.SKY, "-"), (2.0, fs.BLUE, "--"), (10.0, fs.VERMILION, "-."),
                         (100.0, fs.PURPLE, ":")]:
        _, Vl = solve(eps, lam, tmax)
        bx.plot(ts, Vl / (V0 * (1 + lam)), color=col, ls=ls, label=rf"$\lambda = {lam:g}$")
    bx.axhline(C, color=fs.GREEN, lw=1.4)
    bx.text(tmax * 0.98, C - 0.03, "0.625739", color=fs.GREEN, ha="right", va="top", fontsize=9)
    bx.axvline(1, color=fs.MUTED, lw=0.8)
    bx.set_xlabel(r"scaled time $\tau$  ($\varepsilon = 1/4$)")
    bx.set_title(r"$V_\lambda \,/\, ((1 + \lambda)\,V_0)$")
    bx.set_ylim(0, 1.05)
    bx.legend(loc="lower right")
    fig.tight_layout()
    fs.save(fig, "ch30-reduction-integral.png")
    print("bound", bound, "1e6/625739", 1e6 / C, "2 e^6", 2 * np.exp(6))
