"""The axial pulse of NS paper Appendix A.2 and A.3 and the pulse cone test of A.5.

The main pulse (Lean: NavierStokes.OutgoingSchedule.mainPulse) is R0(xi) = phi_b(xi)(1 - sigma(xi - 10))
with phi_b(xi) = int_0^xi sigma(50 v) dv and the smooth step (A.5)
sigma(y) = e^(-1/y^2) / (e^(-1/y^2) + e^(-1/(1-y)^2)). Lean proves R0 = xi - 1/100 on [1/50, 10]
(NavierStokes.OutgoingSchedule.mainPulse_eq_sub) and brackets the pulse constant
K_b = int_0^13 e^(-2 xi) R0^2 d xi between 0.2450492 and 0.245052
(NavierStokes.PulseAmplitude.pulseConstant_lower, pulseConstant_upper).
Left: R0 and the energy density e^(-2 xi) R0^2 whose integral is K_b.
Right: the two quadratics of the pulse cone test in A.5, sup(-2R^2 + 2.41R) < 0.74 and
sup(-3.5R^2 + 4.82R) < 1.68, against the thresholds of (A.24).
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from scipy.integrate import quad, cumulative_trapezoid

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402


def edge(x):
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    pos = x > 0
    out[pos] = np.exp(-1.0 / x[pos] ** 2)
    return out


def sigma(y):
    a = edge(y)
    b = edge(1.0 - np.asarray(y, dtype=float))
    return a / (a + b)


xi = np.linspace(0.0, 13.0, 130001)
ramp = cumulative_trapezoid(sigma(50 * xi), xi, initial=0.0)
R0 = ramp * (1.0 - sigma(xi - 10.0))
dens = np.exp(-2 * xi) * R0 ** 2
Kb = np.trapezoid(dens, xi)
amp = np.sqrt((1 - np.exp(-26)) / (4 * Kb))


def main():
    fs.setup()
    fig, (ax1, ax2) = fs.figure(3.8, ncols=2)
    ax1.plot(xi, R0, color=fs.BLUE, label=r"$R_0(\xi)$")
    ax1.set_xlabel(r"$\xi = \lambda y$")
    ax1.set_ylabel(r"$R_0$", color=fs.BLUE)
    ax1.set_xlim(0, 13)
    axb = ax1.twinx()
    axb.fill_between(xi, dens, color=fs.ORANGE, alpha=0.45)
    axb.plot(xi, dens, color=fs.ORANGE, lw=1.4)
    axb.set_ylabel(r"$e^{-2\xi}R_0^2$", color=fs.ORANGE)
    axb.grid(False)
    axb.spines["right"].set_visible(True)
    ax1.set_ylim(-0.3, 15)
    axb.set_ylim(0, 0.2 * 15.3 / 10.8)
    axb.text(0.2, 0.93, rf"$K_b \approx {Kb:.7f}$ (trapezoid rule)" + "\n" + r"Lean: $0.2450492 < K_b < 0.245052$",
             fontsize=9.5, transform=axb.transAxes, va="top")
    ax1.set_title("Main pulse and its energy weight")

    R = np.linspace(0, 1.4, 400)
    q1 = -2 * R ** 2 + 2.41 * R
    q2 = -3.5 * R ** 2 + 4.82 * R
    ax2.plot(R, q1, color=fs.GREEN, label=r"$-2R^2 + 2.41R$ bounds $b_s w$")
    ax2.plot(R, q2, color=fs.PURPLE, ls="--",
             label=r"$-3.5R^2 + 4.82R$ bounds $2b_s w + b_s^2/a + (a-2)w^2$")
    ax2.axhline(2.0, color=fs.VERMILION, lw=1.2)
    ax2.text(0.02, 2.04, "threshold 2 of (A.24)", color=fs.VERMILION, fontsize=9)
    m1, m2 = 2.41 ** 2 / 8, 4.82 ** 2 / 14
    ax2.plot([2.41 / 4], [m1], "o", color=fs.GREEN)
    ax2.plot([4.82 / 7], [m2], "s", color=fs.PURPLE)
    ax2.axhline(0.74, color=fs.GREEN, lw=1.0, ls=":")
    ax2.axhline(1.68, color=fs.PURPLE, lw=1.0, ls=":")
    ax2.text(1.44, 0.78, "margin 0.74", color=fs.GREEN, fontsize=9, ha="right")
    ax2.text(1.44, 1.72, "margin 1.68", color=fs.PURPLE, fontsize=9, ha="right")
    ax2.annotate(f"max {m1:.4f}", (2.41 / 4, m1), (2.41 / 4, 0.3), fontsize=9, ha="center",
                 arrowprops=dict(arrowstyle="-", color=fs.MUTED, lw=0.8))
    ax2.annotate(f"max {m2:.4f}", (4.82 / 7, m2), (4.82 / 7, 1.18), fontsize=9, ha="center",
                 arrowprops=dict(arrowstyle="-", color=fs.MUTED, lw=0.8))
    ax2.set_ylim(0, 3.0)
    ax2.set_xlim(-0.05, 1.46)
    ax2.set_xlabel(r"pulse value $R = R_b$")
    ax2.set_title("Quadratics of the pulse cone test")
    ax2.legend(loc="upper left", fontsize=8.5)
    fig.tight_layout()
    fs.save(fig, "ch21-pulse.png")
    print(f"K_b = {Kb:.7f}, amplitude sqrt((1-e^-26)/(4K_b)) = {amp:.5f}")
    print(f"R0(1/50) = {np.interp(0.02, xi, R0):.6f}, R0(5) = {np.interp(5, xi, R0):.6f}")
    print(f"maxima {m1:.5f} {m2:.5f}")


if __name__ == "__main__":
    main()
