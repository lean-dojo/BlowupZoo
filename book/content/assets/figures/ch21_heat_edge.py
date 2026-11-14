"""The heat factor of NS paper (4.29), Lemma A.6 and Proposition A.10, as the backward time shrinks.

H(Z) = Gamma(1+h)^(-1) int_0^inf e^(-v) v^h (1 + Z v)^(-h) dv
(Lean: NavierStokes.RadialHeatProfile.profile with a = 1 + h). The physical exterior swirl is
c_inf s^(-A) H(2 tau / s) with s = r^2/2 (Lean: NavierStokes.RadialHeatProfile.radialProfile,
which solves the radial heat equation, NavierStokes.RadialHeatProfile.forward_radial_heat_equation).
Left: (1 - H(2 tau/s))/h, the relative gap between the heat flow and the power law s^(-A),
divided by h. Lean's first order bound |H(Z) - 1| <= a (a - 1) Z = h (1 + h) Z
(NavierStokes.RadialHeatProfile.profile_h_sub_one_bound) is drawn dashed.
Right: the heat part of the outer shear ratio, a = 2 + 2h + 2 Z H'(Z)/H(Z) as in (A.56), shown
as (a - 2)/(2h). Lean's slope bound -Z H'/H < h (NavierStokes.RadialHeatProfile.profile_logSlope_lt)
is exactly the statement that this stays in (0, 1], so a > 2 at the outer edge.
h = 1/200 as in chapter 19. The GIF runs tau from 1 down to 10^(-3); the PNG is tau = 0.1.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from matplotlib.animation import FuncAnimation, PillowWriter
from scipy.special import roots_genlaguerre, gamma

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

h = 1 / 200
nodes, weights = roots_genlaguerre(160, h)
G = gamma(1 + h)


def H(Z):
    Z = np.atleast_1d(Z)[:, None]
    return (weights * (1 + Z * nodes) ** (-h)).sum(axis=1) / G


def ZHp(Z):
    Z = np.atleast_1d(Z)[:, None]
    return (weights * (-h) * Z * nodes * (1 + Z * nodes) ** (-h - 1)).sum(axis=1) / G


s = np.logspace(-4, 1, 400)


def draw(axes, tau):
    ax1, ax2 = axes
    for ax in axes:
        ax.clear()
    Z = 2 * tau / s
    Hv = H(Z)
    gap = (1 - Hv) / h
    ratio = 1 + ZHp(Z) / (h * Hv)
    ax1.semilogx(s, gap, color=fs.BLUE, label=r"$(1-\mathcal{H}(2\tau/s))/h$")
    ax1.semilogx(s, (1 + h) * Z, color=fs.BLUE, ls="--", lw=1.2,
                 label=r"first order bound $(1+h)Z$")
    ax1.set_ylim(0, 8)
    ax1.set_xlim(s[0], s[-1])
    ax1.set_xlabel(r"$s = r^2/2$")
    ax1.set_title(rf"Heat flow against the power law, $\tau = {tau:.3g}$")
    ax1.axvline(2 * tau, color=fs.MUTED, lw=1.0, ls=":")
    ax1.text(2 * tau * 1.15, 4.2, r"$s = 2\tau$", color=fs.MUTED, fontsize=9)
    ax1.legend(loc="upper center", bbox_to_anchor=(0.5, -0.2))
    ax2.semilogx(s, ratio, color=fs.VERMILION, label=r"$(a-2)/(2h)$, $a = 2+2h+2Z\mathcal{H}'/\mathcal{H}$")
    ax2.axhline(0, color=fs.INK, lw=0.8)
    ax2.axhline(1, color=fs.GREEN, lw=1.0, ls=":")
    ax2.text(1.3e-4, 1.03, "power law: a = 2 + 2h", color=fs.GREEN, fontsize=9,
             bbox=dict(facecolor="white", edgecolor="none", pad=1.0))
    ax2.set_ylim(-0.1, 1.15)
    ax2.set_xlim(s[0], s[-1])
    ax2.set_xlabel(r"$s = r^2/2$")
    ax2.set_title("Outer shear ratio stays above 2")
    ax2.axvline(2 * tau, color=fs.MUTED, lw=1.0, ls=":")
    ax2.legend(loc="upper center", bbox_to_anchor=(0.5, -0.2))


def main():
    fs.setup()
    fig, axes = fs.figure(4.3, ncols=2)
    draw(axes, 0.1)
    fig.tight_layout()
    fs.save(fig, "ch21-heat-edge.png")

    import matplotlib.pyplot as plt
    plt.rcParams["figure.dpi"] = 100
    fig, axes = plt.subplots(ncols=2, figsize=(fs.WIDTH, 4.3))
    taus = np.logspace(0, -3, 50)
    def frame(i):
        draw(axes, taus[i])
        fig.tight_layout()
    anim = FuncAnimation(fig, frame, frames=len(taus))
    frame(0)
    fs.check_no_dashes(fig)
    anim.save(fs.ASSETS / "ch21-heat-edge.gif", writer=PillowWriter(fps=10), dpi=90)
    plt.close(fig)

    Zs = np.array([0.0, 0.01, 0.1, 1.0, 10.0])
    print("H:", H(Zs))
    print("Taylor 1 - h(1+h)Z:", 1 - h * (1 + h) * Zs)
    print("-Z H'/H over h:", -ZHp(Zs) / H(Zs) / h)


if __name__ == "__main__":
    main()
