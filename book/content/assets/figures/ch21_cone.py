"""The admissible stress cone of NS paper Section 4.3, equations (4.20) to (4.22).

In the cone coordinates P_c = p1 + t_s p2 and J_c = p2 - t_s p1 of (4.20) the relaxed cone is
P_c > 2 together with v_s < U(P_c, J_c), where

    U(P, J) = P + J^2/4 - |J| sqrt((P - 2)/2 + J^2/16)            (4.21)

(Lean: NavierStokes.ConeAlgebra.coneBound). For v_s > 2 Lemma 4.5 turns this into
P_c > v_s and (v_s - 2) J_c^2 < 2 (P_c - v_s)^2 (Lean: NavierStokes.ConeAlgebra.true_cone_iff).
The script fills the region {P > 2, v < U(P, J)} on a grid and draws the two lines of (4.22)
on top, so the picture checks the equivalence. The GIF sweeps v_s from 1.5 to 4; the PNG is
the frame v_s = 3.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from matplotlib.animation import FuncAnimation, PillowWriter

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402


def cone_bound(P, J):
    rad = np.maximum((P - 2) / 2 + J ** 2 / 16, 0.0)
    return P + J ** 2 / 4 - np.abs(J) * np.sqrt(rad)


P = np.linspace(0.0, 10.0, 501)
J = np.linspace(-8.0, 8.0, 481)
PP, JJ = np.meshgrid(P, J)
UU = cone_bound(PP, JJ)


def draw(ax, v):
    ax.clear()
    inside = (PP > 2) & (v < UU)
    ax.contourf(PP, JJ, inside.astype(float), levels=[0.5, 1.5], colors=[fs.SKY], alpha=0.55)
    ax.axvline(2.0, color=fs.MUTED, lw=1.0, ls=":")
    if v > 2:
        slope = np.sqrt(2.0 / (v - 2.0))
        Ps = np.linspace(v, 10, 50)
        ax.plot(Ps, slope * (Ps - v), color=fs.VERMILION, lw=1.8,
                label=r"$(v_s-2)J_c^2 = 2(P_c-v_s)^2$, Lemma 4.5")
        ax.plot(Ps, -slope * (Ps - v), color=fs.VERMILION, lw=1.8)
        ax.plot([v], [0], "o", color=fs.VERMILION)
        ax.text(v + 0.35, 0.0, r"vertex $P_c = v_s$", fontsize=9, color=fs.INK, va="center")
    else:
        ax.text(2.2, 6.6, r"$v_s \leq 2$: the cone is the half plane $P_c > 2$", fontsize=9.5)
    ax.set_xlim(0, 10)
    ax.set_ylim(-8, 8)
    ax.set_xlabel(r"$P_c = p_{s,1} + t_s\,p_{s,2}$")
    ax.set_ylabel(r"$J_c = p_{s,2} - t_s\,p_{s,1}$")
    ax.set_title(rf"Region $P_c > 2,\ v_s < \mathcal{{U}}(P_c, J_c)$ for $v_s = {v:.2f}$")
    ax.text(0.2, 7.0 if v > 2 else 5.6, r"$P_c = 2$", color=fs.MUTED, fontsize=9)
    from matplotlib.patches import Patch
    handles = [Patch(color=fs.SKY, alpha=0.55, label=r"grid points with $P_c > 2$, $v_s < \mathcal{U}$, (4.21)")]
    if v > 2:
        handles += ax.get_legend_handles_labels()[0]
    ax.legend(handles=handles, loc="upper center", bbox_to_anchor=(0.5, -0.14), ncol=2)


def main():
    fs.setup()
    fig, ax = fs.figure(4.6)
    draw(ax, 3.0)
    fs.save(fig, "ch21-cone.png")

    import matplotlib.pyplot as plt
    plt.rcParams["figure.dpi"] = 100
    fig, ax = plt.subplots(figsize=(fs.WIDTH, 5.2))
    fig.subplots_adjust(left=0.09, right=0.97, top=0.92, bottom=0.24)
    vs = np.concatenate([np.linspace(1.5, 4.0, 40), np.linspace(4.0, 1.5, 20)])
    anim = FuncAnimation(fig, lambda i: draw(ax, vs[i]), frames=len(vs))
    fs.check_no_dashes(fig)
    anim.save(fs.ASSETS / "ch21-cone.gif", writer=PillowWriter(fps=10), dpi=90)
    plt.close(fig)

    # Check (4.22) against (4.21) on the grid for v = 3.
    v = 3.0
    a = (PP > 2) & (v < UU)
    b = (PP > v) & ((v - 2) * JJ ** 2 < 2 * (PP - v) ** 2)
    print("grid points where the two descriptions differ:", int(np.sum(a != b)))


if __name__ == "__main__":
    main()
