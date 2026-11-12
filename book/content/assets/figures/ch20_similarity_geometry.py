"""Similarity geometry of the NS proof: coordinates (3.2) and the regions of Theorem 3.1.

Left: level sets of q in the (z, tau) half plane, where q > 0 is the unique root of
q - z^2 q^(2h) = tau (NavierStokes.SimilarityCoordinates.coordinateQ, exists_positive_solution,
positive_solution_unique), together with the curves |eta| = 1/2, i.e. tau = (3/4) q, |z| = q^D / 2.
On the line tau = 0 the coordinate stays positive away from z = 0, q = |z|^(1/D); only the point
(z, tau) = (0, 0) has q = 0, which is where the singularity sits.
Right: in the (r, z) plane at two times, the regions cut out by X = r^2 / (2q):
the core X <= X_c with |eta| <= 1/2, the stress annulus X_a < X < X_b where the waves live, and the
exterior X >= X_ext where the field is the exact heat swirl of Theorem 3.1(iii). The thresholds
X_c = 2, X_a = 4, X_b = 12, X_ext = 30 are illustrative, and h = 0.15 is exaggerated (the proof
has 0 < h < 1/100).
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

H = 0.15
D = 0.5 - H
XC, XA, XB, XEXT = 2.0, 4.0, 12.0, 30.0


def solve_q(zv, tau):
    q = tau + np.abs(zv) ** (1 / D) + 1e-300
    with np.errstate(all="ignore"):
        return _newton(q, zv, tau)


def _newton(q, zv, tau):
    for _ in range(80):
        g = q - zv**2 * q ** (2 * H) - tau
        dg = 1 - 2 * H * zv**2 * q ** (2 * H - 1)
        q = np.maximum(q - g / dg, 0.5 * q)
    return q


def main() -> None:
    fs.setup()
    fig, (ax, bx) = fs.plt.subplots(1, 2, figsize=(fs.WIDTH, 4.8))
    fig.subplots_adjust(left=0.08, right=0.98, bottom=0.22, top=0.92, wspace=0.28)

    z = np.linspace(-1, 1, 401)
    tau = np.linspace(0, 0.5, 301)
    ZZ, TT = np.meshgrid(z, tau)
    Q = solve_q(ZZ, TT)
    levels = [0.05, 0.1, 0.2, 0.35, 0.5]
    cs = ax.contour(ZZ, TT, Q, levels=levels, colors=[fs.BLUE], linewidths=1.2)
    # One label per level: at the top of the arc (z = 0, tau = q), between the two branches of
    # |eta| = 1/2, except the top level, whose arc touches the upper edge; it is labelled on its flank.
    spots = [(0.0, v) for v in levels[:-1]]
    spots.append((float(np.sqrt(0.65 * levels[-1] / levels[-1] ** (2 * H))), 0.35 * levels[-1]))
    ax.clabel(cs, fmt=lambda v: f"q={v:g}", fontsize=8, manual=spots, inline_spacing=3)
    qs = np.linspace(0, 0.66, 200)
    for sgn in (1, -1):
        ax.plot(sgn * 0.5 * qs**D, 0.75 * qs, color=fs.VERMILION, ls="--", lw=1.4,
                label=r"$|\eta| = 1/2$" if sgn == 1 else None)
    ax.plot([0], [0], "o", color=fs.BLACK, ms=5, clip_on=False, zorder=5,
            label=r"$q = 0$ only at $(z, \tau) = (0, 0)$")
    ax.set_xlim(-1, 1); ax.set_ylim(0, 0.5)
    ax.set_xlabel("$z$"); ax.set_ylabel(r"$\tau = 1 - t$")
    ax.set_title(f"Level sets of q (h = {H})")
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.15), ncol=2, fontsize=9)

    zr = np.linspace(-0.8, 0.8, 301)
    for tau0, ls, col in ((0.04, "-", fs.BLUE), (0.01, "--", fs.ORANGE)):
        q = solve_q(zr, tau0)
        for Xv, lw in ((XC, 2.0), (XA, 1.0), (XB, 1.0), (XEXT, 1.4)):
            rr = np.sqrt(2 * Xv * q)
            if Xv == XC:
                zc = 0.5 * (tau0 / 0.75) ** D
                m = np.abs(zr) <= zc
                bx.plot(rr[m], zr[m], color=col, ls=ls, lw=lw)
                bx.plot([0, rr[m][0]], [zr[m][0]] * 2, color=col, ls=ls, lw=lw)
                bx.plot([0, rr[m][-1]], [zr[m][-1]] * 2, color=col, ls=ls, lw=lw)
            else:
                bx.plot(rr, zr, color=col, ls=ls, lw=lw)
        qa, qb = np.sqrt(2 * XA * q), np.sqrt(2 * XB * q)
        bx.fill_betweenx(zr, qa, qb, color=col, alpha=0.15, lw=0)
        bx.plot([], [], color=col, ls=ls, label=rf"$\tau = {tau0}$")
    bx.text(0.03, 0.0, "core", fontsize=9, va="center")
    bx.annotate("annulus (waves)", (0.8, 0.12), (0.42, 0.36), fontsize=9, ha="center",
                arrowprops=dict(arrowstyle="->", color=fs.MUTED))
    bx.annotate(r"exterior $X \geq X_{\mathrm{ext}}$", (1.64, -0.04), (0.40, -0.40), fontsize=9,
                ha="center", arrowprops=dict(arrowstyle="->", color=fs.MUTED))
    bx.set_xlim(0, 1.8); bx.set_ylim(-0.8, 0.8)
    bx.set_xlabel("$r$"); bx.set_ylabel("$z$")
    bx.set_title("Core, annulus and exterior at two times")
    bx.legend(loc="upper left", fontsize=9)
    print(fs.save(fig, "ch20-similarity-geometry.png"))


if __name__ == "__main__":
    main()
