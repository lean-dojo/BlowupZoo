"""Borel summation with doubling cutoffs, a toy version of NS paper Lemma 5.4.

Lemma 5.4 sums a formal expansion sum_j q^(g_j) f_j whose coefficients may grow without
control, by cutting stage j off with chi(a_j q), where chi = 1 on |x| <= 1/2 and chi = 0 on
|x| >= 1 (Lean: NavierStokes.SmoothCutoffs.cutoff), and the scales satisfy 2 a_j <= a_(j+1)
(a field of NavierStokes.SlowBorelBase.AdmissibleScales). The scale choice (5.37) keeps half
of each stage's decay; Lean's normalized interface states the resulting stage bound as
2^(-j) q^(h j - m) for m <= j + 2, and (5.35) bounds the tail.

Toy model, not the paper's coefficients: stage j is c_j q^j with c_j = 2^(j(j-1)), so the
uncut series sum_j (2^(j-1) q)^j diverges for every q > 0. Keeping half of the decay means
c_j q^j <= 2^(-j) q^(j/2) on the support q <= 1/a_j, which needs a_j >= (2^j c_j)^(2/j) = 4^j,
so the recipe, from a_0 = 1, is a_j = max(2 a_(j-1), (2^j c_j)^(2/j)), which is a_j = 4^j. For q < 1/(2 a_J)
the first J stages are uncut and the rest add to at most 2^(-J) q^((J+1)/2). The exponent j
stands in for g_j = 2 j h, which would be too flat to see at h = 1/200.

The script asserts the recipe, the doubling, the stage bound on a fine grid of q and the tail
bound, and prints the stage values at q = 3e-3.

Left: cut stages against q, with a moving marker. Right: the stage values at that q, cut
(coloured) and uncut (grey), against the bound 2^(-j) q^(j/2) at that q.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from matplotlib.animation import FuncAnimation, PillowWriter
from matplotlib.transforms import blended_transform_factory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

J = 12
Q0 = 3e-3


def psi(t):
    t = np.clip(t, 0.0, 1.0)
    with np.errstate(divide="ignore", over="ignore", invalid="ignore"):
        f0 = np.where(t > 0, np.exp(-1.0 / np.where(t > 0, t, 1)), 0.0)
        f1 = np.where(t < 1, np.exp(-1.0 / np.where(t < 1, 1 - t, 1)), 0.0)
    return f0 / (f0 + f1)


def chi(x):
    return 1.0 - psi(2.0 * np.abs(x) - 1.0)


js = np.arange(1, J + 1)
coef = np.array([2.0 ** (j * (j - 1)) for j in js])
scales = []
for j, c in zip(js, coef):
    prev = scales[-1] if scales else 1.0
    scales.append(max(2 * prev, (2.0 ** j * c) ** (2.0 / j)))
scales = np.array(scales)


def cut(j_idx, q):
    return chi(scales[j_idx] * q) * coef[j_idx] * q ** js[j_idx]


def bound(j_idx, q):
    return 2.0 ** (-js[j_idx]) * q ** (js[j_idx] / 2)


def main() -> None:
    fs.setup()
    print("scales a_j:", scales)
    assert np.allclose(scales, 4.0 ** js, rtol=1e-12)
    assert np.all(scales[1:] >= 2 * scales[:-1])

    # The stage bound 2^(-j) q^(j/2), on a fine grid and close to every cutoff edge.
    grid = np.geomspace(1e-9, 1.0, 200001)
    edges = np.concatenate([np.linspace(0.4 / a, 1.0 / a, 2001) for a in scales])
    grid = np.unique(np.concatenate([grid, edges]))
    ratios = [float(np.max(cut(i, grid) / bound(i, grid))) for i in range(J)]
    print("max over q of cut stage j / (2^-j q^(j/2)):", np.round(ratios, 4))
    assert max(ratios) <= 1.0 + 1e-12

    # The tail bound: for q < 1/(2 a_K) the stages after K add to at most 2^(-K) q^((K+1)/2).
    # Only the J stages drawn here are summed, which is the whole sum for q >= 1/a_(J+1).
    for k in range(1, 8):
        qs = grid[(grid < 0.5 / scales[k - 1]) & (grid >= 1.0 / 4.0 ** (J + 1))]
        tail = sum(cut(i, qs) for i in range(k, J))
        assert np.all(tail <= 2.0 ** (-k) * qs ** ((k + 1) / 2) * (1 + 1e-12)), k

    uncut0 = coef * Q0 ** js.astype(float)
    cut0 = np.array([float(cut(i, Q0)) for i in range(J)])
    print("at q = 3e-3, uncut:", [f"{v:.3g}" for v in uncut0])
    print("at q = 3e-3, cut:  ", [f"{v:.3g}" for v in cut0])
    print("at q = 3e-3, bound:", [f"{float(bound(i, Q0)):.3g}" for i in range(J)])
    assert np.all(cut0[js >= 5] == 0.0) and np.all(cut0[js < 5] > 0.0)
    assert abs(uncut0[-1] / 2.9e9 - 1) < 0.01

    qq = np.geomspace(1e-8, 1.0, 1200)
    fig, (ax1, ax2) = fs.figure(4.3, ncols=2)
    cols = [fs.PALETTE[i % len(fs.PALETTE)] for i in range(J)]

    def draw(q0: float) -> None:
        ax1.clear()
        ax2.clear()
        for i in range(J):
            ax1.loglog(qq, np.maximum(cut(i, qq), 1e-300), color=cols[i], lw=1.2)
        ax1.loglog(qq, sum(cut(i, qq) for i in range(J)), color=fs.INK, lw=2.0, ls="--",
                   label="sum of the first 12 cut stages")
        ax1.axvline(q0, color=fs.MUTED, lw=0.8)
        ax1.set_ylim(1e-50, 2)
        ax1.set_xlim(1e-8, 1)
        ax1.set_yticks([1e-50, 1e-40, 1e-30, 1e-20, 1e-10, 1e0])
        ax1.set_xlabel("similarity time $q$")
        ax1.set_ylabel(r"$\chi(a_j q)\, c_j\, q^j$")
        ax1.set_title("Cut stages, $a_j = 4^j$", pad=16)
        top = blended_transform_factory(ax1.transData, ax1.transAxes)
        for i in range(J):
            ax1.text(1.0 / scales[i], 1.01, str(js[i]), transform=top, ha="center", va="bottom",
                     fontsize=8, color=cols[i] if cols[i] != fs.YELLOW else fs.INK)
        ax1.text(1.0e-8, 1.01, "j =", transform=top, ha="left", va="bottom", fontsize=8,
                 color=fs.MUTED)
        ax1.legend(loc="lower right", frameon=True, facecolor="white", edgecolor="none",
                   framealpha=1.0)
        uncut = coef * q0 ** js.astype(float)
        vals = np.array([float(cut(i, q0)) for i in range(J)])
        bnd = np.array([float(bound(i, q0)) for i in range(J)])
        ax2.bar(js - 0.2, np.clip(uncut, 1e-300, 1e12), width=0.4, color=fs.LINE,
                label="uncut $c_j q^j$")
        ax2.bar(js + 0.2, np.maximum(vals, 1e-300), width=0.4, color=cols,
                label="cut (colour of stage $j$)")
        ax2.semilogy(js, bnd, color=fs.VERMILION, ls="--", marker="o", ms=3,
                     label="bound $2^{-j} q^{j/2}$")
        ax2.set_ylim(1e-30, 1e12)
        ax2.set_yticks([1e-30, 1e-20, 1e-10, 1e0, 1e10])
        ax2.set_xticks(js)
        ax2.set_xlabel("stage $j$")
        mant, expo = f"{q0:.1e}".split("e")
        ax2.set_title(rf"Stages at $q = {mant}\times 10^{{{int(expo)}}}$", pad=16)
        ax2.legend(loc="upper center", bbox_to_anchor=(0.5, -0.17), ncol=3, fontsize=8.5)
        fig.tight_layout()

    draw(Q0)
    fs.check_no_dashes(fig)
    fs.save(fig, "ch22-borel.png")
    frames = np.geomspace(0.6, 1.2e-4, 48)
    anim = FuncAnimation(fig, lambda k: draw(frames[k]), frames=len(frames))
    anim.save(fs.ASSETS / "ch22-borel.gif", writer=PillowWriter(fps=8), dpi=85)
    print("gif bytes:", (fs.ASSETS / "ch22-borel.gif").stat().st_size)


if __name__ == "__main__":
    main()
