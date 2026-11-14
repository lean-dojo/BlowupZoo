"""Nested stage windows of Section 5.3, drawn by zooming into each target time.

Stage j lives on the parent window [t_{j-1}, S_{j-1}] = [t_{j-1}, t_{j-1} + 2 W_j] with
W_j = 3 x_j x_{j-1} / sqrt(h_{j-1}) from (5.7).  With a = 1 and beta x_{j-1}^2 = 1 the step (5.8)
is t_j - t_{j-1} = x_j x_{j-1} / sqrt(h_{j-1}) = W_j / 3, and (5.9) allows [W_j/6, 2W_j/3].
The next window [t_j, t_j + 2 W_{j+1}] has relative width 2 W_{j+1} / W_j = 10^(-N_j).
Each stage of the animation zooms by 10^(N_j) around t_j until that window fills the view.
The magnifications are computed in logarithms from (5.3) with J = 10^9, x0 = 10^52; the seed
window is S_base = 2 W_J = 6 J^2 x0^(2 - D0/2), which in Lean is
Euler.PacketBaseGuardScales.baseHorizon J X = 6 J^2 X^(-498), and the windows are
EulerPacketInduction.Stage.nextTime and nextHorizon; the step is
Euler.PacketNestedHorizons.stepLength, and (5.9) is Euler.PacketScaleGeometry.activation_time_bounds.

Writes ch31-nested-horizons.gif (60 frames, 15 per stage) and the key frame ch31-nested-horizons.png.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.animation import FuncAnimation, PillowWriter  # noqa: E402

J = 1e9
LN10 = np.log(10)
LNX0 = 52 * LN10
NST = 4
PER = 15


def logs():
    """log10 W_j for stages J..J+NST, from x_j = j^2 x_{j-1} and log h in (5.3)."""
    lnx = [LNX0]                       # ln x_{J-1}
    lnh = [1000 * LNX0]                # ln h_{J-1}
    for n in range(NST + 1):
        j = J + n
        lnh.append(np.exp(lnx[-1]) / j**5)
        lnx.append(2 * np.log(j) + lnx[-1])
    lw = []
    for n in range(NST + 1):           # W_{J+n} = 3 x_{J+n} x_{J+n-1} / sqrt(h_{J+n-1})
        lw.append((np.log(3) + lnx[n + 1] + lnx[n] - lnh[n] / 2) / LN10)
    return np.array(lw), np.array(lnh) / LN10


LW, LH = logs()
N = -(np.log10(2) + LW[1:] - LW[:-1])          # 2 W_{j+1}/W_j = 10^-N_j


def tex_pow(x, digits=4):
    """Mathtext for 10^x, with a huge x written as a mantissa times a power of ten."""
    if abs(x) < 1e5:
        return r"10^{%d}" % round(x)
    m, k = f"{x:.{digits - 1}e}".split("e")
    return r"10^{%s\times 10^{%d}}" % (m, int(k))


def big(pos, e):
    """pos * 10^e, clipped far outside the view."""
    if pos == 0:
        return 0.0
    if e > 4:
        return float(np.sign(pos)) * 1e4
    return pos * 10**e


def draw_stage(ax, n, e, d):
    """Stage J+n at zoom 10^e around t_j, with d = e - N_j; unit = 10^-e W_j, origin t_j."""
    ax.clear()
    Nn = N[n]
    shift = (1 / 3) * max(0.0, 1 + d / 2.5) if d > -2.5 else 0.0
    ax.set_xlim(-0.6 + shift, 1.9 + shift)
    ax.set_ylim(-0.2, 2.4)
    ax.set_yticks([])
    ax.set_xticks([])
    for side in ("left", "bottom"):
        ax.spines[side].set_visible(False)
    ax.grid(False)
    a, b = big(-1 / 3, e), big(5 / 3, e)
    ax.plot([a, b], [1.5, 1.5], color=fs.INK, lw=6, solid_capstyle="butt")
    ax.fill_between([big(-1 / 6, e), big(1 / 3, e)], 1.25, 1.75, color=fs.SKY, alpha=0.35)
    ax.plot([0, 0], [1.2, 1.8], color=fs.VERMILION, lw=2)
    ax.text(0, 1.86, r"$t_j$", color=fs.VERMILION, ha="center", va="bottom", fontsize=11)
    if e == 0:
        ax.text(big(1 / 3, e) + 0.03, 1.02, r"range (5.9): $[W_j/6,\ 2W_j/3]$",
                fontsize=9.5, color=fs.MUTED, va="center")
    ax.text(-0.55 + shift, 2.25,
            r"parent window $[t_{j-1}, S_{j-1}]$, width $2W_j = %s$" % tex_pow(LW[n] + np.log10(2)),
            fontsize=10, va="top")
    w = 2 * 10 ** d if d > -12 else 0.0
    ax.plot([0, max(w, 1e-3)], [0.6, 0.6], color=fs.BLUE, lw=6, solid_capstyle="butt")
    ax.text(-0.55 + shift, 0.15,
            r"next window $[t_j, S_j]$: width $%s \cdot 2W_j$" % tex_pow(-Nn),
            fontsize=10, color=fs.BLUE)
    stage = "J" if n == 0 else f"J+{n}"
    if d < -3 or d == 0:
        lab = tex_pow(e)
    else:
        lab = r"%s \cdot 10^{-%.2f}" % (tex_pow(Nn), -d)
    ax.set_title(r"stage $j = %s$, zoom $%s$ around $t_j$" % (stage, lab), fontsize=11)


def draw_side(bx, n):
    bx.clear()
    idx = np.arange(n + 1)
    bx.semilogy(idx, -LW[: n + 1], "o-", color=fs.BLUE, label=r"$-\log_{10} W_j$")
    bx.semilogy(idx, LH[1 : n + 2], "D-", color=fs.VERMILION, label=r"$\log_{10} h_j$")
    bx.set_xlim(-0.3, NST - 0.7)
    bx.set_ylim(1e3, 1e70)
    bx.set_yticks([10.0**e for e in range(5, 70, 10)])
    bx.set_xticks(range(NST))
    bx.set_xticklabels(["J"] + [f"J+{i}" for i in range(1, NST)])
    bx.set_xlabel("stage j")
    bx.legend(loc="upper left", fontsize=9)
    bx.set_title("widths shrink as shears grow", fontsize=11)


if __name__ == "__main__":
    fs.setup()
    fig = plt.figure(figsize=(fs.WIDTH, 3.6))
    ax = fig.add_axes([0.03, 0.12, 0.58, 0.76])
    bx = fig.add_axes([0.70, 0.16, 0.28, 0.72])
    frames = []
    for n in range(NST):
        # zoom out of the parent (e in [0, 2.5]), pass through the middle decades in three
        # frames, then watch the next window open (e in [N - 2.5, N])
        # frames carry (e, e - N_j) separately: N_j reaches 10^60, beyond float resolution
        es = [(e, e - N[n]) for e in np.linspace(0, 2.5, 5)]
        es += [(e, -np.inf) for e in np.geomspace(10, N[n] / 10, 3)]
        es += [(N[n], d) for d in np.linspace(-2.5, 0, 7)]
        frames += [(n, e, d) for e, d in es]

    def draw(fr):
        n, e, d = fr
        draw_stage(ax, n, e, d)
        draw_side(bx, n)

    anim = FuncAnimation(fig, lambda i: draw(frames[i]), frames=len(frames))
    anim.save(fs.ASSETS / "ch31-nested-horizons.gif", writer=PillowWriter(fps=8), dpi=120)
    # key frame: stage J unzoomed, with the side panel showing all four stages
    draw_stage(ax, 0, 0.0, -N[0])
    draw_side(bx, NST - 1)
    fs.save(fig, "ch31-nested-horizons.png")
    print("log10 W:", LW)
    print("N:", N)
    print("log10 Sbase:", LW[0] + np.log10(2))
