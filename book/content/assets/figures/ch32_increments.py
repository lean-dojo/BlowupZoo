"""When the initial increments start to decay in H^m, from the exponents (6.1) and (6.2).

Dividing the bounds (6.1) and (6.2) by x_{j-1} and dropping the o(1) term C_m log P_j / x_{j-1}:
  oscillatory increment:  -b + m/j^2 + m/j^(7/2)   (b = 1/4, see ch31_costs.py),
  mean increment:         -2/j^2 + m/j^(7/2).
Left: these coefficients against the stage j for m = 3, 10 and 100; below zero the H^m norm of
the increment is at most exp(-c x_{j-1}) with c > 0, and the tail is summable.  Right: the
first stage j_m at which each coefficient is negative, against m; it grows like 2 sqrt(m) for
the oscillatory part and like (m/2)^(2/3) for the mean part.  The Lean statements are
Euler.PacketInitial.highIncrement_summable and Euler.PacketInitial.meanIncrement_summable.

Writes ch32-increments.png.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from scipy.optimize import brentq

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

B = 0.25


def osc(j, m):
    return -B + m / j**2 + m / j**3.5


def mean(j, m):
    return -2 / j**2 + m / j**3.5


if __name__ == "__main__":
    fs.setup()
    fig, (ax, bx) = fs.figure(4.6, ncols=2, layout="constrained")
    j = np.geomspace(1, 1e4, 600)
    for m, col in [(3, fs.BLUE), (10, fs.GREEN), (100, fs.VERMILION)]:
        ax.semilogx(j, osc(j, m), color=col, label=f"$m = {m}$")
        ax.semilogx(j, mean(j, m) * j**2, color=col, ls="--")
    ax.axhline(0, color=fs.INK, lw=0.8)
    ax.set_ylim(-2.5, 2)
    ax.set_xlabel("stage $j$")
    ax.set_ylabel(r"coefficient of $x_{j-1}$ in the exponent")
    ax.text(1.3e4, -0.25 + 0.08, r"oscillatory, limit $-1/4$", ha="right", va="bottom", fontsize=9)
    ax.text(1.3e4, -2 + 0.08, r"mean $\times j^2$, limit $-2$", ha="right", va="bottom", fontsize=9)
    ax.legend(fontsize=9.5, loc="upper right", title="solid: oscillatory, dashed: mean",
              title_fontsize=9, frameon=True, framealpha=0.95)
    ax.set_title("sign of the exponents in (6.1), (6.2)", fontsize=11)

    ms = np.geomspace(3, 1e8, 80)
    jo = [brentq(lambda x: osc(x, m), 1, 1e9) for m in ms]
    jm = [brentq(lambda x: mean(x, m), 1, 1e12) for m in ms]
    bx.loglog(ms, jo, color=fs.BLUE, label=r"oscillatory, near $2\sqrt{m}$")
    bx.loglog(ms, jm, color=fs.ORANGE, ls="--", label=r"mean, $(m/2)^{2/3}$")
    bx.set_xlabel("Sobolev order $m$")
    bx.set_ylabel("first decaying stage $j_m$")
    bx.legend(fontsize=9.5, loc="upper left")
    bx.set_title("every fixed $m$ decays eventually", fontsize=11)
    fs.save(fig, "ch32-increments.png")
    print("m=3:", jo[0], jm[0])
