"""Summable costs of Section 5.5: every increment the induction must absorb, stage by stage.

Plotted is minus log10 of each cost, for J = 10^9 and x0 = 10^52 as in ch31_scales.py:
  the pressure and history cost b_j <= exp(-x_{j-1}/8) of (5.15), with the rate b = 1/8 of
    Euler.PacketPressureScale.badCost (a monomial cost with rate 1/8);
  the one-sided Hessian cost delta_j h_j h_{j-1} <= exp(-x_{j-1}/(2 j^3)) of (5.16);
  the frequency remainder k_j^(-1/4) = exp(-x_{j-1}/(4 j^2)) of (3.13) and (3.14);
  the seed cost delta_{J-1} h_{J-1} = x0^-10 (open marker).
Each exponent grows geometrically in j, so each series is dominated by its first term.

Writes ch31-costs.png.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

J = 1e9
LN10 = np.log(10)

if __name__ == "__main__":
    fs.setup()
    fig, ax = fs.figure(3.6)
    n = np.arange(7)
    xprev = [1e52]
    for i in range(6):
        xprev.append((J + i) ** 2 * xprev[-1])
    xprev = np.array(xprev)
    j = J + n
    ax.semilogy(n, xprev / 8 / LN10, "o-", color=fs.BLUE,
                label=r"history and pressure cost $b_j$, (5.15)")
    ax.semilogy(n, xprev / (4 * j**2) / LN10, "s-", color=fs.GREEN,
                label=r"frequency remainder $k_j^{-1/4}$")
    ax.semilogy(n, xprev / (2 * j**3) / LN10, "^-", color=fs.ORANGE,
                label=r"one-sided Hessian cost $\delta_j h_j h_{j-1}$, (5.16)")
    ax.semilogy([-1], [520], "D", mfc="white", color=fs.VERMILION, ms=6,
                label=r"seed cost $x_0^{-10}$")
    ax.set_xticks(range(-1, 7))
    ax.set_xticklabels(["J-1", "J"] + [f"J+{i}" for i in range(1, 7)])
    ax.annotate(r"seed: $-\log_{10} x_0^{-10} = 520$", xy=(-1, 520), xytext=(-0.85, 1e14),
                fontsize=9, color=fs.VERMILION,
                arrowprops=dict(arrowstyle="-", color=fs.VERMILION, lw=0.8))
    ax.set_xlabel("stage j")
    ax.set_ylabel(r"$-\log_{10}$ of the cost")
    ax.set_yticks([10.0**e for e in range(0, 161, 40)])
    ax.set_ylim(1, 1e170)
    ax.legend(loc="upper left", fontsize=9.5)
    fig.tight_layout()
    fs.save(fig, "ch31-costs.png")
    print(xprev[:2] / 8 / LN10, (xprev / (2 * j**3) / LN10)[:2])
