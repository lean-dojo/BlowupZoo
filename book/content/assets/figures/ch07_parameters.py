"""The parameters of one layer as functions of beta (chapter 07, figure ch07-parameters).

Data source: the definitions in `BoussinesqBlowup.Layer.Objects` (namespace `Layer.LayerParams`):

* m0 = floor(1 / (8 beta)) - 10, a natural number, so the subtraction is truncated at 0;
* M = ceil(1 / beta^2);
* N = exp(Lambda / (m0 + beta)), so log N / Lambda = 1 / (m0 + beta);
* the structure field beta_le: beta <= 1/80.

The curves are these formulas evaluated exactly (with fractions) on a grid of beta in
[1/2560, 1/80]; the dots mark the dyadic values 2^(-j) / 80 that the escalation rule produces.
"""

from __future__ import annotations

import sys
from fractions import Fraction
from math import ceil, floor
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402


def m0(beta: Fraction) -> int:
    return max(floor(1 / (8 * beta)) - 10, 0)


def M(beta: Fraction) -> int:
    return ceil(1 / beta ** 2)


def logN_over_Lambda(beta: Fraction) -> float:
    return float(1 / (m0(beta) + beta))


DYADIC = [Fraction(1, 80 * 2 ** j) for j in range(6)]
for b, (m, big) in zip(DYADIC, [(0, 6400), (10, 25600), (30, 102400), (70, 409600), (150, 1638400),
                                 (310, 6553600)]):
    assert m0(b) == m and M(b) == big, (b, m0(b), M(b))
assert logN_over_Lambda(Fraction(1, 80)) == 80.0
for b in DYADIC:
    print(f"beta=1/{1 / b}: m0={m0(b)} M={M(b)} logN/Lambda={logN_over_Lambda(b):.6g}")

# a fine grid in 1/beta, so the jumps of the floor show
inv = np.unique(np.concatenate([np.linspace(80, 2560, 6000), np.arange(80, 2561, 8)]))
betas = [Fraction(1, 1) / Fraction(x).limit_denominator(10 ** 6) for x in inv]
bx = np.array([float(b) for b in betas])

fs.setup()
fig, (ax, az) = fs.figure(3.7, ncols=2)

ax.loglog(bx, [max(m0(b), 0.5) for b in betas], color=fs.BLUE, drawstyle="steps-mid",
          label=r"Taylor order $m_0 = \lfloor 1/(8\beta)\rfloor - 10$")
ax.loglog(bx, [M(b) for b in betas], color=fs.ORANGE, ls="--", label=r"Duhamel count $M = \lceil 1/\beta^2\rceil$")
ax.loglog([float(b) for b in DYADIC[1:]], [m0(b) for b in DYADIC[1:]], "o", color=fs.BLUE)
ax.loglog([float(b) for b in DYADIC], [M(b) for b in DYADIC], "s", color=fs.ORANGE, mfc="white")
ax.annotate(r"$m_0 = 0$ on $(1/88, 1/80]$, drawn at $1/2$", (1 / 88, 0.5), textcoords="offset points",
            xytext=(-12, 0), ha="right", va="center", fontsize=9, color=fs.BLUE)
ax.annotate("M = 6400 at 1/80", (1 / 80, 6400), textcoords="offset points", xytext=(0, -18), ha="right",
            fontsize=9, color=fs.ORANGE)
ax.set_ylim(0.3, 2e7)
ax.set_xlabel(r"$\beta$")
ax.set_ylabel("count")
ax.set_xticks([float(b) for b in DYADIC])
ax.set_xticklabels([f"1/{80 * 2 ** j}" for j in range(6)], rotation=30)
ax.minorticks_off()
ax.legend(loc="upper right")
ax.set_title("Orders fixed by one small number")

az.loglog(bx, [logN_over_Lambda(b) for b in betas], color=fs.GREEN, drawstyle="steps-mid")
az.loglog([float(b) for b in DYADIC], [logN_over_Lambda(b) for b in DYADIC], "o", color=fs.GREEN)
for b in DYADIC[1:4]:
    az.annotate(f"{logN_over_Lambda(b):.4g}", (float(b), logN_over_Lambda(b)), textcoords="offset points",
                xytext=(8, -12), fontsize=9, color=fs.GREEN)
az.annotate("80 at 1/80", (1 / 80, 80), textcoords="offset points", xytext=(-10, -4), ha="right",
            fontsize=9, color=fs.GREEN)
az.set_xlabel(r"$\beta$")
az.set_ylabel(r"$\log N \,/\, \Lambda = 1/(m_0 + \beta)$")
az.set_xticks([float(b) for b in DYADIC])
az.set_xticklabels([f"1/{80 * 2 ** j}" for j in range(6)], rotation=30)
az.minorticks_off()
az.set_title(r"Frequency exponent per unit of growth $\Lambda$")

fig.tight_layout()
print(fs.save(fig, "ch07-parameters.png"))
