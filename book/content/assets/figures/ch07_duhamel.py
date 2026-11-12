"""The Duhamel iteration of one layer, as powers of N (chapter 07, figure ch07-duhamel).

Data sources in the namespace `BoussinesqBlowup.Layer`:

* `envScale`: envScale j = growth * thetaSeed * N^(-2 beta (j - 1)), the size of piece j.
* `SrcBoundAt`: the leftover source `Ftilde j` of piece j has coefficients bounded in C^m by
  C (log N)^C * envScale j * N^(2 beta m) * N^(-3 beta).
* `AmpBound`: growth * thetaSeed <= 2 thetaPark = 2 N^(-1 + beta).
* `cnorm_good_forces_le`: each good force (j <= M) is at most N^(-1/2) in C^m0, and
  the realized final leftover `Ftilde M` is at most N^(-1); with M + 1 good forces the total is at
  most (M + 2) N^(-1/2), the bound in `StageOutput`.
* `LayerParams.m0` and `LayerParams.M`: m0 = floor(1 / (8 beta)) - 10 and M = ceil(1 / beta^2).

The left panel is arithmetic on these bounds, with the constants and log factors dropped. Realizing
a coefficient as g sin(N l X + ...) costs N^m in C^m, so the C^m0 size of the realized leftover
after j pieces has exponent m0 + (-1 + beta) - 2 beta (j - 1) - 3 beta = m0 - 1 - 2 beta j. This is a
reading of the bounds, not a statement proved in the source. The right panel evaluates the proved
force bound (M + 2) N^(-1/2).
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


def exponent(beta: Fraction, j):
    return m0(beta) - 1 - 2 * float(beta) * np.asarray(j, dtype=float)


BETAS = [Fraction(1, 80), Fraction(1, 160), Fraction(1, 320), Fraction(1, 640)]
COLOURS = [fs.BLUE, fs.ORANGE, fs.GREEN, fs.VERMILION]
STYLES = ["-", "--", "-.", ":"]

for b in BETAS:
    cross = Fraction(2 * m0(b) - 1, 4) / b if m0(b) > 0 else 0   # where the exponent reaches -1/2
    print(f"beta=1/{1 / b}: m0={m0(b)} M={M(b)} exponent at M={exponent(b, M(b)):.0f} "
          f"reaches -1/2 after {float(cross):.0f} pieces")

fs.setup()
fig, (ax, az) = fs.figure(3.9, ncols=2, gridspec_kw={"width_ratios": [1.25, 1.0]})

j = np.unique(np.round(np.logspace(0, 7, 1200)))
for b, c, ls in zip(BETAS, COLOURS, STYLES):
    jj = j[j <= M(b)]
    ax.semilogx(jj, exponent(b, jj), color=c, ls=ls,
                label=rf"$\beta = 1/{1 / b}$:  $m_0 = {m0(b)}$,  $M = {M(b)}$")
    ax.plot([M(b)], [-38], marker="v", color=c, ms=7, clip_on=False)
    if m0(b) > 0:
        cross = float(Fraction(2 * m0(b) - 1, 4) / b)
        ax.plot([cross], [-0.5], "o", color=c, ms=5)
ax.axhline(-0.5, color=fs.INK, lw=0.8)
ax.axhline(-1.0, color=fs.INK, lw=0.8, ls="--")
ax.annotate(r"lemma 4.8: $N^{-1/2}$ and $N^{-1}$", (2.5, -0.7), xytext=(1.3, 14), fontsize=9,
            arrowprops=dict(arrowstyle="->", color=fs.INK, lw=0.7))
ax.set_ylim(-38, 118)
ax.set_xlim(1, 1e7)
ax.set_xlabel("number of pieces j (triangles mark j = M)")
ax.set_ylabel(r"exponent of $N$ in the leftover after j pieces")
ax.legend(loc="upper right")
ax.set_title(r"Each piece gains a factor $N^{-2\beta}$")

logN = np.linspace(4, 30, 200)
for b, c, ls in zip(BETAS, COLOURS, STYLES):
    az.plot(logN, np.log10(M(b) + 2) - 0.5 * logN, color=c, ls=ls, label=rf"$\beta = 1/{1 / b}$")
az.axhline(0, color=fs.INK, lw=0.9)
az.set_xlabel(r"$\log_{10} N$")
az.set_ylabel(r"$\log_{10}$ of $(M+2)\,N^{-1/2}$")
az.legend(loc="lower left")
az.set_title("The force bound of one stage")

fig.tight_layout()
print(fs.save(fig, "ch07-duhamel.png"))
