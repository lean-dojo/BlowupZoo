"""Figure 10.1: finitely many escaped layers plus a geometric tail, for three derivative orders.

For a spatial derivative order k (no time derivatives), layer m of the designed residual force is
controlled at a rate only when k + 1 <= m0(beta_m) and m is at least the layer m_2 of
designed_residual_rows_aux_smallj. In that case its C^k size is at most K * N_m^(-1/8) after its
birth (designed_residual_rows_aux_smallj with j = 0), and the proof bounds N_m^(-1/8) by
exp(-79/2)^m (designed_residual_rows_aux_tail2), using log N_m >= 316 * 2^(m-1)
(theta_bounded_logN_aux). The layers with k + 1 > m0(beta_m) escape: each has a finite bound B_m
on its C^k size over [0, T*) (designed_residual_rows_aux_LBj), with no rate. The layers below m_2
escape too, but m_2 is not computable and the figure does not draw it.

Data sources, all in BoussinesqBlowup:
* TowerData/Escalation.lean: m0 beta = floor(1 / (8 beta)) - 10, and HalvingRule: beta_1 = beta_2 = 1/80,
  and beta_(n+2) is beta_(n+1) or beta_(n+1)/2. The figure uses the fastest schedule the rule
  allows (a halving at every stage from the third layer on). The true schedule depends on the
  thresholds NStar, which are chosen noncomputably, so it can only be slower.
* SolutionConstruction/ForceSum.lean: theta_bounded_logN_aux, log N_m >= 316 * 2^(m-1) for m >= 1.
* SolutionConstruction/TimeRegularity/DesignedResidual.lean: designed_residual_rows_aux_smallj (K * N^(-1/8) when
  k + 1 <= m0), designed_residual_rows_aux_tail2 (N_m^(-1/8) <= exp(-79/2)^m) and
  designed_residual_rows_aux_geom2 (the sum of exp(-79/2)^m over any finite set is at most 2).
Bars show log10 of the bound exp(-(79/2) * 2^(m-1)) on N_m^(-1/8) for a tail layer, leaving out
the constant K.
"""

from __future__ import annotations

import math
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402

LAYERS = list(range(1, 8))
ORDERS = [0, 10, 50]
YMIN, YMAX = -430.0, 25.0
LN10 = math.log(10.0)


def beta(m: int) -> Fraction:
    """Fastest schedule allowed by HalvingRule: beta_1 = beta_2 = 1/80, then halve each stage."""
    if m <= 2:
        return Fraction(1, 80)
    return Fraction(1, 80) / 2 ** (m - 2)


def m0(b: Fraction) -> int:
    return max(math.floor(1 / (8 * b)) - 10, 0)


def log10_tail(m: int) -> float:
    """log10 of exp(-(1/8) * 316 * 2^(m-1)) = -(79/2) * 2^(m-1) / ln 10."""
    return -39.5 * 2 ** (m - 1) / LN10


def log10_geom(m: float) -> float:
    return -39.5 * m / LN10


def main() -> None:
    fig, axes = plt.subplots(1, 3, figsize=(fs.WIDTH, 4.2), sharey=True)
    for ax, k in zip(axes, ORDERS):
        xs = [m for m in LAYERS]
        for m in xs:
            mm = m0(beta(m))
            if k + 1 > mm:
                ax.bar(m, YMAX - 5 - YMIN, bottom=YMIN, width=0.7, color="white",
                       edgecolor=fs.VERMILION, hatch="///", linewidth=1.2)
            else:
                v = log10_tail(m)
                if v >= YMIN:
                    ax.bar(m, v - YMIN, bottom=YMIN, width=0.7, color=fs.BLUE)
                else:
                    ax.annotate("", xy=(m, YMIN + 2), xytext=(m, YMIN + 45),
                                arrowprops=dict(arrowstyle="-|>", color=fs.BLUE, lw=1.4))
                    ax.text(m, YMIN + 52, f"{v:.0f}", ha="center", va="bottom", fontsize=8,
                            color=fs.BLUE, rotation=90)
        grid = [0.6 + 0.02 * i for i in range(int((7.4 - 0.6) / 0.02) + 1)]
        ax.plot(grid, [log10_geom(x) for x in grid], color=fs.ORANGE, ls="--", lw=1.6)
        ax.set_xlim(0.4, 7.6)
        ax.set_ylim(YMIN, YMAX)
        ax.set_xticks(LAYERS)
        ax.set_xticklabels([f"{m}\n{m0(beta(m))}" for m in LAYERS])
        ax.set_xlabel("layer m, with its m0 below")
        escaped = [m for m in LAYERS if k + 1 > m0(beta(m))]
        ax.set_title(f"k = {k}: layers {escaped[0]} to {escaped[-1]} escape")
        ax.grid(axis="x", visible=False)
    axes[0].set_ylabel("log10 of the bound on the C^k size, over K")
    from matplotlib.patches import Patch
    from matplotlib.lines import Line2D
    handles = [
        Patch(facecolor="white", edgecolor=fs.VERMILION, hatch="///",
              label="escaped: finite bound, no rate"),
        Patch(facecolor=fs.BLUE, label="tail: at most K exp(-(79/2) 2^(m-1))"),
        Line2D([0], [0], color=fs.ORANGE, ls="--", label="geometric line exp(-(79/2) m), sum at most 2"),
    ]
    fig.legend(handles=handles, loc="lower center", ncol=3, bbox_to_anchor=(0.5, -0.06))
    fig.tight_layout(rect=(0, 0.05, 1, 1))
    print(fs.save(fig, "ch10-finite-plus-tail.png"))


if __name__ == "__main__":
    main()
