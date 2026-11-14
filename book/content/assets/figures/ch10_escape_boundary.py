"""The derivative order k rising, and the boundary between escaped layers and the tail moving out.

Data: the fastest schedule that BoussinesqBlowup.SolutionConstruction.Escalation.HalvingRule allows, beta_1 =
beta_2 = 1/80 and a halving at every stage from the third layer on, which meets the floor
2^(-(k - 1)) / 80 of BoussinesqBlowup.Tower.theoremH; the true schedule depends on thresholds chosen
by Classical.choose and can only be slower. The budget of layer m is
BoussinesqBlowup.SolutionConstruction.Escalation.m0 (beta_m) = floor(1 / (8 beta_m)) - 10 in the natural numbers,
and BoussinesqBlowup.SolutionConstruction.Escalation.beta_tendsto_zero says it tends to infinity. For a space order
k with no time derivatives, layer m is controlled when k + 1 <= m0 (beta_m), the condition of
BoussinesqBlowup.SolutionConstruction.designed_residual_rows_aux_smallj, and the first layer from which every layer
is controlled is the n0 of BoussinesqBlowup.SolutionConstruction.designed_residual_rows_zero_aux_escal. A controlled
layer has C^k size at most K N_m^(-1/8), and the bar shows log10 of the bound
exp(-(79/2) 2^(m-1)) on N_m^(-1/8) that log N_m >= 316 2^(m-1)
(BoussinesqBlowup.SolutionConstruction.theta_bounded_logN_aux) gives, leaving out K. The dashed line is
exp(-(79/2) m) of BoussinesqBlowup.SolutionConstruction.designed_residual_rows_aux_tail2, whose sum over any finite
set of layers is at most 2 (BoussinesqBlowup.SolutionConstruction.designed_residual_rows_aux_geom2). An escaped layer
has only the finite bound B_m of BoussinesqBlowup.SolutionConstruction.designed_residual_rows_aux_LBj, which has no
rate and is drawn at full height. The layers below the m_2 of designed_residual_rows_aux_smallj
also escape, but m_2 is not computed and is not drawn; layer 0 always escapes and is not drawn.
The sweep takes 8 orders in each range of k with one n0 (0 to 9, 10 to 29, 30 to 69, 70 to
149, 150 to 309, 310 to 400), both ends included, 48 frames in all.
Writes ch10-escape-boundary.gif and a still ch10-escape-boundary.png of the last frame.
"""

from __future__ import annotations

import io
import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
from PIL import Image

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

LAYERS = list(range(1, 9))
YMIN, YMAX = -430.0, 25.0
LN10 = math.log(10.0)
K_TOP = 2000                                  # top of the order axis, in k + 1


def beta(m: int) -> Fraction:
    """Fastest schedule allowed by HalvingRule: beta_1 = beta_2 = 1/80, then halve each stage."""
    return Fraction(1, 80) if m <= 2 else Fraction(1, 80) / 2 ** (m - 2)


def m0(b: Fraction) -> int:
    return max(math.floor(1 / (8 * b)) - 10, 0)


def n0(k: int) -> int:
    """The first layer from which every layer has k + 1 <= m0."""
    return next(m for m in range(1, 64) if all(k + 1 <= m0(beta(j)) for j in range(m, 64)))


def log10_tail(m: int) -> float:
    return -39.5 * 2 ** (m - 1) / LN10


def log10_geom(m: float) -> float:
    return -39.5 * m / LN10


BUDGET = {m: m0(beta(m)) for m in LAYERS}
assert [BUDGET[m] for m in LAYERS] == [0, 0, 10, 30, 70, 150, 310, 630]
JUMPS = [BUDGET[m] for m in LAYERS if 0 < BUDGET[m] <= 400]  # n0 moves on at k = m0 of a layer
BANDS = list(zip([0] + JUMPS, [j - 1 for j in JUMPS] + [400]))  # orders with one n0 each
ORDERS = [int(k) for a, b in BANDS for k in np.unique(np.round(np.linspace(a, b, 8)))]
assert len(ORDERS) == 48 and ORDERS[0] == 0 and ORDERS[-1] == 400
assert all(len({n0(k) for k in range(a, b + 1)}) == 1 for a, b in BANDS)
for k in (0, 10, 50):
    print(f"k = {k}: n0 = {n0(k)}, escaped layers 1 to {n0(k) - 1}")
print("beta of layers 1 to 8:", ", ".join(str(beta(m)) for m in LAYERS))
print("budgets m0 of layers 1 to 8:", [BUDGET[m] for m in LAYERS])
print("n0 moves on at k =", JUMPS, "; n0 on each band:", [(a, b, n0(a)) for a, b in BANDS])
print("orders swept:", ORDERS)
print("log10 tail bounds:", [f"{log10_tail(m):.1f}" for m in LAYERS])
print("log10 geometric line:", [f"{log10_geom(m):.1f}" for m in LAYERS])


def draw(fig, k: int) -> None:
    first = n0(k)
    al = fig.add_axes([0.085, 0.31, 0.37, 0.59])
    ar = fig.add_axes([0.575, 0.31, 0.405, 0.59])

    # left: the budget of each layer, and the order asked for
    for m in LAYERS:
        top = BUDGET[m]
        escaped = k + 1 > top
        if top >= 1:
            al.bar(m, top - 0.8, bottom=0.8, width=0.7, color=fs.BLUE, alpha=0.30 if escaped else 0.9)
        if escaped:
            al.plot([m], [k + 1], "X", color=fs.VERMILION, ms=8)
        else:
            al.plot([m], [k + 1], "o", color=fs.BLUE, ms=7, mec="white")
    al.axhline(k + 1, color=fs.INK, lw=1.3)
    al.axvline(first - 0.5, color=fs.VERMILION, lw=1.2, ls=(0, (4, 2)))
    al.set_yscale("log")
    al.set_ylim(0.8, K_TOP)
    al.set_xlim(0.4, 8.6)
    al.set_xticks(LAYERS)
    al.set_xticklabels([f"{m}\n{80 * beta(m)}\n{BUDGET[m]}" for m in LAYERS], fontsize=9)
    al.set_xlabel(r"layer m, $80\,\beta_m$ and the budget $m_0$", fontsize=9.5)
    al.set_ylabel(r"budget $m_0(\beta_m)$")
    al.grid(axis="x", visible=False)
    al.set_title(f"Budgets against the order k + 1 = {k + 1}", fontsize=10.5, loc="left")

    # right: the bound on each layer's C^k size at this order
    for m in LAYERS:
        if k + 1 > BUDGET[m]:
            ar.bar(m, YMAX - 5 - YMIN, bottom=YMIN, width=0.7, color="white",
                   edgecolor=fs.VERMILION, hatch="///", linewidth=1.2)
        else:
            v = log10_tail(m)
            if v >= YMIN:
                ar.bar(m, v - YMIN, bottom=YMIN, width=0.7, color=fs.BLUE)
            else:
                ar.annotate("", xy=(m, YMIN + 2), xytext=(m, YMIN + 45),
                            arrowprops=dict(arrowstyle="-|>", color=fs.BLUE, lw=1.4))
                ar.text(m, YMIN + 52, f"{v:.0f}", ha="center", va="bottom", fontsize=9,
                        color=fs.BLUE, rotation=90)
    xs = np.linspace(0.6, 8.4, 200)
    ar.plot(xs, [log10_geom(x) for x in xs], color=fs.ORANGE, ls="--", lw=1.6)
    ar.axvline(first - 0.5, color=fs.VERMILION, lw=1.2, ls=(0, (4, 2)))
    ar.set_xlim(0.4, 8.6)
    ar.set_ylim(YMIN, YMAX)
    ar.set_xticks(LAYERS)
    ar.set_xlabel("layer m")
    ar.set_ylabel(r"$\log_{10}$ of the $C^k$ bound, over K", fontsize=9.5)
    ar.grid(axis="x", visible=False)
    ar.set_title(f"k = {k}: layers 1 to {first - 1} escape, tail from {first}", fontsize=10.5, loc="left")

    from matplotlib.lines import Line2D
    from matplotlib.patches import Patch
    handles = [
        Patch(facecolor="white", edgecolor=fs.VERMILION, hatch="///", label="escaped: finite bound, no rate"),
        Patch(facecolor=fs.BLUE, label="tail: at most K exp(-(79/2) 2^(m-1))"),
        Line2D([0], [0], color=fs.ORANGE, ls="--", label="exp(-(79/2) m), sum at most 2"),
    ]
    fig.legend(handles=handles, loc="lower center", ncol=3, fontsize=9, bbox_to_anchor=(0.5, 0.0))


fs.setup()
images = []
for k in ORDERS:
    fig = fs.plt.figure(figsize=(fs.WIDTH, 4.3))
    draw(fig, k)
    fs.check_no_dashes(fig)
    buf = io.BytesIO()
    fig.savefig(buf, format="png", dpi=80, facecolor="white")
    fs.plt.close(fig)
    buf.seek(0)
    images.append(Image.open(buf).convert("RGB").quantize(colors=48, method=Image.MEDIANCUT))
durations = [100] * (len(images) - 1) + [1800]
out = fs.ASSETS / "ch10-escape-boundary.gif"
images[0].save(out, save_all=True, append_images=images[1:], duration=durations, loop=0, optimize=True)
print("frames", len(images), "gif bytes", out.stat().st_size)
fig = fs.plt.figure(figsize=(fs.WIDTH, 4.3))
draw(fig, ORDERS[-1])
print(fs.save(fig, "ch10-escape-boundary.png"))
