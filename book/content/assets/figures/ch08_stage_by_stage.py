"""The tower state built stage by stage, with the history behind the present growing.

Data: the frames of `BoussinesqBlowup.Evolution.Tower`. During stage k, the interval
`BoussinesqBlowup.Tower.TowerData.I` k = [t k, t (k + 1)], the state lives in
`BoussinesqBlowup.Evolution.Tower.E` of the frame `BoussinesqBlowup.Evolution.Tower.frameOf`
with index k: the stirrer angle psi, the base vorticity Omega_0 and one block per layer 1 to
k + 1, a phase in `Analysis.Poly` M with (M + 1)(M + 2) / 2 coefficients and two linear maps of
the plane, Y and Yhat, four entries each.
Layer m enters at `BoussinesqBlowup.Tower.TowerData.tIn` m = t (m - 1) and is parked at t m
(Omega m (t m) = 0, the second half of the field S1_sign of
`BoussinesqBlowup.Tower.TowerData.StateCore`, which `BoussinesqBlowup.Tower.TowerData.StateRed`
extends).
Before a block's entry, `BoussinesqBlowup.Evolution.Tower.historyOf` holds it at its entry value
(the time argument is max s (tIn m)). After entry the layer that
`BoussinesqBlowup.Evolution.Tower.fieldOf` computes at time t integrates over [tIn m, t], and by
`BoussinesqBlowup.Evolution.Tower.fieldOf_succ` and `BoussinesqBlowup.Evolution.Tower.Ufull` the
child's background is the stirrer plus layers 0 to k.
The degrees M = ceil(1 / beta^2) are `BoussinesqBlowup.Layer.LayerParams.M` along the fastest
escalation schedule beta = 1/80, 1/80, 1/160, 1/320 for layers 1 to 4
(`BoussinesqBlowup.SolutionConstruction.Escalation.HalvingRule` and the floor in
`BoussinesqBlowup.Tower.theoremH`), the same as in ch08_state.py; the child's degree comes from
`BoussinesqBlowup.Evolution.Tower.pNorm`, which needs only its beta. The real dimension of frame k is
2 + the sum over its k + 1 layers of (M + 1)(M + 2) / 2 + 8, which is 5,611,731,238 for k = 3.
The times on the axis are the schematic times of ch08_history.py (the true stage lengths shrink
superexponentially, see ch09-staircase); the counts are exact. No integrator.
Writes ch08-stage-by-stage.gif and a still ch08-stage-by-stage.png of the last frame.
"""

from __future__ import annotations

import io
import sys
from fractions import Fraction
from math import ceil, log10
from pathlib import Path

import numpy as np
from matplotlib.patches import Rectangle
from PIL import Image

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

# Schematic times, copied from ch08_history.py: t 0 .. t 3, the end t 4 of stage 3, manoeuvre starts.
T = [0.0, 4.6, 7.2, 8.75]
T4 = 9.75
MAN = [None, 3.2, 6.1, 8.05]

BETAS = [Fraction(1, 80), Fraction(1, 80), Fraction(1, 160), Fraction(1, 320)]
Ms = [ceil(1 / b ** 2) for b in BETAS]
DIMS = [(m + 1) * (m + 2) // 2 for m in Ms]
TOTALS = [2 + sum(d + 8 for d in DIMS[:k + 1]) for k in range(4)]
assert Ms == [6400, 6400, 25600, 102400]
assert TOTALS[3] == 5_611_731_238
for k in range(4):
    print(f"frame k = {k}: layers 1 to {k + 1}, real dimension {TOTALS[k]:,}")
print("phase coefficients per layer:", [f"{d:,}" for d in DIMS])

ROWS = {0: 4.4, 1: 3.4, 2: 2.4, 3: 1.4, 4: 0.4}


def stage_of(t):
    return max(k for k in range(4) if T[k] <= t)


def role_colour(n, k):
    if n == k + 1:
        return fs.ORANGE
    if n == k:
        return fs.GREEN
    return fs.MUTED if n == 0 else fs.BLUE


def draw(fig, now):
    k = stage_of(now)
    child = k + 1
    ax = fig.add_axes([0.0, 0.0, 0.645, 0.9])
    ax.set_xlim(-4.0, 10.75)
    ax.set_ylim(-1.75, 5.15)
    ax.axis("off")
    for j in range(4):
        right = T[j + 1] if j < 3 else T4
        ax.add_patch(Rectangle((T[j], -0.05), right - T[j], 4.95,
                               facecolor=fs.PAPER_2 if j % 2 == 0 else "#eef4f9", edgecolor="none", zorder=0))
        ax.text((T[j] + right) / 2, 4.92, f"stage {j}" if j < 2 else str(j), ha="center", va="bottom",
                fontsize=9, color=fs.INK if j == k else fs.MUTED, weight="bold" if j == k else "normal")
    # The future is not read: a white veil over everything after now.
    ax.add_patch(Rectangle((now, -0.05), T4 + 0.3 - now, 4.95, facecolor="white", alpha=0.65,
                           edgecolor="none", zorder=1))
    for n in range(child + 1):
        y = ROWS[n]
        col = role_colour(n, k)
        role = "layer 0, the base" if n == 0 else f"layer {n}"
        if n == child:
            role += ", child"
        elif n == k and n >= 1:
            role += ", parent"
        ax.text(-0.25, y, role, ha="right", va="center", fontsize=9.5, zorder=3)
        if n == 0:
            sub = (r"parent, from $\psi$ and $\Omega_0$" if k == 0 else r"from $\psi$ and $\Omega_0$")
            ax.text(-0.25, y - 0.36, sub, ha="right", va="center", fontsize=9, color=fs.MUTED)
        enter = 0.0 if n == 0 else T[n - 1]
        if enter > 0:
            ax.plot([0, enter], [y, y], color=col, lw=1.1, ls=":", zorder=2)
        ax.plot([enter, now], [y, y], color=col, lw=1.2 if n == 0 else 3.2, solid_capstyle="butt", zorder=2)
        if n >= 1:
            ax.plot([enter], [y], marker="|", ms=12, color=col, mew=2, zorder=3)
        if 1 <= n <= 3 and now >= MAN[n]:
            ax.plot([MAN[n]], [y], marker="v", color=fs.INK, ms=5, zorder=3)
        if 1 <= n <= 3 and now >= T[n]:
            ax.plot([T[n]], [y], "o", color=col, ms=6.5, mfc="white", mew=1.6, zorder=3)
    ax.plot([now, now], [-0.05, 4.9], color=fs.VERMILION, lw=1.4, zorder=4)
    ax.text(now, -0.27, "now", ha="center", va="top", fontsize=9.5, color=fs.VERMILION)
    for n in range(child):
        fs.arrow(ax, (now + 0.06, ROWS[n]), (now + 0.38, ROWS[child] + 0.12), color=fs.INK,
                 linewidth=0.7, connection="arc3,rad=-0.2")
    for i, tk in enumerate(T):
        ax.text(tk, -0.78, f"$t_{i}$", ha="center", va="center", fontsize=10)
    ax.text(T4, -0.78, "$t_4$", ha="center", va="center", fontsize=10)

    # A key for the marks, one line at the bottom, each entry placed after the measured previous one.
    renderer = fig.canvas.get_renderer()
    yk, x = -1.45, -3.85
    for mark, text in [("|", "enters"), ("o", "parks"), ("v", "manoeuvre"),
                       (":", "held at entry value"), ("-", "history read")]:
        if mark == ":":
            ax.plot([x, x + 0.45], [yk, yk], color=fs.INK, ls=":", lw=1.1)
        elif mark == "-":
            ax.plot([x, x + 0.45], [yk, yk], color=fs.INK, lw=3.2, solid_capstyle="butt")
        elif mark == "o":
            ax.plot([x + 0.22], [yk], "o", color=fs.INK, mfc="white", mew=1.6, ms=6.5)
        elif mark == "|":
            ax.plot([x + 0.22], [yk], marker="|", color=fs.INK, ms=12, mew=2)
        else:
            ax.plot([x + 0.22], [yk], marker="v", color=fs.INK, ms=5)
        label = ax.text(x + 0.6, yk, text, va="center", fontsize=9)
        box = label.get_window_extent(renderer).transformed(ax.transData.inverted())
        x = box.x1 + 0.45

    if k == 0:
        title = "stage 0: the child, layer 1, is built on the stirrer and the base"
    elif k == 1:
        title = "stage 1: the child, layer 2, is built on the stirrer and layers 0 and 1"
    else:
        title = f"stage {k}: the child, layer {child}, is built on the stirrer and layers 0 to {k}"
    fig.text(0.015, 0.955, title + "; its field reads the whole path up to now", fontsize=10, va="center")

    a2 = fig.add_axes([0.645, 0.0, 0.355, 0.9])
    a2.set_xlim(0, 10)
    a2.set_ylim(-1.75, 5.15)
    a2.axis("off")
    a2.text(0.0, 4.95, f"the state, frame k = {k}", fontsize=10, weight="bold", va="bottom")
    cw, ch = 0.36, 0.2
    for y, name in [(4.55, r"$\psi$"), (4.2, r"$\Omega_0$")]:
        a2.add_patch(Rectangle((2.15, y - ch / 2), cw, ch, facecolor=fs.PAPER_2, edgecolor=fs.INK, lw=0.8))
        a2.text(1.95, y, name, ha="right", va="center", fontsize=9.5)
    a2.text(2.75, 4.375, "one number each", fontsize=9, va="center", color=fs.MUTED)
    per_decade = 0.6
    xb = 3.75
    for n in range(1, child + 1):
        y = ROWS[n]
        col = role_colour(n, k)
        for x0, face in ((2.15 - 0.05, "#e8f1f8"), (2.15 + 2 * cw + 0.05, "#fdf3dc")):
            for r in range(2):
                for c in range(2):
                    a2.add_patch(Rectangle((x0 - 0.05 + c * cw / 1.2, y - ch + r * ch), cw / 1.2, ch,
                                           facecolor=face, edgecolor=fs.INK, lw=0.6))
        if n == 1:
            a2.text(2.1 + cw / 1.2 - 0.05, y + ch + 0.06, "Y", ha="center", va="bottom", fontsize=9)
            a2.text(2.2 + 2 * cw + cw / 1.2 - 0.05, y + ch + 0.06, r"$\hat Y$", ha="center", va="bottom",
                    fontsize=9)
            a2.text(xb, y + ch + 0.06, "phase, log scale bar", ha="left", va="bottom", fontsize=9,
                    color=fs.MUTED)
        a2.add_patch(Rectangle((xb, y - ch), per_decade * log10(DIMS[n - 1]), 2 * ch, facecolor=col,
                               alpha=0.35, edgecolor=fs.INK, lw=0.7))
        a2.text(xb + 0.1, y, f"{DIMS[n - 1]:,}", ha="left", va="center", fontsize=9)
        a2.text(1.95, y, rf"$\beta = 1/{int(1 / BETAS[n - 1])}$", ha="right", va="center", fontsize=9,
                color=fs.MUTED)
    a2.text(0.0, -0.45, f"real dimension {TOTALS[k]:,}", fontsize=10, weight="bold", va="center")
    a2.text(0.0, -0.9, "a new block starts at", fontsize=9, va="center", color=fs.MUTED)
    a2.text(0.0, -1.3, r"$X = \langle\mathrm{seedDir}, x\rangle$ and $Y = \hat Y = I$", fontsize=9,
            va="center", color=fs.MUTED)


def render(now):
    fig = fs.plt.figure(figsize=(fs.WIDTH, 4.8))
    draw(fig, now)
    fs.check_no_dashes(fig)
    return fig


def main():
    fs.setup()
    times = list(np.linspace(0.02, T4, 52))
    # Linger two frames just after each stage boundary, where the frame gains a block.
    for tk in T[1:]:
        j = int(np.searchsorted(times, tk))
        times[j:j] = [tk + 1e-6] * 2
    frames = []
    for now in times:
        fig = render(now)
        buf = io.BytesIO()
        fig.savefig(buf, format="png", dpi=80, facecolor="white")
        fs.plt.close(fig)
        buf.seek(0)
        frames.append(Image.open(buf).convert("RGB").quantize(colors=64, method=Image.MEDIANCUT))
    durations = [100] * (len(frames) - 1) + [1800]
    out = fs.ASSETS / "ch08-stage-by-stage.gif"
    frames[0].save(out, save_all=True, append_images=frames[1:], duration=durations, loop=0,
                   optimize=True)
    print("frames", len(frames), "gif bytes", out.stat().st_size)
    fs.save(render(T4), "ch08-stage-by-stage.png")


if __name__ == "__main__":
    main()
