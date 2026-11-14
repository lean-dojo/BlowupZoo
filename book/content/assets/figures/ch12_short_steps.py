"""The energy identity from increments: the chain of N short steps and the bound on the defect.

Data: BoussinesqBlowup.SolutionConstruction.uniq_eq_integral_of_sq_increments, as its proof runs.
Its hypothesis bounds the defect of every increment, |y(s2) - y(s1) - integral_s1^s2 phi| <=
C (s2 - s1)^2 for 0 <= s1 <= s2 <= T, a function of the pair (s1, s2) that vanishes to second order
on the diagonal. The proof takes the points a_k = k s / N, writes the defect
D = y(s) - y(0) - integral_0^s phi as the sum of the N increment defects at the pairs
(a_k, a_(k+1)), bounds each by C (s / N)^2 and the sum by C s^2 / N, and concludes with any
N > C s^2 / |D|. In the uniqueness proof the lemma is called by
BoussinesqBlowup.SolutionConstruction.integral_norm_sq_sub_eq_of_inner_increment, the proof of
BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz_auxIncr, with C = 3 G^2. The left panel
draws the pairs in the (s1, s2) plane: each pair is the corner of a square of side h = s / N on the
diagonal, whose area h^2 is its allowance when C = 1. The right panel draws C s^2 / N against N.
The values are C = s = 1 and the fixed defect level 0.02, which is illustrative, since the lemma
proves D = 0. The frames run N from 1 to 200.
Writes ch12-short-steps.gif and a still ch12-short-steps.png of the last frame.
"""

from __future__ import annotations

import io
import sys
from pathlib import Path

import numpy as np
from PIL import Image

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402
from ch12_energy import SOURCE, check_source  # noqa: E402

C = 1.0
S = 1.0
LEVEL = 0.02
NS = ([1, 1, 2, 2, 3, 3, 4, 4] + list(range(5, 17)) + [18, 20, 22, 24, 26, 28, 30, 33, 36, 40, 44, 48,
      50, 52, 56, 60, 64, 72, 80, 90, 100, 112, 125, 140, 160, 180, 200])
FIG_H = 4.2


def check_proof() -> None:
    """The steps drawn are the ones of the Lean proof."""
    text = (SOURCE / "ClassicalWeak.lean").read_text()
    for needle in ("set a : ℕ → ℝ := fun k ↦ (k : ℝ) * s / N",
                   "C * (s / N) ^ 2", "(N : ℝ) * (C * (s / N) ^ 2) = C * s ^ 2 / N",
                   "exists_nat_gt (C * s ^ 2 / |D|)"):
        if needle not in text:
            raise SystemExit(f"not found in ClassicalWeak.lean: {needle!r}")
    text = (SOURCE / "LipschitzSolutions.lean").read_text()
    if "T (3 * G ^ 2)" not in text:
        raise SystemExit("uniq_eq_integral_of_sq_increments is no longer called with C = 3 G^2")


SUP = str.maketrans("-0123456789", "\u207b\u2070\u00b9\u00b2\u00b3\u2074\u2075\u2076\u2077\u2078\u2079")


def num(x: float) -> str:
    """Two significant digits, with a power of ten written out below 1e-3."""
    if x >= 1e-3:
        return f"{x:.3g}"
    e = int(np.floor(np.log10(x)))
    return f"{x / 10 ** e:.2g} × 10" + str(e).translate(SUP)


NN = np.unique(np.round(np.logspace(0, np.log10(NS[-1]), 300)).astype(int))


def draw(fig, N):
    h = S / N
    a = np.arange(N + 1) * h
    ax = fig.add_axes([0.065, 0.13, 0.37, 0.37 * fs.WIDTH / FIG_H])
    ax.plot([0, S], [0, S], color=fs.MUTED, lw=1.0)
    for k in range(N):
        ax.add_patch(fs.plt.Rectangle((a[k], a[k]), h, h, facecolor=fs.ORANGE, alpha=0.35,
                                      edgecolor=fs.ORANGE, lw=0.6 if N <= 64 else 0.0))
    # The chain 0 = a_0, a_1, ..., a_N = s as a staircase: up the left side of each square to the
    # pair (a_k, a_(k+1)), then along its top back to the diagonal.
    ax.plot(np.repeat(a, 2)[:-1], np.repeat(a, 2)[1:], color=fs.INK, lw=1.0)
    ax.plot(a[:-1], a[1:], "o", color=fs.BLUE, ms=max(1.5, 5.5 - 0.9 * np.log2(N)), zorder=5,
            clip_on=False)
    ax.set_xlim(0, S)
    ax.set_ylim(0, S)
    ax.set_aspect("equal")
    ax.grid(False)
    ax.set_xticks([0, 0.5, 1])
    ax.set_yticks([0, 0.5, 1])
    ax.set_xlabel("start of a step, s₁")
    ax.set_ylabel("end of a step, s₂")
    ax.text(0.03, 0.97, "dots: the pairs $(a_k, a_{k+1})$\nsquares: side h, area h² = C h² (C = 1)",
            fontsize=9, color=fs.INK, va="top", transform=ax.transAxes)
    ax.text(0.97, 0.31, f"N = {N},  h = s/N = {h:.3g}", fontsize=10, ha="right", va="bottom",
            transform=ax.transAxes)
    ax.text(0.97, 0.19, f"each step: C h² = {num(C * h * h)}", fontsize=9.5, ha="right", va="bottom",
            color=fs.BLUE, transform=ax.transAxes)
    ax.text(0.97, 0.07, f"all N: C s²/N = {num(C * S * S / N)}", fontsize=9.5, ha="right",
            va="bottom", color=fs.ORANGE, transform=ax.transAxes)
    ax.set_title("the N steps from 0 to s", fontsize=11)

    ax2 = fig.add_axes([0.6, 0.15, 0.38, 0.72])
    m = NN <= N
    ax2.loglog(NN[m], C * S ** 2 / NN[m], color=fs.ORANGE, lw=2.0, label="bound C s²/N on |D|")
    ax2.loglog([N], [C * S ** 2 / N], "o", color=fs.ORANGE, ms=6)
    ax2.axhline(LEVEL, color=fs.VERMILION, lw=1.3, ls=(0, (5, 3)), label="a fixed defect |D| > 0")
    cross = C * S ** 2 / LEVEL
    ax2.axvline(cross, color=fs.MUTED, lw=0.9, ls=(0, (1, 2)))
    ax2.text(cross / 1.08, 0.3, f"N > C s²/|D| = {cross:.0f}", color=fs.MUTED, fontsize=9, ha="right")
    if N > cross:
        ax2.text(0.04, 0.06, "bound below |D|: a contradiction,\nso D = 0", transform=ax2.transAxes,
                 ha="left", fontsize=10, color=fs.INK,
                 bbox=dict(facecolor="white", edgecolor="none", pad=1.0, alpha=0.9))
    ax2.set_xlim(0.85, NS[-1] * 1.15)
    ax2.set_ylim(3e-3, 1.6)
    ax2.set_xlabel("number of equal steps N")
    ax2.set_ylabel("bound on the defect")
    ax2.set_title("|D| ≤ N C h² = C s²/N", fontsize=11)
    ax2.legend(loc="upper right", fontsize=9, frameon=True, facecolor="white", edgecolor="none",
               framealpha=0.95)


def main() -> None:
    check_source()
    check_proof()
    fs.setup()
    print(f"C = {C:g}, s = {S:g}, defect level {LEVEL:g}, N from {NS[0]} to {NS[-1]}")
    for N in (1, 2, 8, 50, 51, 200):
        print(f"N = {N}: h = {S / N:.4g}, C h^2 = {C * (S / N) ** 2:.3g}, C s^2 / N = {C * S * S / N:.4g}")
    print(f"crossing at N = C s^2 / |D| = {C * S * S / LEVEL:.1f}; frames {len(NS)}")
    frames = []
    for N in NS:
        fig = fs.plt.figure(figsize=(fs.WIDTH, FIG_H))
        draw(fig, N)
        fs.check_no_dashes(fig)
        buf = io.BytesIO()
        fig.savefig(buf, format="png", dpi=80, facecolor="white")
        fs.plt.close(fig)
        buf.seek(0)
        frames.append(Image.open(buf).convert("RGB").quantize(colors=64, method=Image.MEDIANCUT))
    durations = [100] * (len(frames) - 1) + [1800]
    out = fs.ASSETS / "ch12-short-steps.gif"
    frames[0].save(out, save_all=True, append_images=frames[1:], duration=durations, loop=0,
                   optimize=True)
    print("gif bytes", out.stat().st_size)
    fig = fs.plt.figure(figsize=(fs.WIDTH, FIG_H))
    draw(fig, NS[-1])
    print(fs.save(fig, "ch12-short-steps.png"))


if __name__ == "__main__":
    main()
