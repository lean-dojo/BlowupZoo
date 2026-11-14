"""Shrinking cutoffs make the correction sum locally finite: NS paper Lemma 5.4, (5.34) and (5.37).

The j-th correction is multiplied by chi(a_j q), where chi is smooth, equal to one on [0, 1/2]
and zero on [1, oo), and the scales satisfy a_{j+1} >= 2 a_j. Here chi is the standard smooth
step built from exp(-1/x), and a_j = 2^j (the proof chooses a_j recursively from the constants
in (5.37); only the doubling matters for the picture). At a point with q >= delta, every stage
with a_j > 1/delta is identically zero, so the sum (5.34) has finitely many nonzero terms there;
when q < 1/(2 a_J) the first J cutoffs all equal one, so near q = 0 the cutoff sum agrees with the
partial sums to any fixed order. Local finiteness is
NavierStokes.SolenoidalDiagonal.eventually_zero_tail; the background sum is NavierStokes.SlowBorelBase.
Top: chi(a_j q) against q for j = 1..14 with the current q marked. Bottom: the value of each
stage's cutoff at the current q. Writes ch20-cutoff-summation.gif and the key frame .png.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from matplotlib.animation import FuncAnimation, PillowWriter

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

J = 14
AJ = 2.0 ** np.arange(1, J + 1)


def _psi(x):
    return np.where(x > 0, np.exp(-1 / np.maximum(x, 1e-300)), 0.0)


def chi(s):
    """Smooth, 1 on [0, 1/2], 0 on [1, oo)."""
    t = (1 - s) / 0.5          # 1 at s = 1/2, 0 at s = 1
    return _psi(t) / (_psi(t) + _psi(1 - t))


def main() -> None:
    fs.setup()
    qs = np.geomspace(1.0, 2e-5, 600)
    QF = np.geomspace(0.9, 3e-5, 56)
    fig, (ax, bx) = fs.plt.subplots(2, 1, figsize=(fs.WIDTH, 5.6),
                                    gridspec_kw={"height_ratios": [1.2, 1.0]})
    fig.subplots_adjust(left=0.09, right=0.98, bottom=0.1, top=0.93, hspace=0.55)
    cols = [fs.PALETTE[j % 6] for j in range(J)]
    for j in range(J):
        ax.semilogx(qs, chi(AJ[j] * qs), color=cols[j], lw=1.2)
    ax.invert_xaxis()
    ax.set_xlabel("$q$ (toward the singularity at the right)")
    ax.set_ylabel(r"$\chi(a_j q)$")
    ax.set_title(r"Cutoffs $\chi(a_j q)$, $a_j = 2^j$ (schematic scales)")
    vline = ax.axvline(QF[0], color=fs.BLACK, lw=1.2)
    bars = bx.bar(np.arange(1, J + 1), np.zeros(J), color=cols)
    bx.set_ylim(0, 1.1); bx.set_xlim(0.4, J + 0.6)
    bx.set_xticks(np.arange(1, J + 1))
    bx.set_xlabel("stage $j$")
    bx.set_ylabel(r"cutoff at current $q$")
    title = bx.set_title("")

    def draw(i):
        q = QF[i]
        vline.set_xdata([q, q])
        vals = chi(AJ * q)
        for b, v in zip(bars, vals):
            b.set_height(v)
        n_on = int(np.sum(vals > 0))
        n_one = int(np.sum(vals >= 1 - 1e-12))
        mant, expo = f"{q:.1e}".split("e")
        head = rf"$q = {mant}\times 10^{{{int(expo)}}}$: "
        if n_on == 0:
            body = "every stage vanishes"
        elif n_on == J:
            body = f"all {J} stages equal to one" if n_one == J else f"all {J} stages nonzero, {n_one} equal to one"
        else:
            body = f"{n_on} stages nonzero, {n_one} equal to one, the other {J - n_on} vanish"
        title.set_text(head + body)
        return []

    anim = FuncAnimation(fig, draw, frames=len(QF), blit=False)
    out = fs.ASSETS / "ch20-cutoff-summation.gif"
    anim.save(out, writer=PillowWriter(fps=10), dpi=100)
    print(out, out.stat().st_size)
    draw(30)
    print("key frame q =", QF[30])
    print(fs.save(fig, "ch20-cutoff-summation.png"))


if __name__ == "__main__":
    main()
