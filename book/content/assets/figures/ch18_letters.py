"""Figure 18.1: the letters of the AffineCore proof, their ranges and the values that inhabit them.

Three families of letters, each a Lean structure whose admissible range is a structure of
propositions:

* design letters: the fields of AffineCore.DesignParams, with ranges from DesignParams.Admissible
  (AffineCore/Design/Statement/Schedule.lean) and the design-only clauses of DesignParams.Compatible
  (AffineCore/Design/Statement/LemmaS.lean: Lambda1_ge, sStar_le, zPlus_le), inhabited by designW
  (AffineCore/Design/Proofs/DesignParams/AdmissibleInhabited.lean);
* window letters: the fields of AffineCore.LemmaSWindows, with ranges from LemmaSWindows.Valid
  (AffineCore/Design/Statement/Windows.lean) and the window clauses of DesignParams.Compatible, inhabited by
  windowsW (AffineCore/Design/Proofs/DesignParams/CompatibleInhabited.lean);
* Theorem A letters: the fields of AffineCore.TheoremA.Letters, with ranges from Letters.Valid and
  Letters.Order at eps <= 1/4 (AffineCore/Gauge/Statement/TheoremA/Letters.lean), inhabited by
  lettersForInhabitedWitness (AffineCore/Gauge/Proofs/TheoremA/LettersForInhabited.lean).

Several witness values are defined in Lean through an integral or a supremum and Lean proves only
the bounds the ranges need. Those values are computed here and marked with a dagger:
eta2Mass = integral of smoothTransition(4y - 1) smoothTransition(3 - 4y), which is 1/4 by the
symmetry smoothTransition(u) + smoothTransition(1 - u) = 1, so H2W = 1/eta2Mass + 2 = 6,
sStar = 1/(100 H2W^2) = 1/3600, Lambda1 = 6 H2W = 36, Cphi = 7 H2W = 42;
H1pW = sup |smoothTransition'| on [0, 1] and H2pW = sup |eta2W'| on [1/4, 3/4] = 16 H1pW;
I0 = integral over [0, 1] of 1/((1 + t^2/2)^2 (1 + t)) (Windows.I0); zPlus = cLam Lambda1 H2 sin(sStar);
cQ = max 2 (2 (q0 + 3)^12 zetaHi exp(Ghi - Glo/2) + cLam Lambda1 sStar + 3).
"""

from __future__ import annotations

import math
import sys
from pathlib import Path

import numpy as np
from scipy.integrate import quad

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import Rectangle  # noqa: E402


def glue(x: float) -> float:
    return math.exp(-1.0 / x) if x > 0 else 0.0


def st(x: float) -> float:
    """Real.smoothTransition."""
    a, b = glue(x), glue(1.0 - x)
    return a / (a + b)


def st_deriv_max() -> float:
    xs = np.linspace(1e-4, 1 - 1e-4, 400001)
    a = np.exp(-1.0 / xs)
    b = np.exp(-1.0 / (1.0 - xs))
    s = a / (a + b)
    return float(np.max(np.gradient(s, xs)))


ETA2_MASS = quad(lambda y: st(4 * y - 1) * st(3 - 4 * y), 0, 1, points=[0.25, 0.5, 0.75])[0]
H2 = 1 / ETA2_MASS + 2
SSTAR = 1 / (100 * H2 ** 2)
LAMBDA1 = 6 * H2
CLAM = 3.0
H1P = st_deriv_max()
H2P = (1 / ETA2_MASS) * 4 * H1P
I0 = quad(lambda t: 1 / ((1 + t * t / 2) ** 2 * (1 + t)), 0, 1)[0]
ZPLUS = CLAM * LAMBDA1 * H2 * math.sin(SSTAR)
Q0 = 200
ZETAHI, GHI, GLO = 2.0, 4.0, 0.5
CQ = max(2.0, 2 * (Q0 + 3) ** 12 * ZETAHI * math.exp(GHI - GLO / 2) + CLAM * LAMBDA1 * SSTAR + 3)
CQ_EXP = int(math.floor(math.log10(CQ)))
CQ_MANT = CQ / 10 ** CQ_EXP


def frac(v: float) -> str:
    return f"{v:.0f}" if abs(v - round(v)) < 1e-9 else f"{v:.4g}"


DAG = "†"

design = [
    ("A0", "1 ≤ A0", "1"),
    ("R0", "2 < R0,  supp χ0 ⊂ B(R0)", "4"),
    ("s0", "0 < s0 < 1", "1/2"),
    ("RH", "supp H ⊂ B(RH)", "7"),
    ("Cell", "4 ≤ Cell", "4"),
    ("q0", "200 ≤ q0", "200"),
    ("sStar", "0 < s* < 1,  s* ≤ 1/8", f"1/(100 H2²) = 1/{round(1 / SSTAR)} {DAG}"),
    ("H2", "|η2| ≤ H2,  1 ≤ H2", f"1/∫η2raw + 2 = {frac(H2)} {DAG}"),
    ("H1p", "|η′| ≤ H1p", f"sup |η′| = {frac(H1P)} {DAG}"),
    ("H2p", "|η2′| ≤ H2p", f"sup |η2′| = {frac(H2P)} {DAG}"),
    ("cLam", "0 < cLam", "3"),
    ("Lambda1", "0 < Λ1,  2 cLam H2 ≤ Λ1", f"6 H2 = {frac(LAMBDA1)} {DAG}"),
    ("zPlus", "derived: zPlus = cLam Λ1 H2 sin s* ≤ 1/4", f"{ZPLUS:.3f} {DAG}"),
    ("F", "smooth, odd, 2π periodic, F(s) = s for |s| ≤ s0", "FW, equal to s for |s| ≤ arccos(3/4)"),
    ("eta", "smooth, monotone, 0 for t ≤ 0, 1 for t ≥ 1", "smoothTransition"),
    ("eta2", "smooth, ≥ 0, support in (0, 1), integral 1", "η2raw / ∫η2raw"),
]

theorem_a = [
    ("cUnit", "1 + 2ε ≤ cUnit,  1 ≤ (1 − ε) cUnit", "2"),
    ("cCross", "4 ≤ cCross,  3 − ε ≤ (1 − ε) cCross cUnit", "4"),
    ("cQ", "2 ≤ cQ, and cQ at least a sum given below", f"max(2, that sum) = {CQ_MANT:.2f}e{CQ_EXP} {DAG}"),
    ("cTheta0", "0 < cTheta0", "1"),
    ("cDbelow", "0 < cDbelow", "1"),
    ("cZetaDer", "0 < cZetaDer", "1"),
]

windows = [
    ("vbar", "3/2 < v̄ < cLam", "9/4"),
    ("cv", "max(v̄, cLam − 1/2) < cv", "3"),
    ("cW", "0 < cW < 1/3", "1/4"),
    ("CW", "1 + v̄ < CW", "5"),
    ("CWall", "1 + cLam < CWall", "5"),
    ("zetaLo", "0 < ζlo < 1", "3/4"),
    ("zetaHi", "3/2 < ζhi", "2"),
    ("zeta2Lo", "0 < ζ2lo < ζlo,  ζ2lo < 15/16", "3/8"),
    ("cvth", "0 < cvth < 2/3", "1/2"),
    ("Cvth", "1 < Cvth", "2"),
    ("Cphi", "cLam H2 < Cphi", f"7 H2 = {frac(7 * H2)} {DAG}"),
    ("CS", "1 < CS", "2"),
    ("Glo", f"Glo < 1 + I0,  I0 = {I0:.3f} {DAG}", "1/2"),
    ("Ghi", "1 + v̄ < Ghi", "4"),
    ("GallLo", "GallLo < 1", "1/2"),
    ("GallHi", "Ghi ≤ GallHi", "4"),
    ("cA", "0 < cA < 1", "1/2"),
    ("Ctl", "0 < Ctl", "1"),
    ("Cst", "4 + cLam + 1/Λ1 < Cst", "9"),
    ("Ch", "s* < Ch", "1"),
    ("COmHat", "max(cv, 4 cLam) < COmHat", "13"),
    ("CTheta", "(1 + COmHat) e^Ghi < CTheta", "15 e⁴"),
]

ROW = 0.25          # inches
FONT = 9.5


def table(ax, x0, widths, y0, title, rows, tight=(), header=True):
    """Draw a titled three-column table from (x0, y0) downwards (inches); return the y below it."""
    total = sum(widths)
    y = y0
    if title:
        ax.text(x0, y, title, ha="left", va="bottom", fontsize=10.5, fontweight="bold",
                color=fs.INK)
        y -= 0.08
    xs = [x0, x0 + widths[0], x0 + widths[0] + widths[1]]
    if header:
        for x, h in zip(xs, ("letter", "range in Lean", "witness")):
            ax.text(x + 0.05, y - ROW / 2, h, ha="left", va="center", fontsize=FONT,
                    color=fs.MUTED, style="italic")
        y -= ROW
        ax.plot([x0, x0 + total], [y, y], color=fs.INK, lw=0.8)
    for i, (name, rng, val) in enumerate(rows):
        if name in tight:
            ax.add_patch(Rectangle((x0, y - ROW), total, ROW, facecolor=fs.ORANGE, alpha=0.28,
                                   edgecolor="none"))
        elif i % 2 == 1:
            ax.add_patch(Rectangle((x0, y - ROW), total, ROW, facecolor=fs.PAPER_2,
                                   edgecolor="none"))
        ax.text(xs[0] + 0.05, y - ROW / 2, name, ha="left", va="center", fontsize=FONT,
                family="DejaVu Sans Mono")
        ax.text(xs[1] + 0.05, y - ROW / 2, rng, ha="left", va="center", fontsize=FONT)
        ax.text(xs[2] + 0.05, y - ROW / 2, val, ha="left", va="center", fontsize=FONT)
        y -= ROW
    ax.plot([x0, x0 + total], [y, y], color=fs.LINE, lw=0.8)
    return y


HEIGHT = 12.1
fig = plt.figure(figsize=(fs.WIDTH, HEIGHT))
ax = fig.add_axes([0, 0, 1, 1])
ax.set_xlim(0, fs.WIDTH)
ax.set_ylim(0, HEIGHT)
ax.axis("off")
ax.grid(False)

top = HEIGHT - 0.3
y = table(ax, 0.05, (1.05, 4.6, 3.3), top,
          "Design letters: DesignParams.Admissible and Compatible, witness designW", design,
          tight=("Lambda1",))
half = len(windows) // 2 + len(windows) % 2
y2 = y - 0.45
ya = table(ax, 0.05, (0.85, 2.55, 1.05), y2,
           "Window letters: LemmaSWindows.Valid and Compatible, witness windowsW",
           windows[:half])
yb = table(ax, 4.6, (0.85, 2.55, 0.95), y2 - 0.08, "", windows[half:])
y = min(ya, yb) - 0.45
y = table(ax, 0.05, (2.3, 4.6, 2.05), y, "Theorem A letters: Letters.Valid and Letters.Order for 0 \u2264 \u03b5 \u2264 1/4",
          theorem_a)

notes = [
    f"{DAG} defined in Lean through an integral or a supremum. Lean proves only the bounds the ranges",
    f"   need, and the value is computed here: \u222b\u03b72raw = {ETA2_MASS:.4f}, where "
    "\u03b72raw(y) = st(4y \u2212 1) st(3 \u2212 4y), st = smoothTransition.",
    "Shaded: one of the ranges met with equality, 2 cLam H2 = 2 \u00b7 3 \u00b7 6 = 36 = \u039b1.",
    "cQ must be at least 2 (q0 + 3)\u00b9\u00b2 \u03b6hi e^(Ghi \u2212 Glo/2) + cLam \u039b1 s* + 3, "
    "here 2 \u00b7 203\u00b9\u00b2 \u00b7 2 \u00b7 e^3.75 + 3.03.",
    "No Compatible clause mentions A0, R0, H, RH or \u03c70, so one set of windows serves every datum.",
]
y -= 0.2
for line in notes:
    ax.text(0.05, y, line, ha="left", va="top", fontsize=FONT, color=fs.MUTED)
    y -= 0.24

fs.save(fig, "ch18-letters.png")
print(f"eta2Mass={ETA2_MASS:.6f} H2={H2:.6f} H1p={H1P:.6f} H2p={H2P:.6f} I0={I0:.6f} "
      f"zPlus={ZPLUS:.6f} cQ={CQ:.4e} bottom={y:.2f}")
