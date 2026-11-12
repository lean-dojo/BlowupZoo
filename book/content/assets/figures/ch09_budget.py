"""Where one stage's error budget goes, followed for one error term (chapter 09, figure ch09-budget).

The figure follows the first dressing function eps1 (the drift of the parent's gradient during the
child's manoeuvre) from the PDE to the landing root, for stage k = 1 (the Big box) and
for every later stage (k >= 2, the Small box). Every number is a constant in the Lean source:

* `BoussinesqBlowup.StageStep.Landing.PreCrossing`: `realEps1` (Agrad k (ofSlow k s) / Agrad k
  (manStart (k + 1)) - 1), and `BoussinesqBlowup.StageStep.Landing.Prefix`:
  `reduced_dressed_prefix_aux_eps1`, whose proof bounds the log rate of Agrad times the
  manoeuvre length by B = 0.0013 (k = 1) or 0.0007 (k >= 2) and concludes |eps1| <= 0.0014 or
  7.36e-4. The rate is bounded by the parent's own feed |G| |Omega| / Agrad, the rotation by the
  older layers, and the PDE error 1.84 epsUpTo sigmaFlat (k - 1) (`ManoeuvreFan`).
* `BoussinesqBlowup.ReducedSystem.Dressing.InRealizedBigBox` (0.0015, |Lambda| <= 0.00032, |eta| <= 1e-10)
  and `BoussinesqBlowup.ReducedSystem.Dressing.InRealizedSmallBox` (0.0008, 4e-12, 1e-10), the boxes that
  `Tower.theoremH` puts the realized dressing in.
* `BoussinesqBlowup.fold_mem_box` with cb = 6 (`stretch_bound` gives |C| <= 5.44 on the trajectory and a C1 extension
  with |C| <= 6), which
  needs lbar * 6 + abar <= etabar and returns `InAdditiveBox 0.0015 0.002` or
  `InAdditiveBox 0.0008 0.0002`.
* `BoussinesqBlowup.Num.ODChunk.ok`, whose clause `otOmOK` checks the parameter intervals
  `BoussinesqBlowup.Num.Cert.HB01234.dOmBig` against (0.0015, 0.002) in
  `BoussinesqBlowup.Num.Cert.SubBox0.okB_all` and `BoussinesqBlowup.Num.Cert.SubBox0.dOmSmall` against
  (0.0008, 0.0002) in `BoussinesqBlowup.Num.Cert.SubBox0.okS_all`, and the landing certificate
  families in Num.Cert.
* `BoussinesqBlowup.FlatWindowsDressedBig.signs` and `FlatWindowsDressedSmall.signs2` with the
  cut points `rbZlo`, `rbZhi`, `rsZlo`, `rsZhi` of the first cell (psi0 c0 <= 1/800, which
  `Tower.hii_of_W` gets from the run), and `Tower.theoremH_select`, which takes the first zero.
The cut points are dyadic: 6468109919 / 2^32 = 1.505974..., and so on.
"""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

TWO32 = 2 ** 32
rbZlo, rbZhi = Fraction(6468109919, TWO32), Fraction(6674268347, TWO32)
rsZlo, rsZhi = Fraction(6528239461, TWO32), Fraction(6596958937, TWO32)
for x in (rbZlo, rbZhi, rsZlo, rsZhi):
    assert Fraction(147, 100) <= x <= Fraction(160, 100)

# the fold arithmetic of fold_mem_box
big_eta = Fraction(32, 100000) * 6 + Fraction(1, 10 ** 10)
small_eta = Fraction(4, 10 ** 12) * 6 + Fraction(1, 10 ** 10)
assert big_eta <= Fraction(2, 1000) and small_eta <= Fraction(2, 10000)
# the log budget to the ratio bound, as in the proof: 1 / (1 - B) - 1
assert 1 / (1 - Fraction(13, 10000)) - 1 <= Fraction(14, 10000)
assert 1 / (1 - Fraction(7, 10000)) - 1 <= Fraction(736, 10 ** 6)
print(f"cut points {float(rbZlo):.6f} {float(rbZhi):.6f} {float(rsZlo):.6f} {float(rsZhi):.6f}")
print(f"folded eta: Big {float(big_eta):.3e}, Small {float(small_eta):.3e}")

fs.setup()
fig = fs.plt.figure(figsize=(fs.WIDTH, 5.6))
ax = fs.diagram_axes(fig, (0, 18), (0, 11.2))

ROWS = [
    ("log rate of the parent's gradient,\ntimes the manoeuvre length",
     "B = 0.0013, split between own feed,\nolder layers and PDE error",
     "B = 0.0007, split between own feed,\nolder layers and PDE error"),
    ("drift of the parent's gradient,\nthe dressing term $\\varepsilon_1$",
     "$|\\varepsilon_1| \\leq 0.0014$", "$|\\varepsilon_1| \\leq 7.36\\times 10^{-4}$"),
    ("realized dressing box\n(stated by Theorem H)",
     "$|\\varepsilon_i| \\leq 0.0015$, $|\\Lambda| \\leq 3.2\\times 10^{-4}$,\n$|\\eta| \\leq 10^{-10}$",
     "$|\\varepsilon_i| \\leq 0.0008$, $|\\Lambda| \\leq 4\\times 10^{-12}$,\n$|\\eta| \\leq 10^{-10}$"),
    ("fold $\\Lambda C$ into $\\eta$ using $|C| \\leq 6$\n(fold_mem_box)",
     "$|\\eta| \\leq 6(3.2\\times 10^{-4}) + 10^{-10} \\leq 0.002$",
     "$|\\eta| \\leq 6(4\\times 10^{-12}) + 10^{-10} \\leq 0.0002$"),
    ("interval certificates\nchecked by the kernel",
     "box (0.0015, 0.002)\nfamilies HB01234, HB567",
     "box (0.0008, 0.0002)\nfamilies SB0, HS123, HS45, HS67"),
    ("landing slope signs\n(hii_of_W)",
     f"$r > 0$ for $D \\leq {float(rbZlo):.4f}$\n$r < 0$ at $D = {float(rbZhi):.4f}$",
     f"$r > 0$ for $D \\leq {float(rsZlo):.4f}$\n$r < 0$ at $D = {float(rsZhi):.4f}$"),
]

x_lab, w_lab = 0.1, 5.2
x_big, x_small, w_box = 5.7, 11.9, 5.9
h_box, pitch = 1.12, 1.52
top = 9.5

ax.text(x_big + w_box / 2, top + 1.25, r"stage $k = 1$", ha="center", fontsize=10.5, weight="bold")
ax.text(x_small + w_box / 2, top + 1.25, r"every later stage, $k \geq 2$", ha="center", fontsize=10.5,
        weight="bold")
colours = [fs.PAPER_2, fs.PAPER_2, "#e8f1f8", "#e8f1f8", "#fdf3dc", "#fdf3dc"]
for i, (label, big, small) in enumerate(ROWS):
    y = top - i * pitch
    ax.text(x_lab + w_lab, y + h_box / 2, label, ha="right", va="center", fontsize=9.5, color=fs.MUTED,
            linespacing=1.25)
    fs.box(ax, x_big, y, w_box, h_box, big, facecolor=colours[i], fontsize=9.5)
    fs.box(ax, x_small, y, w_box, h_box, small, facecolor=colours[i], fontsize=9.5)
    if i + 1 < len(ROWS):
        for x in (x_big, x_small):
            fs.arrow(ax, (x + w_box / 2, y), (x + w_box / 2, y - pitch + h_box), color=fs.INK)

y_last = top - len(ROWS) * pitch
fs.box(ax, x_big, y_last, x_small + w_box - x_big, h_box,
       "the landing function changes sign, so its first zero $D_{\\rm land}$ lies in [1.47, 1.60]\n"
       "(theoremH_select), and there the child layer parks",
       facecolor="#e3f3ec", fontsize=10)
ax.text(x_lab + w_lab, y_last + h_box / 2, "first zero", ha="right", va="center", fontsize=9.5,
        color=fs.MUTED)
for x in (x_big, x_small):
    y = top - (len(ROWS) - 1) * pitch
    fs.arrow(ax, (x + w_box / 2, y), (x + w_box / 2, y_last + h_box), color=fs.INK)

print(fs.save(fig, "ch09-budget.png"))
