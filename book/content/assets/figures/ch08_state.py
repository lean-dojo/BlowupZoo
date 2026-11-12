"""The tower state as a column of blocks (chapter 08, figure ch08-state).

A schematic whose block sizes are read from the type of the state in
`BoussinesqBlowup.Evolution.Tower`:

    abbrev E (F : Frame) : Type :=
      ℝ × ℝ × ((i : Fin (F.k + 1)) → Analysis.Poly (F.P (i.val + 1)).M × (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2))

* two real numbers, the stirrer angle psi (`ψOf`) and the vorticity amplitude Omega_0 of the base
  layer (`Om0Of`), which is the base layer's vorticity at the origin;
* for each of the k + 1 layers of the frame (tower layers 1 to k + 1), a truncated Taylor
  polynomial `Analysis.Poly M` (the type `Idx M → ℝ`, indexed by pairs (i, j) with i + j <= M, so
  (M + 1)(M + 2) / 2 coefficients; `XtOf`), and two linear maps of the plane, the transport
  Jacobian (`YOf`) and the amplitude propagator (`YROf`), four entries each.

The field `Evolution.Tower.G` gives the equation each block follows (right column of the figure).
The example frame is k = 3 along the fastest escalation schedule, beta = 1/80, 1/80, 1/160,
1/320 for layers 1 to 4 (`SolutionConstruction.Escalation.HalvingRule` and the floor in
`Tower.theoremH`), with M = ceil(1 / beta^2) from `Layer.LayerParams.M`. Bar lengths are
proportional to the base 10 logarithm of the number of coefficients; everything else is schematic.
"""

from __future__ import annotations

import sys
from fractions import Fraction
from math import ceil, log10
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402
from matplotlib.patches import Rectangle  # noqa: E402

BETAS = [Fraction(1, 80), Fraction(1, 80), Fraction(1, 160), Fraction(1, 320)]
Ms = [ceil(1 / b ** 2) for b in BETAS]
DIMS = [(m + 1) * (m + 2) // 2 for m in Ms]
assert Ms == [6400, 6400, 25600, 102400]
assert DIMS[0] == 20489601
TOTAL = 2 + sum(d + 8 for d in DIMS)
print("M:", Ms, "coefficients:", DIMS, "total real dimension:", TOTAL)

fs.setup()
fig = fs.plt.figure(figsize=(fs.WIDTH, 5.0))
ax = fs.diagram_axes(fig, (0, 18), (0.9, 10.8))

x_lab = 3.9
cell = 0.36


def grid2(x, y, colour, name):
    for r in range(2):
        for c in range(2):
            ax.add_patch(Rectangle((x + c * cell, y + (1 - r) * cell), cell, cell, facecolor=colour,
                                   edgecolor=fs.INK, lw=0.8))
    ax.text(x + cell, y + 2 * cell + 0.12, name, ha="center", va="bottom", fontsize=9)


y = 9.5
ax.text(0.1, 10.45, r"the state $Z(t)$ of the frame $k = 3$: four layers, the fourth is the child being built",
        fontsize=10.5, weight="bold", va="center")
for name, eq in [(r"stirrer angle $\psi$", r"$\psi' = \varphi(t, Z(t), J(t))$, a steering law"),
                 (r"base vorticity $\Omega_0$", r"$\Omega_0' = \kappa A_0 \sin\psi$")]:
    ax.add_patch(Rectangle((4.3, y - cell / 2), cell, cell, facecolor=fs.PAPER_2, edgecolor=fs.INK, lw=0.8))
    ax.text(x_lab, y, name, ha="right", va="center", fontsize=9.5)
    ax.text(5.0, y, eq, ha="left", va="center", fontsize=9.5, color=fs.MUTED)
    y -= 0.62

y -= 0.35
y_first = y
x_Y, x_R, x_bar = 4.3, 5.3, 6.5
per_decade = 0.95
for n, (b, m, d) in enumerate(zip(BETAS, Ms, DIMS), start=1):
    grid2(x_Y, y - cell, "#e8f1f8", r"$Y$" if n == 1 else "")
    grid2(x_R, y - cell, "#fdf3dc", r"$\hat Y$" if n == 1 else "")
    length = per_decade * log10(d)
    colour = fs.SKY if n < 4 else fs.ORANGE
    ax.add_patch(Rectangle((x_bar, y - cell), length, 2 * cell, facecolor=colour, alpha=0.35,
                           edgecolor=fs.INK, lw=0.8))
    ax.text(x_bar + 0.15, y, f"{d:,} Taylor coefficients", ha="left", va="center", fontsize=9)
    who = "the child" if n == 4 else ("parent" if n == 3 else "")
    ax.text(x_lab, y + 0.13, f"layer {n}" + (f", {who}" if who else ""), ha="right", va="center", fontsize=9.5)
    ax.text(x_lab, y - 0.25, rf"$\beta = 1/{int(1 / b)}$, $M = {m}$", ha="right", va="center", fontsize=9,
            color=fs.MUTED)
    y -= 1.25

ax.text(x_bar, y_first + cell + 0.12, "phase polynomial of degree M", ha="left", va="bottom",
        fontsize=9)
ax.text(x_bar + per_decade * 7, y + 0.55, r"bar length $\propto \log_{10}$ of the number of coefficients",
        ha="left", va="center", fontsize=8.5, color=fs.MUTED)

eqs = [
    (r"phase: $X' = $ the transport field of $U_{\mathrm{full}}$, truncated at degree $M$", fs.SKY),
    (r"$Y' = \nabla U_{\mathrm{full}}(0)\,Y$, the transport Jacobian at the origin", "#e8f1f8"),
    (r"$(\hat Y)' = \sigma\,\mathrm{ampGen}(a, b)\,\hat Y$, the amplitude propagator", "#fdf3dc"),
]
y0 = 2.35
ax.text(0.1, y0 + 0.5, "each layer n follows, with the velocity of the steering and of layers $0$ to $n-1$:",
        fontsize=9.5, va="center")
for i, (text, colour) in enumerate(eqs):
    ax.add_patch(Rectangle((0.3, y0 - 0.45 * i - 0.14), 0.28, 0.28, facecolor=colour, edgecolor=fs.INK, lw=0.6,
                           alpha=0.6 if colour == fs.SKY else 1))
    ax.text(0.75, y0 - 0.45 * i, text, fontsize=9.5, va="center")
ax.text(17.9, y0 - 0.45 * 2, f"real dimension {TOTAL:,}", ha="right", va="center", fontsize=9.5,
        weight="bold")

print(fs.save(fig, "ch08-state.png"))
