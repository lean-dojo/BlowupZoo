"""The four cases of the incompressible equations, forced or not, with or without viscosity.

The table sorts the equation d_t u + (u . grad) u + grad p = nu Laplace u + f, div u = 0 on R^3 by
viscosity (Euler at nu = 0, Navier–Stokes at nu > 0) and by forcing (a smooth force, or f = 0), and
marks the cases with finite-time blowup from smooth data that the book's Lean proofs establish:
the forced Euler theorem of Alpöge and Buckmaster (ComparatorChallenges/EulerBlowup.lean), the
Navier–Stokes breakdown alternatives (C) and (D) and the unforced Euler singularity of OpenAI
(ComparatorChallenges/NavierStokes.lean and Euler.lean). Each challenge file is checked for its
theorem name below before the table is drawn. The Boussinesq theorems of Part I are planar and
outside this table.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

CHALLENGES = {
    "EulerBlowup.lean": "theorem euler_smooth_force_blowup",
    "NavierStokes.lean": "theorem navier_stokes_breakdown_R3",
    "Euler.lean": "theorem exists_compact_smooth_euler_singularity",
}
for file, statement in CHALLENGES.items():
    path = fs.REPO / "ComparatorChallenges" / file
    if statement not in path.read_text():
        raise SystemExit(f"{path} does not state {statement.split()[-1]}")

CHECK = "✓"
fs.setup()
fig = fs.plt.figure(figsize=(fs.WIDTH, 5.0))
ax = fs.diagram_axes(fig, (0, 30), (0, 16.5))
ax.set_aspect("auto")

ax.text(15, 15.6, r"$\partial_t u+(u\cdot\nabla)u+\nabla p=\nu\,\Delta u+f,\qquad \nabla\cdot u=0$",
        ha="center", va="center", fontsize=14)
ax.text(15, 14.4, f"{CHECK}  finite-time blowup from smooth data on " + r"$\mathbb{R}^3$, proved in Lean",
        ha="center", va="center", fontsize=10.5, color=fs.MUTED)

columns = {"forced": 13.0, "unforced": 23.5}
rows = {"euler": 9.6, "ns": 4.6}
ax.text(columns["forced"], 12.6, "Smooth forcing", ha="center", va="center", fontsize=12, fontweight="bold")
ax.text(columns["unforced"], 12.6, r"No forcing, $f=0$", ha="center", va="center", fontsize=12,
        fontweight="bold")
ax.text(1.0, rows["euler"] + 0.6, "Euler", ha="left", va="center", fontsize=12, fontweight="bold")
ax.text(1.0, rows["euler"] - 0.9, r"$\nu=0$", ha="left", va="center", fontsize=11)
ax.text(1.0, rows["ns"] + 0.6, "Navier–Stokes", ha="left", va="center", fontsize=12, fontweight="bold")
ax.text(1.0, rows["ns"] - 0.9, r"$\nu>0$", ha="left", va="center", fontsize=11)

cells = [
    ("euler", "forced", f"{CHECK}  Alpöge–Buckmaster", "force smooth up to the blowup time", fs.PAPER_2, fs.GREEN),
    ("euler", "unforced", f"{CHECK}  OpenAI", "smooth, compactly supported data", fs.PAPER_2, fs.GREEN),
    ("ns", "forced", f"{CHECK}  OpenAI", "Clay alternatives (C) and (D)", "#fdf0e3", fs.GREEN),
    ("ns", "unforced", "Open", "", fs.PAPER_2, fs.INK),
]
for row, column, head, note, face, colour in cells:
    x, y = columns[column], rows[row]
    fs.box(ax, x - 4.9, y - 2.1, 9.8, 4.2, "", facecolor=face, edgecolor=fs.LINE)
    if note:
        ax.text(x, y + 0.7, head, ha="center", va="center", fontsize=12.5, fontweight="bold", color=colour)
        ax.text(x, y - 0.9, note, ha="center", va="center", fontsize=10.5)
    else:
        ax.text(x, y, head, ha="center", va="center", fontsize=13, fontweight="bold", color=colour)

ax.text(15, 0.9, "Clay's breakdown alternatives allow forcing. Euler is outside the prize problem.",
        ha="center", va="center", fontsize=10.5)
fs.save(fig, "ch00-blowup-table.png")
