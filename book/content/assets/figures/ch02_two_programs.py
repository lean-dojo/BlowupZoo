"""The two programs side by side, as three flows of five steps each, labelled by chapter.

Data: the order of the proofs as the chapters lay them out. The Alpöge–Buckmaster column follows
BoussinesqBlowup.gradientBlowupAt_of_windows (chapter 04 draws it in full), with the ring lift of chapters 14 to 16
and the affine core of chapters 17 and 18 below it. The Navier–Stokes column follows the five steps
of chapter 20 (paper Theorem 4.6, Propositions 5.5, 7.5 and 9.5, 9.6 and 9.9, 10.1), ending in
NavierStokesR3.theorem_1_1 and NavierStokes.PeriodicPaper.periodic_corollary. The Euler column
follows the five steps of chapter 28 (paper Sections 3 to 6), ending in
EulerPacketInduction.initialDatum_finite_lifespan. Chapter numbers follow the book plan.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

COLUMNS = [
    ("Alpöge–Buckmaster\nforced Boussinesq, then forced Euler", fs.BLUE, [
        ("odd fields pin the origin,\nbuoyancy is a torque there", "chapter 3"),
        ("one stage: the stirrer steers\na stripe, certified windows", "chapters 5, 6"),
        ("layers stacked into a tower,\na staircase of heights", "chapters 7 to 9"),
        ("the leftover force stays\nsmooth up to T*", "chapter 10"),
        ("readouts and uniqueness\nin a Lipschitz class", "chapters 11, 12"),
    ]),
    ("OpenAI\nforced Navier–Stokes", fs.VERMILION, [
        ("a collapsing vortex column,\nthe leading field", "chapter 21"),
        ("corrections to every order\nleave an annular stress", "chapter 22"),
        ("pulses whose momentum flux\ncancels the stress", "chapters 23 to 25"),
        ("correction cycles summed\nwith shrinking cutoffs", "chapter 26"),
        ("cutoff, smooth force,\nuniqueness: (C) and (D)", "chapter 27"),
    ]),
    ("OpenAI\nEuler, no force", fs.GREEN, [
        ("a wave packet on a smooth\nodd parent flow", "chapter 29"),
        ("an exact Euler solution\nfor each stage", "chapter 29"),
        ("the parent shear amplifies\nthe packet", "chapter 30"),
        ("scales chosen in one order,\nthe stages iterated", "chapter 31"),
        ("the limiting datum has\na finite lifespan", "chapter 32"),
    ]),
]
NOTES = [
    "chapters 14 to 16: the same staircase on a swirling ring in ℝ³\n"
    "chapters 17 and 18: one explicit datum, an exactly affine core",
    "the force is the leftover of an\napproximate construction",
    "every stage is exact, so the error\ncontrol moves into stability",
]

fs.setup()
fig = fs.plt.figure(figsize=(fs.WIDTH, 7.6))
ax = fs.diagram_axes(fig, (0, 30), (0, 26.5))
ax.set_aspect("auto")
W, H, GAP = 8.6, 3.0, 0.95
for index, ((title, colour, steps), note) in enumerate(zip(COLUMNS, NOTES)):
    x = 0.5 + index * 9.85
    ax.text(x + W / 2, 25.4, title, ha="center", va="center", fontsize=9.5, fontweight="bold",
            color=colour, linespacing=1.25)
    for row, (text, chapter) in enumerate(steps):
        y = 20.6 - row * (H + GAP)
        fs.box(ax, x, y, W, H, "", facecolor="white", edgecolor=colour, linewidth=1.5)
        ax.text(x + W / 2, y + H / 2 + 0.35, text, ha="center", va="center", fontsize=8.2,
                linespacing=1.25)
        ax.text(x + W / 2, y + 0.35, chapter, ha="center", va="bottom", fontsize=7.6, color=colour)
        if row:
            fs.arrow(ax, (x + W / 2, y + H + GAP), (x + W / 2, y + H))
    ax.text(x + W / 2, 1.2, note, ha="center", va="center", fontsize=7.6, color=fs.MUTED,
            linespacing=1.3)
fs.save(fig, "ch02-two-programs.png")
