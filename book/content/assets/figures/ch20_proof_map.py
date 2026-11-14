"""The proof of the Navier–Stokes theorem as a flow of steps, each labelled by its chapter.

Data: the five steps of the construction as the paper's sections 3.1 to 3.5 order them (Theorem
4.6, Proposition 5.5, Propositions 7.5 and 9.5, Propositions 9.6 and 9.9, Proposition 10.1 with
Lemmas 10.3 and 10.5), the local Theorem 3.1 they end in (NavierStokes.LocalPaper.local_theorem),
and the declarations that carry it to the challenge: NavierStokesR3.theorem_1_1,
NavierStokes.PeriodicPaper.periodic_corollary, and the two theorems of
NavierStokes.Comparator.Solution. Chapter numbers follow the book plan.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

# The declarations drawn below must exist.
DECLARED = ["theorem local_theorem", "theorem theorem_1_1", "theorem periodic_corollary",
            "theorem navier_stokes_breakdown_R3", "theorem navier_stokes_breakdown_periodic"]
SOURCES = [path.read_text() for path in (fs.REPO / "NavierStokes").rglob("*.lean")]
for needle in DECLARED:
    if not any(needle in text for text in SOURCES):
        raise SystemExit(f"no NavierStokes module declares {needle.split()[-1]}")

fs.setup()
fig = fs.plt.figure(figsize=(fs.WIDTH, 5.2))
ax = fs.diagram_axes(fig, (0, 36), (0, 20.8))
ax.set_aspect("auto")

W, H = 7.6, 4.6
row1, row2 = 14.6, 5.2
xs = [0.6, 9.6, 18.6, 27.6]
steps1 = [
    ("a concentrating\naxisymmetric\nleading field", "paper Theorem 4.6", "chapter 21", fs.SKY),
    ("corrections to every\norder leave an\nannular stress", "paper Proposition 5.5", "chapter 22", fs.SKY),
    ("two families of pulses\nwhose momentum flux\ncancels the stress", "paper Propositions 7.5, 9.5", "chapters 23 to 25", fs.ORANGE),
    ("one correction cycle,\nthen all cycles summed\nwith cutoffs", "paper Propositions 9.6, 9.9", "chapter 26", fs.ORANGE),
]
steps2 = [
    ("the local theorem:\nsmooth residual,\nunbounded speed", "LocalPaper.local_theorem", "chapter 26", fs.GREEN),
    ("cutoff in space and\ntime, residual extended\nto a smooth force", "paper Proposition 10.1", "chapter 27", fs.GREEN),
    ("whole-space blowup\nand uniqueness with\nbounded energy", "NavierStokesR3.theorem_1_1\nperiodic_corollary", "chapter 27", fs.PURPLE),
    ("alternatives (C) and (D)\nin the challenge's\nwords", "navier_stokes_breakdown_R3\nnavier_stokes_breakdown_periodic", "chapter 1", fs.VERMILION),
]


def step(x, y, text, name, chapter, colour):
    fs.box(ax, x, y, W, H, "", facecolor="white", edgecolor=colour, linewidth=1.6)
    ax.text(x + W / 2, y + H - 0.35, text, ha="center", va="top", fontsize=8.6, linespacing=1.25)
    ax.text(x + W / 2, y + 0.3, name, ha="center", va="bottom", fontsize=6.6, color=fs.MUTED,
            family="monospace", linespacing=1.2)
    ax.text(x + W / 2, y + H + 0.25, chapter, ha="center", va="bottom", fontsize=8, color=colour)


for x, s in zip(xs, steps1):
    step(x, row1, *s)
for x, s in zip(xs, steps2):
    step(x, row2, *s)
for a, b in zip(xs[:-1], xs[1:]):
    fs.arrow(ax, (a + W, row1 + H / 2), (b, row1 + H / 2))
    fs.arrow(ax, (a + W, row2 + H / 2), (b, row2 + H / 2))
fs.arrow(ax, (xs[3] + W / 2, row1), (xs[0] + W / 2, row2 + H + 1.1),
         connection="arc3,rad=-0.08")
ax.text(18.0, 2.2,
        "Steps 1 to 4 end in the local theorem. Periodizing the compact construction gives the torus, "
        "and a rescaling reaches every viscosity.",
        ha="center", va="center", fontsize=8.2, color=fs.MUTED)
fs.save(fig, "ch20-proof-map.png")
