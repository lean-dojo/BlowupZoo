"""The proof of the Boussinesq theorem as a flow of steps, each labelled by its chapter.

Data: the call structure of BoussinesqBlowup.gradientBlowupAt_of_windows (module
BoussinesqBlowup.Outline), read by hand, in the order of its body: Layer.profiles_exist,
Tower.base_exists, TowerEstimates.pde_rows_discharge, the threshold NStar, Tower.towerExists,
SolutionConstruction.exists_velocity_force, designed_pair_solves,
SolutionConstruction.staircase_facts, SolutionConstruction.readout_grad,
SolutionConstruction.theta_bounded, SolutionConstruction.readout_vorticity and
SolutionConstruction.uniqueness_lipschitz. The boxes name these declarations without their
namespaces. Above it, BoussinesqBlowup.Num.Cert.gradientBlowup feeds the certificates through
Num.gradientBlowup_of_certs, theorem01'' and theorem01' into gradientBlowup_of_windows, which
rescales with boussinesq_rescale. The two hypotheses hB and hP of gradientBlowupAt_of_windows are
discharged in theorem01' by Lit.bogovskii_annulus_R2 and Lit.potential_theory_R2. Each box also
names the book chapters that treat its step.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
fig = fs.plt.figure(figsize=(fs.WIDTH, 5.2))
ax = fs.diagram_axes(fig, (0, 36), (0, 20.8))
ax.set_aspect("auto")

W, H = 7.6, 4.6
row1, row2 = 14.6, 5.2
xs = [0.6, 9.6, 18.6, 27.6]
steps1 = [
    ("windows W1 to W11\nfrom kernel-checked\ncertificates", "Num.Cert.gradientBlowup", "chapters 05, 06", fs.YELLOW),
    ("one layer on a\nflat background,\nthen the first stage", "profiles_exist\nbase_exists", "chapters 07, 09", fs.SKY),
    ("the tower of stages\nand the gap law", "towerExists", "chapters 08, 09", fs.SKY),
    ("the residual force\nis smooth up to T*", "exists_velocity_force", "chapter 10", fs.GREEN),
]
steps2 = [
    ("the designed pair\nsolves the forced\nsystem", "designed_pair_solves", "chapter 10", fs.GREEN),
    ("readouts: |∇θ| ≥ A/2,\nθ bounded,\nvorticity unbounded", "readout_grad\nreadout_vorticity", "chapter 11", fs.ORANGE),
    ("unique in the\nLipschitz class", "uniqueness_lipschitz", "chapter 12", fs.PURPLE),
    ("from κ = 10⁵\nto every κ > 0", "boussinesq_rescale", "chapter 03", fs.VERMILION),
]


def step(x, y, text, name, chapter, colour):
    fs.box(ax, x, y, W, H, "", facecolor="white", edgecolor=colour, linewidth=1.6)
    ax.text(x + W / 2, y + H - 0.35, text, ha="center", va="top", fontsize=8.6, linespacing=1.25)
    ax.text(x + W / 2, y + 0.3, name, ha="center", va="bottom", fontsize=7.4, color=fs.MUTED,
            family="monospace", linespacing=1.2)
    ax.text(x + W / 2, y + H + 0.25, chapter, ha="center", va="bottom", fontsize=8, color=colour)


for x, s in zip(xs, steps1):
    step(x, row1, *s)
for x, s in zip(xs, steps2):
    step(x, row2, *s)
for a, b in zip(xs[:-1], xs[1:]):
    fs.arrow(ax, (a + W, row1 + H / 2), (b, row1 + H / 2))
    fs.arrow(ax, (a + W, row2 + H / 2), (b, row2 + H / 2))
# turn from the end of row 1 to the start of row 2
fs.arrow(ax, (xs[3] + W / 2, row1), (xs[0] + W / 2, row2 + H + 1.1),
         connection="arc3,rad=-0.08")
ax.text(18.0, 2.2,
        "gradientBlowupAt_of_windows proves the body at κ = 10⁵ in this order, and "
        "gradientBlowup_of_windows rescales it.\n"
        "The library of chapter 13 supplies the hypotheses hB and hP.",
        ha="center", va="center", fontsize=8.2, color=fs.MUTED, linespacing=1.4)
fs.save(fig, "ch04-proof-map.png")
