"""Schematic of the Comparator check configured in ComparatorChallenges/NavierStokes.json and
ComparatorChallenges/Euler.json.

The challenge module (ComparatorChallenges.NavierStokes or ComparatorChallenges.Euler) imports
only Mathlib and states the targets with `sorry`. The solution module
(NavierStokes.Comparator.Solution or Euler.Comparator.Solution) proves theorems of the same names
from the proof development. Comparator builds both inside a landrun sandbox, exports them with
lean4export, checks that each target has the same type in both, that the solution depends only on
the permitted axioms, and replays the solution through Lean's kernel (enable_nanoda is false in
both configurations). Output: content/assets/ch33-comparator-workflow.png.
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402


def main() -> None:
    fs.setup()
    fig = fs.plt.figure(figsize=(fs.WIDTH, 4.3))
    ax = fs.diagram_axes(fig, (0, 18), (0, 8.6))

    # The two inputs.
    fs.box(ax, 0.2, 5.4, 4.6, 2.6,
           "Challenge module\nComparatorChallenges.Euler\n\nimports Mathlib only\ntargets proved by sorry",
           facecolor="#fdf3dc", edgecolor=fs.ORANGE, fontsize=8.6)
    fs.box(ax, 0.2, 0.6, 4.6, 2.6,
           "Solution module\nEuler.Comparator.Solution\n\nimports the proof development\nsame theorem names",
           facecolor="#e3f0f8", edgecolor=fs.BLUE, fontsize=8.6)

    # The sandbox.
    sandbox = fs.box(ax, 5.8, 0.25, 7.2, 8.1, "", facecolor="white", edgecolor=fs.MUTED,
                     linewidth=0.9)
    sandbox.set_linestyle((0, (4, 3)))
    ax.text(9.4, 7.9, "landrun sandbox", ha="center", va="center", fontsize=9, color=fs.MUTED)
    fs.box(ax, 6.4, 5.9, 6.0, 1.3, "lake build, then lean4export\nof both modules",
           fontsize=8.8)
    fs.box(ax, 6.4, 3.7, 6.0, 1.5, "same type for every target\nin theorem_names", fontsize=8.8,
           facecolor="#e6f4ef", edgecolor=fs.GREEN)
    fs.box(ax, 6.4, 2.25, 6.0, 1.0, "axioms within propext, Quot.sound,\nClassical.choice",
           fontsize=8.2, facecolor="#e6f4ef", edgecolor=fs.GREEN)
    fs.box(ax, 6.4, 0.7, 6.0, 1.1, "replay in Lean's kernel", fontsize=8.8, facecolor="#f4e8f0",
           edgecolor=fs.PURPLE)
    fs.arrow(ax, (4.8, 6.7), (6.4, 6.55))
    fs.arrow(ax, (4.8, 2.9), (6.4, 6.1))
    fs.arrow(ax, (9.4, 5.9), (9.4, 5.2))
    fs.arrow(ax, (9.4, 3.7), (9.4, 3.25))
    fs.arrow(ax, (9.4, 2.25), (9.4, 1.8))

    fs.box(ax, 13.9, 3.4, 3.9, 1.9, "accepted:\nthe challenge\nstatements hold", fontsize=9.2,
           weight="bold", facecolor="#e6f4ef", edgecolor=fs.GREEN)
    fs.arrow(ax, (13.0, 4.35), (13.9, 4.35))
    fs.save(fig, "ch33-comparator-workflow.png")


if __name__ == "__main__":
    main()
