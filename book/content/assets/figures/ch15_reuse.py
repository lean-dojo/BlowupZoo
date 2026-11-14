"""Figure 15.4: how the ring steps mirror and import the planar steps.

Data, counted here from the Lean source:
* Left panel, number of .lean files per step: every file below its directory <Step>/, searched
  recursively.
  Planar: the steps of BoussinesqBlowup from ReducedSystem to SolutionConstruction. The planar steps
  ReducedSystem and Uniqueness have no ring step.
  Ring: the steps of EulerBlowup with the same names, Layer, TowerData, TowerEstimates, Evolution,
  StageStep, Tower and SolutionConstruction, and the ring steps Geometry, Steering and Ring3D,
  which have no planar twin.
* Right panel, number of `import BoussinesqBlowup.X...` lines, public or not, in the files of each
  ring step, grouped by the first component X after BoussinesqBlowup.
No line counts are used.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402

REPO = fs.REPO
stages = ["ReducedSystem", "Layer", "TowerData", "TowerEstimates", "Evolution", "StageStep", "Tower",
          "Uniqueness", "SolutionConstruction"]
ring_names = [None, "Layer", "TowerData", "TowerEstimates", "Evolution", "StageStep", "Tower", None,
              "SolutionConstruction"]
ring_only = ["Geometry", "Steering", "Ring3D"]
ring_order = ["Geometry", "Steering", "Layer", "TowerData", "TowerEstimates", "Evolution",
              "StageStep", "Tower", "SolutionConstruction", "Ring3D"]


def step_files(base: Path, name: str) -> list[Path]:
    """The files of a step: the files below `name/`."""
    return sorted((base / name).rglob("*.lean")) if (base / name).is_dir() else []


IMPORT = re.compile(r"^(?:public )?(?:meta )?import BoussinesqBlowup\.(\w+)")


planar_trees = {s: step_files(REPO / "BoussinesqBlowup", s) for s in stages}
ring_trees = {r: step_files(REPO / "EulerBlowup", r) for r in ring_order}
planar_files = [len(planar_trees[s]) for s in stages]
ring_files = [len(ring_trees[r]) if r else 0 for r in ring_names]
ring_only_files = [len(ring_trees[r]) for r in ring_only]

imports: dict[str, dict[str, int]] = {}
for r, files in ring_trees.items():
    counts: dict[str, int] = {}
    for f in files:
        for line in f.read_text(encoding="utf-8").splitlines():
            if match := IMPORT.match(line):
                group = match.group(1)
                counts[group] = counts.get(group, 0) + 1
    imports[r] = counts
order = ["CurlInversion", "Frame", "ReducedSystem", "Fan", "Layer", "TowerData", "TowerEstimates",
         "Evolution", "StageStep", "Tower", "Uniqueness", "SolutionConstruction", "Reduced",
         "LandingWindows", "WindowEstimates", "Kit", "Lit", "Analysis", "Hypotheses", "Main"]
present = {c for row in imports.values() for c in row}
cols = [c for c in order if c in present] + sorted(present - set(order))
rows = [r for r in ring_order if imports[r]]
M = np.array([[imports[r].get(c, 0) for c in cols] for r in rows], dtype=float)

fig = plt.figure(figsize=(fs.WIDTH, 4.4))
axL = fig.add_axes([0.06, 0.2, 0.33, 0.72])
axR = fig.add_axes([0.555, 0.2, 0.435, 0.72])

x = np.arange(len(stages))
w = 0.38
xo = len(stages) + 0.35 + np.arange(len(ring_only))
axL.bar(x - w / 2, planar_files, w, color=fs.ORANGE, label="planar step")
axL.bar(x + w / 2, ring_files, w, color=fs.BLUE, label="ring step")
axL.bar(xo, ring_only_files, w, color=fs.GREEN, label="ring step, no planar twin")
axL.set_xticks(list(x) + list(xo))
axL.set_xticklabels([a if b else f"{a} (no ring)" for a, b in zip(stages, ring_names)] + ring_only,
                    rotation=40, ha="right", rotation_mode="anchor", fontsize=8)
axL.set_ylabel("Lean files")
axL.set_ylim(0, 1.4 * max(planar_files + ring_files + ring_only_files))
axL.legend(loc="upper left", fontsize=8)
axL.set_title("steps, planar and ring", fontsize=10)
axL.grid(axis="x", visible=False)

cmap = plt.matplotlib.colors.LinearSegmentedColormap.from_list("reuse", ["#ffffff", fs.BLUE])
axR.imshow(M, cmap=cmap, aspect="auto", vmin=0, vmax=M.max())
for i in range(len(rows)):
    for j in range(len(cols)):
        if M[i, j]:
            axR.text(j, i, f"{int(M[i, j])}", ha="center", va="center", fontsize=8,
                     color="white" if M[i, j] > 10 else fs.INK)
axR.set_xticks(range(len(cols)))
axR.set_xticklabels(cols, rotation=55, ha="right", fontsize=8)
axR.set_yticks(range(len(rows)))
axR.set_yticklabels(rows, fontsize=8.5)
axR.set_title("imports of planar modules, by ring step", fontsize=10)
axR.grid(False)

print(fs.save(fig, "ch15-reuse.png"))
print("planar", dict(zip(stages, planar_files)), "ring", dict(zip(ring_names, ring_files)),
      dict(zip(ring_only, ring_only_files)))
for r in rows:
    print(r, imports[r])
