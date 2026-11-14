"""The five Comparator challenges: each challenge module, its solution module and the check between.

Data: the five descriptors ComparatorChallenges/BoussinesqBlowup.json, EulerBlowup.json,
AffineCore.json, NavierStokes.json and Euler.json (challenge_module, solution_module,
theorem_names, permitted_axioms, enable_nanoda), read from the repository at run time, and the
import lines of each challenge and each solution module.
"""

import json
import os
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402


def repo_root() -> Path:
    for cand in (os.environ.get("BOOK_REPO"), fs.REPO):
        if cand and (Path(cand) / "ComparatorChallenges").is_dir():
            return Path(cand)
    raise SystemExit("set BOOK_REPO to the Lean source tree")


REPO = repo_root()
# Part I's three challenges, then Part II's two.
NAMES = ["BoussinesqBlowup", "EulerBlowup", "AffineCore", "NavierStokes", "Euler"]
PROGRAM = ["Alpöge–Buckmaster"] * 3 + ["OpenAI"] * 2
specs = [json.loads((REPO / "ComparatorChallenges" / f"{n}.json").read_text()) for n in NAMES]
axioms = specs[0]["permitted_axioms"]
assert all(s["permitted_axioms"] == axioms and not s["enable_nanoda"] for s in specs)


def imports(module: str) -> list[str]:
    text = (REPO / (module.replace(".", "/") + ".lean")).read_text()
    return re.findall(r"^import\s+(\S+)", text, flags=re.M)


fs.setup()
fig = fs.plt.figure(figsize=(fs.WIDTH, 7.4))
ax = fs.diagram_axes(fig, (0, 30), (0, 24.6))
ax.set_aspect("auto")
row_height = 3.4
for index, (spec, program) in enumerate(zip(specs, PROGRAM)):
    y = 23.4 - (index + 1) * (row_height + 0.45)
    ch_imports = ", ".join(imports(spec["challenge_module"]))
    fs.box(ax, 0.3, y, 8.6, row_height,
           f"challenge\n{spec['challenge_module']}\nimports {ch_imports}",
           facecolor="white", fontsize=7.5)
    names = "\n".join(name.rsplit(".", 1)[-1] for name in spec["theorem_names"])
    fs.box(ax, 10.2, y, 9.6, row_height, f"{program}\n{names}", facecolor=fs.PAPER_2, fontsize=7.5)
    sol = imports(spec["solution_module"])
    shown = sol if len(sol) <= 3 else sol[:2] + [f"and {len(sol) - 2} more"]
    fs.box(ax, 21.1, y, 8.6, row_height,
           f"solution\n{spec['solution_module']}\nimports " + "\n".join(shown),
           facecolor="white", fontsize=7.0)
    fs.arrow(ax, (8.9, y + row_height / 2), (10.2, y + row_height / 2))
    fs.arrow(ax, (21.1, y + row_height / 2), (19.8, y + row_height / 2))
fs.box(ax, 0.3, 0.2, 29.4, 2.6,
       "Comparator, for every theorem named in the middle column: the solution's theorem has exactly the\n"
       "challenge's statement, over the same definitions, its proof uses no axiom outside "
       f"{', '.join(axioms)},\nand the proof is replayed by Lean's kernel (enable_nanoda is off in all five)",
       facecolor=fs.PAPER_2, fontsize=8.5)
ax.text(4.6, 24.0, "statement, Mathlib only", ha="center", va="center", fontsize=9, color=fs.MUTED)
ax.text(15.0, 24.0, "program and theorem names", ha="center", va="center", fontsize=9, color=fs.MUTED)
ax.text(25.4, 24.0, "proof, from the libraries", ha="center", va="center", fontsize=9, color=fs.MUTED)
fs.save(fig, "ch01-comparator.png")
