"""Figure 33.1: the import graph of the fluid_lean package.

Every `.lean` file under BoussinesqBlowup/, EulerBlowup/, AffineCore/ and ComparatorChallenges/ is
a module. The modules under BoussinesqBlowup/Original/ belong to the library
BoussinesqBlowupOriginal, the original planar proof of the Boussinesq theorem, and are left out.
The supporting library Cm24, the modules under BoussinesqBlowup/Analysis/ but the seven modules of
the calculus of families of fields along a path (namespace BoussinesqBlowup.Evolution), is drawn as
a library of its own.
Its imports are the `import` lines of its header, parsed here. A module's import depth is
0 if it imports no module of the package, and otherwise one more than the largest depth among the
package modules it imports. Left: the libraries, each with its number of modules and of import
lines that name a Mathlib module, and an arrow labelled by the number of import lines from one
library into another. Right: the number of modules at each depth in the three proof libraries,
with the certificate modules (BoussinesqBlowup.Num.Cert.*) stacked separately and the three
Solution modules marked.

Data sources: the headers under the four source directories listed above and their root files.
Split build targets are combined by source family; the certificates are counted in BoussinesqBlowup.
This view omits the generic Core library, whose derivative bounds the forced Euler proof also uses.
"""

from __future__ import annotations

import os
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402
from lean_header import header_imports  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402

sys.setrecursionlimit(100000)
REPO = fs.REPO
LIBS = ["BoussinesqBlowup", "EulerBlowup", "AffineCore", "ComparatorChallenges"]

mods: dict[str, Path] = {}


def add(root: Path, base: Path) -> None:
    for dirpath, _, files in os.walk(base):
        for name in files:
            if name.endswith(".lean"):
                path = Path(dirpath) / name
                if fs.is_original(path):
                    continue
                mods[str(path.relative_to(root))[:-5].replace(os.sep, ".")] = path


for lib in LIBS:
    add(REPO, REPO / lib)


imports = {m: header_imports(p) for m, p in mods.items()}


# The calculus of families of fields along a path, in BoussinesqBlowup/Analysis/ but not in Cm24.
FAMILY_CALCULUS = {f"BoussinesqBlowup.Analysis.{n}" for n in (
    "DiffToolkit", "Family", "FamilyN", "LinearComp", "PolyFam", "SiteIntegrals", "TimeIntegral")}


def lib_of(m: str) -> str:
    if m.startswith("BoussinesqBlowup.Analysis.") and m not in FAMILY_CALCULUS:
        return "Cm24"
    return m.split(".")[0]


edges: Counter = Counter()
for m, targets in imports.items():
    for t in targets:
        if t in mods:
            if lib_of(t) != lib_of(m):
                edges[(lib_of(m), lib_of(t))] += 1
        elif lib_of(t) == "Mathlib":
            edges[(lib_of(m), "Mathlib")] += 1

depth: dict[str, int] = {}


def d(m: str) -> int:
    if m not in depth:
        depth[m] = -1
        inner = [d(t) for t in imports[m] if t in mods]
        depth[m] = 1 + max(inner) if inner else 0
    return depth[m]


for m in mods:
    d(m)


def closure(m: str) -> set[str]:
    seen, stack = set(), [m]
    while stack:
        x = stack.pop()
        if x not in seen:
            seen.add(x)
            stack += [t for t in imports[x] if t in mods]
    return seen


solutions = {"BoussinesqBlowup": "BoussinesqBlowup.Solution", "EulerBlowup": "EulerBlowup.Solution",
             "AffineCore": "AffineCore.Solution"}
counts = Counter(lib_of(m) for m in mods)

fig = plt.figure(figsize=(fs.WIDTH, 5.4))
ax = fig.add_axes([0.0, 0.02, 0.44, 0.96])
ax.set_xlim(0, 10)
ax.set_ylim(0, 10.6)
ax.axis("off")
ax.grid(False)

pos = {
    "EulerBlowup": (2.6, 9.4), "AffineCore": (7.5, 9.4), "ComparatorChallenges": (7.5, 2.5),
    "BoussinesqBlowup": (5.0, 5.9), "Cm24": (2.6, 2.5),
}
colours = {"BoussinesqBlowup": fs.SKY, "EulerBlowup": fs.ORANGE, "AffineCore": fs.GREEN,
           "Cm24": fs.YELLOW, "ComparatorChallenges": fs.PURPLE}
W, H = 4.3, 1.55
for name, (x, y) in pos.items():
    k = edges[(name, "Mathlib")]
    label = f"{name}\n{counts[name]} modules\n{k} Mathlib import{'s' if k != 1 else ''}"
    fs.box(ax, x - W / 2, y - H / 2, W, H, label, facecolor=colours[name], fontsize=9)


def draw(a: str, b: str, sa, sb, lab, rad: float = 0.0) -> None:
    if not edges[(a, b)]:
        return
    fs.arrow(ax, sa, sb, color=fs.MUTED, connection=f"arc3,rad={rad}")
    ax.text(lab[0], lab[1], str(edges[(a, b)]), ha="center", va="center", fontsize=10,
            bbox=dict(boxstyle="round,pad=0.15", facecolor="white", edgecolor="none"))


bx0, by0 = pos["BoussinesqBlowup"]
cx0, cy0 = pos["Cm24"]
ex0, ey0 = pos["EulerBlowup"]
ax0, ay0 = pos["AffineCore"]
draw("EulerBlowup", "BoussinesqBlowup", (ex0 + 0.6, ey0 - H / 2), (bx0 - 1.0, by0 + H / 2),
     (ex0 + 1.05, 7.65))
draw("AffineCore", "BoussinesqBlowup", (ax0 - 0.6, ay0 - H / 2), (bx0 + 1.0, by0 + H / 2),
     (ax0 - 1.05, 7.65))
draw("BoussinesqBlowup", "Cm24", (bx0 - 0.6, by0 - H / 2), (cx0 + 0.6, cy0 + H / 2), (3.75, 4.2))
draw("EulerBlowup", "Cm24", (ex0 - W / 2 + 0.3, ey0 - H / 2), (cx0 - W / 2 + 0.3, cy0 + H / 2), (1.45, 5.95), rad=-0.3)
draw("Cm24", "BoussinesqBlowup", (cx0 - 0.4, cy0 + H / 2), (bx0 - 1.7, by0 - H / 2), (2.75, 4.2))
draw("AffineCore", "Cm24", (ax0 + 1.5, ay0 - H / 2), (cx0 + 1.8, cy0 + H / 2), (8.25, 6.0), rad=-0.35)
# The Boussinesq theorem is proved from the affine-core theorem, so BoussinesqBlowup.Outline
# imports AffineCore.
draw("BoussinesqBlowup", "AffineCore", (bx0 + W / 2, by0 + 0.2), (ax0 + 0.9, ay0 - H / 2),
     (8.05, 7.3), rad=0.25)
ax.text(0.1, 0.05, "arrow from A to B: modules of A import modules of B;\n"
        "number: import lines.",
        fontsize=8.5, color=fs.MUTED, va="bottom")
assert set(k for k in edges if k[1] != "Mathlib") == {
    ("EulerBlowup", "BoussinesqBlowup"), ("AffineCore", "BoussinesqBlowup"),
    ("BoussinesqBlowup", "Cm24"), ("EulerBlowup", "Cm24"),
    ("AffineCore", "Cm24"), ("BoussinesqBlowup", "AffineCore")}, edges

maxd = max(depth[m] for m in mods)
xs = list(range(maxd + 1))
rows = [("BoussinesqBlowup", fs.BLUE), ("AffineCore", fs.GREEN), ("EulerBlowup", fs.ORANGE)]
panels = []
for i, (lib, colour) in enumerate(rows):
    bx = fig.add_axes([0.54, 0.69 - i * 0.29, 0.44, 0.22])
    panels.append(bx)
    if lib == "BoussinesqBlowup":
        cert = Counter(depth[m] for m in mods if m.startswith("BoussinesqBlowup.Num.Cert"))
        rest = Counter(depth[m] for m in mods
                       if lib_of(m) == lib and not m.startswith("BoussinesqBlowup.Num.Cert"))
        bx.bar(xs, [rest.get(x, 0) for x in xs], color=colour, width=0.85, label="other modules")
        bx.bar(xs, [cert.get(x, 0) for x in xs], bottom=[rest.get(x, 0) for x in xs],
               color=fs.SKY, width=0.85, label="Num.Cert (certificates)")
        bx.legend(loc="upper left", fontsize=8.5)
    else:
        hist = Counter(depth[m] for m in mods if lib_of(m) == lib)
        bx.bar(xs, [hist.get(x, 0) for x in xs], color=colour, width=0.85)
    sd = depth[solutions[lib]]
    bx.set_ylim(0, bx.get_ylim()[1] * 1.45)
    bx.axvline(sd, color=fs.VERMILION, linestyle=":", linewidth=1.4)
    # To the right of the line and below the legend in the Boussinesq panel, where the bars are low.
    right = lib == "BoussinesqBlowup"
    bx.text(sd + 0.6 if right else sd - 0.6, 0.62 if right else 0.93, f"{lib}.Solution\nat depth {sd}",
            transform=bx.get_xaxis_transform(), ha="left" if right else "right", va="top",
            fontsize=8.5, color=fs.VERMILION)
    bx.set_xlim(-1, maxd + 1)
    bx.set_title(lib, fontsize=10, loc="left")
    bx.grid(axis="x", visible=False)
    if i < len(rows) - 1:
        bx.set_xticklabels([])
panels[-1].set_xlabel("import depth")
panels[1].set_ylabel("modules at that depth")

fs.save(fig, "ch33-imports-alpoge-buckmaster.png")
for lib, sol in solutions.items():
    c = closure(sol)
    print(sol, "depth", depth[sol], "closure", len(c), dict(Counter(lib_of(x) for x in c)),
          "Num.Cert", sum(1 for x in c if x.startswith("BoussinesqBlowup.Num.Cert")))
print(counts)
print(sorted(edges.items()))
