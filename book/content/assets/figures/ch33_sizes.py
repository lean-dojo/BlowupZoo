"""Figure 33.3: how many modules each part of the package holds.

One bar per directory of the Alpöge–Buckmaster libraries and ComparatorChallenges, split into its
subtrees, each measured by its number of modules (Lean files), counted here. The bar of
BoussinesqBlowup/ counts the certificate library BoussinesqBlowupCertificates with the library
BoussinesqBlowup, without BoussinesqBlowup/Original/. That directory is the library
BoussinesqBlowupOriginal, the original planar proof of the Boussinesq theorem, and has a bar of its
own with the same split. The certificate modules
BoussinesqBlowup/Num/Cert/ are kept apart from the checker that reads them (the other files of
BoussinesqBlowup/Num/). The directories of the nine other steps of the Boussinesq proof,
ReducedSystem to SolutionConstruction, are grouped, as are the background directories
CurlInversion, Fan, Frame and Hypotheses. Analysis is the supporting library Cm24 with the
calculus of families of fields along a path. In EulerBlowup, the step directories Geometry to
SolutionConstruction are grouped and the lift Ring3D is drawn apart. In AffineCore, each of the six
step directories, Design/ to Assembly/, is counted without the root module beside it, and
"Framework: background" is Framework/. "top level" is the files directly inside the library
directory (Main, Outline, Solution and so on), in AffineCore also the three files of Statement/
and Proofs/.

Data sources: the file tree of the repository (BoussinesqBlowup/, EulerBlowup/, AffineCore/ and
ComparatorChallenges/).
"""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402

REPO = fs.REPO


def n(rel: str) -> int:
    """The modules below the directory `rel`. The Original libraries are counted only when `rel`
    is inside one."""
    inside = fs.ORIGINAL in Path(rel).parts
    return sum(1 for path in (REPO / rel).rglob("*.lean") if inside or not fs.is_original(path))


def top(lib: str) -> int:
    return len(list((REPO / lib).glob("*.lean")))


B = "BoussinesqBlowup"
BO = f"{B}/{fs.ORIGINAL}"
STEPS = ("ReducedSystem", "Layer", "TowerData", "TowerEstimates", "Evolution", "StageStep",
         "Tower", "Uniqueness", "SolutionConstruction")
BACKGROUND = ("CurlInversion", "Fan", "Frame", "Hypotheses")


def planar(root: str) -> list:
    """The split of the planar library in the directory `root` by its subtrees."""
    return [
        ("Num.Cert: certificates", n(f"{root}/Num/Cert"), fs.SKY),
        ("Num: checker", n(f"{root}/Num") - n(f"{root}/Num/Cert"), fs.BLUE),
        ("other steps", sum(n(f"{root}/{d}") for d in STEPS), fs.GREEN),
        ("background", sum(n(f"{root}/{d}") for d in BACKGROUND), fs.YELLOW),
        ("Lit", n(f"{root}/Lit"), fs.ORANGE),
        ("Kit", n(f"{root}/Kit"), fs.PURPLE),
        ("Analysis", n(f"{root}/Analysis"), fs.VERMILION),
        ("top level", top(root), fs.PAPER_2),
    ]


bous = planar(B)
original = planar(BO)
E = "EulerBlowup"
# The step directories of EulerBlowup from Geometry to SolutionConstruction; the lift Ring3D is
# drawn apart.
E_STEPS = ("Geometry", "Steering", "Layer", "TowerData", "TowerEstimates", "Evolution", "StageStep",
           "Tower", "SolutionConstruction")
euler = [
    ("steps", sum(n(f"{E}/{d}") for d in E_STEPS), fs.ORANGE),
    ("Ring3D", n(f"{E}/Ring3D"), fs.VERMILION),
    ("Num", n(f"{E}/Num"), fs.PURPLE),
    ("top level", top(E), fs.PAPER_2),
]
A = "AffineCore"
affine = [
    ("Design", n(f"{A}/Design"), fs.ORANGE),
    ("Skeleton", n(f"{A}/Skeleton"), fs.GREEN),
    ("Gauge", n(f"{A}/Gauge"), fs.YELLOW),
    ("Cascade", n(f"{A}/Cascade"), fs.SKY),
    ("Interface", n(f"{A}/Interface"), fs.VERMILION),
    ("Assembly", n(f"{A}/Assembly"), fs.BLUE),
    ("Framework: background", n(f"{A}/Framework"), fs.PURPLE),
    ("top level", top(A) + n(f"{A}/Statement") + n(f"{A}/Proofs"), fs.PAPER_2),
]
chall = [("challenges", n("ComparatorChallenges"), fs.PURPLE)]

# the split must account for every module of each library
for lib, parts in ((B, bous), (BO, original), (E, euler), (A, affine)):
    assert sum(p[1] for p in parts) == n(lib), (lib, sum(p[1] for p in parts), n(lib))

rows = [(B, bous), (BO, original), (A, affine), (E, euler), ("ComparatorChallenges", chall)]

fig, ax = plt.subplots(figsize=(fs.WIDTH, 6.1))
ys = [4.0 * k for k in range(len(rows))][::-1]
for y, (lib, parts) in zip(ys, rows):
    left = 0
    small = []
    for label, count, colour in parts:
        ax.barh(y, count, left=left, color=colour, height=2.2, edgecolor="white", linewidth=0.8)
        if count >= 150:
            ax.text(left + count / 2, y, f"{label}\n{count}", ha="center", va="center",
                    fontsize=8.6, color=fs.INK)
        elif len(parts) > 1:
            small.append((label, count, colour))
        left += count
    total = sum(p[1] for p in parts)
    x0 = left + 25
    ax.text(x0, y + (0.55 if small else 0.0), f"{total} modules", ha="left", va="center",
            fontsize=9.2, color=fs.INK, fontweight="bold" if small else "normal")
    for i, (label, count, colour) in enumerate(small):
        col, line = divmod(i, 3)
        xx, yy = x0 + col * 680, y - 0.35 - line * 0.72
        ax.scatter([xx + 8], [yy], marker="s", s=38, color=colour, edgecolor=fs.INK,
                   linewidth=0.4, zorder=3)
        ax.text(xx + 28, yy, f"{label} {count}", ha="left", va="center", fontsize=8.6,
                color=fs.INK)
ax.set_yticks(ys)
ax.set_yticklabels([r[0] for r in rows])
ax.set_xlim(0, 2480)
ax.set_ylim(-2.0, ys[0] + 1.8)
ax.set_xlabel("modules (Lean files)")
ax.grid(axis="y", visible=False)
fig.tight_layout()
fs.save(fig, "ch33-sizes.png")
for lib, parts in rows:
    print(lib, [(p[0], p[1]) for p in parts])
