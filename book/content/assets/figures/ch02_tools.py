"""How each library uses certificates, computer algebra, LeanPDE and SymLean, counted in its source.

Data: every .lean file of the six proof libraries, read at run time with comments removed.
NavierStokes/Nonuniqueness.lean and NavierStokes/Nonuniqueness/ belong to the library
NavierStokesNonuniqueness and are left out, and so are the directories BoussinesqBlowup/Original,
Euler/Original and NavierStokes/Original of the libraries that keep the original proofs beside
the default ones. Counted per library: the steps `decide +kernel` (a
kernel-checked computation on numerals), the calls of SymLean's tactics `cas`
(identities, derivatives and integrals) and `cega` (bounds over a box), and the import lines that
name a LeanPDE or SymLean module (`import PDE....`, `import CAS....`).
"""

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

LIBRARIES = [("BoussinesqBlowup", "Alpöge–Buckmaster"), ("EulerBlowup", "Alpöge–Buckmaster"),
             ("AffineCore", "Alpöge–Buckmaster"), ("Core", "OpenAI"), ("NavierStokes", "OpenAI"),
             ("Euler", "OpenAI")]
MEASURES = [
    ("decide +kernel", r"decide \+kernel"),
    ("cas", r"(?<![\w.`])cas(?=[ \t]*(\[|\n|$|<;>|;|\)|\]|⟩|,|using\b))"),
    ("cega", r"(?<![\w.`])cega(?=[ \t]*(\[|\n|$|<;>|;|\)|\]|⟩|,|using\b))"),
    ("LeanPDE, SymLean imports", r"^(?:public )?import (?:PDE|CAS)\."),
]


def source(file: Path) -> str:
    text = re.sub(r"/-[\s\S]*?-/", "", file.read_text())
    return "\n".join(line.split("--")[0] for line in text.splitlines())


# The modules of the library NavierStokesNonuniqueness, which sit under NavierStokes/.
OTHER_LIBRARY = {("NavierStokes", "Nonuniqueness"), ("NavierStokes", "Nonuniqueness.lean")}

counts = {}
for library, _ in LIBRARIES:
    files = [file for file in fs.library_files(library)
             if file.relative_to(fs.REPO).parts[:2] not in OTHER_LIBRARY]
    texts = [source(file) for file in files]
    counts[library] = [sum(len(re.findall(pattern, text, flags=re.M)) for text in texts)
                       for _, pattern in MEASURES]

fs.setup()
fig, axes = fs.figure(3.6, ncols=len(MEASURES), sharey=True)
colours = {"Alpöge–Buckmaster": fs.BLUE, "OpenAI": fs.VERMILION}
labels = [library for library, _ in LIBRARIES]
for column, (ax, (measure, _)) in enumerate(zip(axes, MEASURES)):
    values = [counts[library][column] for library in labels]
    ys = list(range(len(labels)))[::-1]
    ax.barh(ys, values, color=[colours[program] for _, program in LIBRARIES], height=0.62)
    top = max(values) or 1
    for y, value in zip(ys, values):
        ax.text(value + top * 0.03, y, f"{value:,}", va="center", fontsize=8)
    ax.set_xlim(0, top * 1.35)
    ax.set_title(measure, fontsize=10)
    ax.set_xticks([])
    ax.grid(False)
    ax.spines["bottom"].set_visible(False)
axes[0].set_yticks(list(range(len(labels)))[::-1])
axes[0].set_yticklabels(labels)
fig.tight_layout(rect=(0, 0.07, 1, 1))
fig.text(0.5, 0.02, "blue: the Alpöge–Buckmaster libraries       vermilion: the OpenAI libraries",
         ha="center", fontsize=9, color=fs.MUTED)
fs.save(fig, "ch02-tools.png")
for (library, _), row in zip(LIBRARIES, [counts[library] for library, _ in LIBRARIES]):
    print(library, dict(zip([measure for measure, _ in MEASURES], row)))
