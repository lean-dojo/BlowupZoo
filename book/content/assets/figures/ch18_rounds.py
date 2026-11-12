"""Figure 18.3: the proof directories of AffineCore and the inputs of the final assembly.

Left: the number of Lean files in the proof directory <Step>/Proofs of each step of AffineCore, in
step order, and in AffineCore/Proofs/External, counted here, with the proof files that import
another proof module counted separately, and the leaf statement files of the directories
<Step>/Leaves. Right: the 20 parts of the assembly proposition
AffineCore.Assembly.XClassBlowupOfPartsStatement (AffineCore/Assembly/Statement/Main.lean), parsed
from the hypotheses of its definition. Each is placed in the proof directory whose file proves
`<name>.proof`.

Data sources: AffineCore/<Step>/Proofs/, AffineCore/<Step>/Leaves/, AffineCore/Proofs/External/,
AffineCore/Assembly/Statement/Main.lean.
"""

from __future__ import annotations

import re
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import Patch  # noqa: E402

REPO = fs.REPO
LIB = REPO / "AffineCore"
STEPS = ("Design", "Skeleton", "Gauge", "Cascade", "Interface", "Assembly")
PROOFS = {f"{s}/Proofs": LIB / s / "Proofs" for s in STEPS}
PROOFS["Proofs/External"] = LIB / "Proofs" / "External"
LEAVES = {f"{s}/Leaves": LIB / s / "Leaves" for s in STEPS if (LIB / s / "Leaves").is_dir()}
PROOF_IMPORT = re.compile(r"^(?:public )?(?:meta )?import AffineCore\.(?:\w+\.)?Proofs\.", re.M)

groups = list(PROOFS)
counts, cross = {}, {}
for r in groups:
    files = sorted(PROOFS[r].rglob("*.lean"))
    counts[r] = len(files)
    cross[r] = sum(1 for f in files if PROOF_IMPORT.search(f.read_text()))
for r, d in LEAVES.items():
    counts[r] = len(list(d.rglob("*.lean")))
    cross[r] = 0

text = (LIB / "Assembly" / "Statement" / "Main.lean").read_text()
body = text.split("def XClassBlowupOfPartsStatement : Prop :=")[1]
body = body.split("XClassBlowupStatement\n")[0]
hyps = [h.split(".")[-1] for h in re.findall(r"([A-Za-z_][\w.]*)\s*→", body)]
where: dict[str, list[str]] = defaultdict(list)
for h in hyps:
    found = None
    for r in groups:
        for f in sorted(PROOFS[r].rglob("*.lean")):
            if re.search(rf"^theorem (?:[\w.]*\.)?{re.escape(h)}\.proof\b", f.read_text(), re.M):
                found = r
                break
        if found:
            break
    where[found or "?"].append(h)
assert len(hyps) == 20, len(hyps)
assert "?" not in where, where["?"]

order = groups + list(LEAVES)
fig, (ax, bx) = plt.subplots(1, 2, figsize=(fs.WIDTH, 6.4), gridspec_kw={"width_ratios": [1.25, 1]})
ys = list(range(len(order)))[::-1]
for y, r in zip(ys, order):
    n, c = counts[r], cross[r]
    colour = fs.SKY if r in LEAVES else fs.BLUE
    ax.barh(y, n, color=colour, height=0.62)
    if c:
        ax.barh(y, c, color=fs.VERMILION, height=0.62)
    ax.text(n + 2, y + 0.02, f"{n}", va="center", ha="left", fontsize=9.5)
ax.set_yticks(ys)
ax.set_yticklabels(order)
ax.set_xlim(0, 1.12 * max(counts.values()))
ax.set_ylim(-0.6, len(order) - 0.4)
ax.set_xlabel("Lean files")
ax.grid(axis="y", visible=False)
ax.set_title("proof files per step of AffineCore")
ax.legend(handles=[Patch(color=fs.BLUE, label="proof files"),
                   Patch(color=fs.VERMILION, label="of which import another proof file"),
                   Patch(color=fs.SKY, label="leaf statement files")],
          loc="upper center", bbox_to_anchor=(0.5, -0.12), ncol=2)

bx.axis("off")
bx.set_xlim(0, 1)
bx.set_ylim(0, 1)
bx.set_title("the 20 parts of XClassBlowupOfPartsStatement")
y = 0.95
for r in order:
    names = where.get(r, [])
    if not names:
        continue
    bx.text(0.0, y, f"{r}  ({len(names)})", fontsize=9.8, fontweight="bold", va="top")
    y -= 0.048
    for name in names:
        bx.text(0.06, y, name, fontsize=8.8, va="top", family="DejaVu Sans Mono")
        y -= 0.036
    y -= 0.012

fig.tight_layout()
fs.save(fig, "ch18-rounds.png")
print(counts, cross, {k: len(v) for k, v in where.items()})
