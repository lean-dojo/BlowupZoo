"""Which clause appears in which headline statement.

Data: the statement text of boussinesq_smooth_force_blowup and euler_smooth_force_blowup (from the
line `theorem ...` to the end of each challenge file) and of the proposition Theorem1 in
ComparatorChallenges/AffineCore.lean (from `def Theorem1` to `end AffineCore.External`). Each
cell is filled when the Lean fragment in the right column of the table below occurs in that
statement text, so the matrix is computed from the source at run time.
"""

import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402


def repo_root() -> Path:
    for cand in (os.environ.get("BOOK_REPO"), fs.REPO):
        if cand and (Path(cand) / "ComparatorChallenges").is_dir():
            return Path(cand)
    raise SystemExit("set BOOK_REPO to the Lean source tree")


CH = repo_root() / "ComparatorChallenges"


def between(text: str, start: str, stop: str | None = None) -> str:
    i = text.index(start)
    j = text.index(stop, i) if stop else len(text)
    return text[i:j]


statements = {
    "Boussinesq\n(every κ > 0)": between((CH / "BoussinesqBlowup.lean").read_text(),
                                          "theorem boussinesq_smooth_force_blowup"),
    "Euler\n(three dimensions)": between((CH / "EulerBlowup.lean").read_text(),
                                          "theorem euler_smooth_force_blowup"),
    "affine core\n(κ = 1, given datum)": between((CH / "AffineCore.lean").read_text(),
                                                  "def Theorem1", "end AffineCore.External"),
}

# (row label, fragments; a cell is filled when any fragment occurs)
CLAUSES = [
    ("classical smooth solution on [0, T)", ["ClassicalBoussinesq", "ClassicalEuler"]),
    ("θ(t), u(t) odd under x ↦ −x", ["InClassP (θ t) (u t)"]),
    ("forces odd under x ↦ −x", ["InClassP (fθ t) (fu t)"]),
    ("compactly supported initial data", ["HasCompactSupport (u 0)"]),
    ("initial temperature given explicitly", ["θ 0 = thetaIn"]),
    ("initial velocity zero", ["u 0 = uIn"]),
    ("smooth force, bounded derivatives", ["SmoothForce T"]),
    ("one ball holds all supports", ["R < ‖x‖ →"]),
    ("u is the Biot-Savart velocity of its curl", ["biotSavart (curl2"]),
    ("pressure zero at the origin", ["p t 0 = 0"]),
    ("sup of |∇θ| tends to infinity", ["gradSize (θ τ) x ≥"]),
    ("θ stays bounded", ["|θ τ x| ≤ M"]),
    ("vorticity unbounded as t ↑ T", ["∃ᶠ τ in 𝓝[<] T, ∃ x, |curl2", "‖curl3 (u τ) x‖ ≥ g τ)"]),
    ("vorticity integral in time unbounded (BKM)", ["∫ τ in (0 : ℝ)..T', g τ ≥ M"]),
    ("solution lies in the Lipschitz class", ["InLipschitzClass κ T' θ u", "InLipschitzClass 1 T' θ u",
                                              "InLipschitzClass3 T' u f)"]),
    ("unique in the Lipschitz class", ["u' 0 = u 0"]),
]

fs.setup()
fig = fs.plt.figure(figsize=(fs.WIDTH, 6.4))
ax = fig.add_axes([0.36, 0.02, 0.62, 0.86])
ncol, nrow = len(statements), len(CLAUSES)
ax.set_xlim(-0.5, ncol - 0.5)
ax.set_ylim(nrow - 0.5, -0.5)
ax.axis("off")
colours = [fs.BLUE, fs.VERMILION, fs.GREEN]
for r, (label, frags) in enumerate(CLAUSES):
    if r % 2 == 0:
        ax.add_patch(fs.plt.Rectangle((-0.5, r - 0.5), ncol, 1, color=fs.PAPER_2, zorder=0, lw=0))
    fig.text(0.35, 0.88 - (r + 0.5) * 0.86 / nrow, label, ha="right", va="center", fontsize=9.5)
    for c, text in enumerate(statements.values()):
        hit = any(f in text for f in frags)
        if hit:
            ax.plot(c, r, "o", ms=11, color=colours[c], zorder=2)
        else:
            ax.plot(c, r, "o", ms=11, mfc="white", mec=fs.LINE, zorder=2)
for c, name in enumerate(statements):
    ax.text(c, -0.9, name, ha="center", va="bottom", fontsize=9.5, color=colours[c])
    print(name.replace("\n", " "), sum(any(f in statements[name] for f in fr) for _, fr in CLAUSES))
fs.save(fig, "ch01-clauses.png")
