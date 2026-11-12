"""The compatible range cut down clause by clause in the plane of the two letters cLam and Lambda1.

Data: the ten clauses of AffineCore.DesignParams.Compatible (AffineCore/Design/Statement/LemmaS.lean), imposed in
the order Lean lists them, on top of the clauses AffineCore.DesignParams.Admissible.cLam_pos and
AffineCore.DesignParams.Admissible.Lambda1_pos. Every letter other than cLam and Lambda1 is held at
its witness value. The design is AffineCore.DesignParams.AdmissibleInhabited.designW, with
H2 = AffineCore.DesignParams.AdmissibleInhabited.H2W = 1/eta2Mass + 2 and sStar = 1/(100 H2^2).
The windows are AffineCore.DesignParams.CompatibleInhabited.windowsW, with vbar = 9/4, cv = 3,
CWall = 5, Cphi = 7 H2, COmHat = 13, Cst = 9 and Ch = 1. The mass
AffineCore.DesignParams.AdmissibleInhabited.eta2Mass is the integral of
AffineCore.DesignParams.AdmissibleInhabited.eta2Raw, y -> smoothTransition(4y - 1)
smoothTransition(3 - 4y), computed here by quadrature as in ch18_letters.py (it is 1/4), so H2 = 6
and sStar = 1/3600. The clause zPlus_le reads cLam Lambda1 H2 sin(sStar) <= 1/4 through
AffineCore.DesignParams.zPlus, and COmHat_gt reads max(cv, 4 cLam) < COmHat through
AffineCore.DesignParams.cv1. A clause is drawn as cutting when it removes part of the region left by
the clauses before it, on a grid of spacing 0.005 in cLam and 0.05 in Lambda1 over [0, 8] x [0, 100].
The region left at the end is 9/4 < cLam < 13/4, 12 cLam <= Lambda1 <= 150.0/cLam. The witness pair
(cLam, Lambda1) = (3, 6 H2) = (3, 36) is marked, and it meets Lambda1_ge with equality. The view
zooms to the remaining region after each cut.
Writes ch18-compatible-region.gif and a still ch18-compatible-region.png of the last frame.
"""

from __future__ import annotations

import io
import math
import sys
from pathlib import Path

import numpy as np
from PIL import Image
from scipy.integrate import quad

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
plt = fs.plt


def glue(x: float) -> float:
    return math.exp(-1.0 / x) if x > 0 else 0.0


def st(x: float) -> float:
    """Real.smoothTransition."""
    a, b = glue(x), glue(1.0 - x)
    return a / (a + b)


ETA2_MASS = quad(lambda y: st(4 * y - 1) * st(3 - 4 * y), 0, 1, points=[0.25, 0.5, 0.75])[0]
H2 = 1 / ETA2_MASS + 2
SSTAR = 1 / (100 * H2 ** 2)
CLAM_W, LAMBDA1_W = 3.0, 6 * H2                     # designW
VBAR, CV, CWALL, CPHI, COMHAT, CST, CH = 9 / 4, 3.0, 5.0, 7 * H2, 13.0, 9.0, 1.0   # windowsW
HYP = 1 / (4 * H2 * math.sin(SSTAR))                 # zPlus_le: cLam Lambda1 <= HYP

# (Lean name, the clause on this slice, feasible test or None, boundary) for each Compatible clause.
CLAUSES = [
    ("vbar_lt_cLam", "9/4 < cLam", lambda c, L: VBAR < c, ("v", VBAR)),
    ("Lambda1_ge", f"2 cLam · {H2:.0f} ≤ Λ1", lambda c, L: 2 * c * H2 <= L, ("line", 2 * H2)),
    ("sStar_le", "1/3600 ≤ 1/8", None, None),
    ("zPlus_le", f"cLam Λ1 · {H2:.0f} sin(1/3600) ≤ 1/4", lambda c, L: c * L * H2 * np.sin(SSTAR) <= 0.25,
     ("hyp", HYP)),
    ("Cphi_gt", f"cLam · {H2:.0f} < {CPHI:.0f}", lambda c, L: c * H2 < CPHI, ("v", CPHI / H2)),
    ("CWall_gt", "1 + cLam < 5", lambda c, L: 1 + c < CWALL, ("v", CWALL - 1)),
    ("cv_gt", "max(9/4, cLam − 1/2) < 3", lambda c, L: np.maximum(VBAR, c - 0.5) < CV, ("v", CV + 0.5)),
    ("COmHat_gt", "max(3, 4 cLam) < 13", lambda c, L: np.maximum(CV, 4 * c) < COMHAT, ("v", COMHAT / 4)),
    ("Cst_gt", "4 + cLam + 1/Λ1 < 9", lambda c, L: 4 + c + 1 / np.maximum(L, 1e-9) < CST, None),
    ("Ch_gt", "1/3600 < 1", None, None),
]
for _, _, test, _ in CLAUSES:
    if test is None:
        continue
    assert test(CLAM_W, LAMBDA1_W), "the witness must satisfy every clause"

VIEW0 = (0.0, 8.0, 0.0, 100.0)
CG, LG = np.meshgrid(np.arange(0.0025, 8.0, 0.005), np.arange(0.025, 100.0, 0.05))


def classify():
    """For each clause: 'cuts', 'implied' or 'other', and the view after it."""
    alive = np.ones_like(CG, dtype=bool)
    kinds, views = [], []
    for _, _, test, _ in CLAUSES:
        if test is None:
            kinds.append("other")
        else:
            keep = test(CG, LG)
            cut = alive & ~keep
            kinds.append("cuts" if cut.any() else "implied")
            alive &= keep
        c, L = CG[alive], LG[alive]
        c0, c1, l0, l1 = c.min(), c.max(), L.min(), L.max()
        pc, pl = 0.3 * (c1 - c0) + 0.15, 0.22 * (l1 - l0) + 2
        views.append((max(0.0, c0 - pc), min(8.0, c1 + pc), max(0.0, l0 - pl), min(100.0, l1 + pl)))
    return kinds, views, alive


KINDS, VIEWS, FINAL = classify()
CMIN, CMAX = CG[FINAL].min(), CG[FINAL].max()
STATUS = {"cuts": ("cuts the region", fs.VERMILION), "implied": ("already holds here", fs.BLUE),
          "other": ("no cLam or Λ1", fs.MUTED)}


def region_image(view, upto, fresh):
    """RGB image of the view: feasible green, cut grey, the cut of clause `fresh` orange."""
    c0, c1, l0, l1 = view
    c, L = np.meshgrid(np.linspace(c0, c1, 420), np.linspace(l0, l1, 340))
    alive = (c > 0) & (L > 0)
    img = np.ones(c.shape + (3,))
    grey = np.array([0.86, 0.86, 0.85])
    green = np.array([0.80, 0.92, 0.86])
    orange = np.array([0.97, 0.80, 0.50])
    img[~alive] = grey
    for k in range(upto + 1):
        test = CLAUSES[k][2]
        if test is None:
            continue
        keep = test(c, L)
        if k == fresh:
            img[alive & ~keep] = orange
        else:
            img[alive & ~keep] = grey
        alive &= keep
    img[alive] = green
    return img


def draw_boundary(ax, spec, view, colour, lw):
    kind, val = spec
    c0, c1, l0, l1 = view
    if kind == "v":
        ax.plot([val, val], [l0, l1], color=colour, lw=lw)
    elif kind == "line":
        cs = np.array([c0, c1])
        ax.plot(cs, val * cs, color=colour, lw=lw)
    else:
        cs = np.linspace(max(c0, 1e-3), c1, 200)
        ax.plot(cs, val / cs, color=colour, lw=lw)


def angle(ax, p, q):
    a = ax.transData.transform(p)
    b = ax.transData.transform(q)
    return math.degrees(math.atan2(b[1] - a[1], b[0] - a[0]))


def draw(fig, view, upto, fresh, final=False):
    ax = fig.add_axes([0.075, 0.13, 0.44, 0.72])
    c0, c1, l0, l1 = view
    ax.set_xlim(c0, c1)
    ax.set_ylim(l0, l1)
    ax.imshow(region_image(view, upto, fresh), extent=(c0, c1, l0, l1), origin="lower",
              aspect="auto", interpolation="nearest", zorder=0)
    ax.grid(False)
    for k in range(upto + 1):
        spec = CLAUSES[k][3]
        if spec is None or KINDS[k] != "cuts":
            continue
        current = k == fresh
        draw_boundary(ax, spec, view, fs.VERMILION if current else fs.INK, 1.8 if current else 1.0)
    # Labels of the cutting boundaries, placed for the final view and clipped to the axes.
    lab = dict(fontsize=9, clip_on=True, zorder=6)
    span = l1 - l0
    for k in range(upto + 1):
        if KINDS[k] != "cuts":
            continue
        name, spec = CLAUSES[k][0], CLAUSES[k][3]
        col = fs.VERMILION if k == fresh else fs.INK
        if spec[0] == "v" and name == "vbar_lt_cLam":
            # Left of the line, from 30% of the height upwards.
            ax.text(spec[1] - 0.012 * (c1 - c0), l0 + 0.3 * span, name, rotation=90,
                    rotation_mode="anchor", ha="left", va="bottom", color=col, **lab)
        elif spec[0] == "v":
            # Right of the line, from the top downwards.
            ax.text(spec[1] + 0.012 * (c1 - c0), l0 + 0.97 * span, name, rotation=90,
                    rotation_mode="anchor", ha="right", va="top", color=col, **lab)
        elif spec[0] == "line":
            x = max(c0, 9 / 4) + 0.35 * (min(c1, CMAX) - max(c0, 9 / 4))
            rot = angle(ax, (x, spec[1] * x), (x + 0.1, spec[1] * (x + 0.1)))
            ax.text(x + 0.02 * (c1 - c0), spec[1] * x - 0.025 * span, name, rotation=rot,
                    rotation_mode="anchor", ha="left", va="top", color=col, **lab)
        else:
            x = max(c0, 9 / 4) + 0.15 * (min(c1, CMAX) - max(c0, 9 / 4))
            rot = angle(ax, (x, spec[1] / x), (x + 0.02, spec[1] / (x + 0.02)))
            ax.text(x, spec[1] / x + 0.02 * span, name, rotation=rot, rotation_mode="anchor",
                    ha="left", va="bottom", color=col, **lab)
    ax.plot([CLAM_W], [LAMBDA1_W], "o", color=fs.BLACK, ms=6, zorder=7)
    text = "witness (3, 36)\non Lambda1_ge:\n2 · 3 · 6 = 36" if final else "witness (3, 36)"
    wide = c1 - c0 > 3
    ax.annotate(text, xy=(CLAM_W, LAMBDA1_W), xytext=(7, -4) if wide else (-6, 9),
                textcoords="offset points", fontsize=9, color=fs.BLACK,
                ha="left" if wide else "right", va="top" if wide else "bottom", zorder=7)
    # A clause that holds on the whole region already: its boundary, while it is the current clause.
    if 0 <= upto and KINDS[upto] == "implied" and CLAUSES[upto][3] is not None and not final:
        spec = CLAUSES[upto][3]
        draw_boundary(ax, spec, view, fs.BLUE, 1.4)
        if spec[0] == "v" and c0 < spec[1] < c1:
            ax.text(spec[1] - 0.012 * (c1 - c0), l0 + 0.97 * span, CLAUSES[upto][0], rotation=90,
                    rotation_mode="anchor", ha="right", va="bottom", color=fs.BLUE, **lab)
    ax.set_xlabel("cLam")
    ax.set_ylabel("Λ1")
    if final:
        ax.set_title(f"all ten: 9/4 < cLam < 13/4,  12 cLam ≤ Λ1 ≤ {HYP:.1f} / cLam", fontsize=10)
    elif upto < 0:
        ax.set_title("Admissible: 0 < cLam and 0 < Λ1", fontsize=10)
    else:
        ax.set_title(f"clause {upto + 1} of 10: {CLAUSES[upto][0]}", fontsize=10)

    # The ten clauses on this slice.
    tx = fig.add_axes([0.56, 0.06, 0.43, 0.86])
    tx.axis("off")
    tx.set_xlim(0, 1)
    tx.set_ylim(0, 1)
    tx.text(0.0, 0.985, "DesignParams.Compatible on this slice", fontsize=10, fontweight="bold",
            va="top")
    row = 0.088
    for k, (name, form, _, _) in enumerate(CLAUSES):
        y = 0.9 - k * row
        done = k <= upto
        current = k == fresh or (k == upto and not final)
        colour, alpha = (fs.INK, 1.0) if done else (fs.MUTED, 0.5)
        tx.text(0.0, y, name, fontsize=9, family="DejaVu Sans Mono", va="top", color=colour,
                alpha=alpha, fontweight="bold" if current else "normal")
        tx.text(0.37, y, form, fontsize=9, va="top", color=colour, alpha=alpha)
        if done:
            word, col = STATUS[KINDS[k]]
            tx.text(0.37, y - 0.038, word, fontsize=9, va="top", color=col, style="italic")
    tx.text(0.0, 0.9 - 10 * row + 0.01,
            f"other letters at designW and windowsW: H2 = {H2:.0f}, s* = 1/{round(1 / SSTAR)}",
            fontsize=9, va="top", color=fs.MUTED)


def ease(x):
    return x * x * (3 - 2 * x)


def lerp(a, b, w):
    return tuple((1 - w) * p + w * q for p, q in zip(a, b))


def schedule():
    """(view, upto, fresh, final) for every frame."""
    frames = [(VIEW0, -1, None, False)] * 3
    view = VIEW0
    for k in range(len(CLAUSES)):
        if KINDS[k] == "cuts":
            frames += [(view, k, k, False)] * 3
            target = VIEWS[k]
            for i in range(1, 7):
                frames.append((lerp(view, target, ease(i / 6)), k, None, False))
            view = target
        else:
            frames += [(view, k, None, False)] * 2
    frames += [(view, len(CLAUSES) - 1, None, True)] * 2
    return frames


def main():
    print(f"eta2Mass = {ETA2_MASS:.6f}, H2 = {H2:.6f}, sStar = 1/{1 / SSTAR:.3f}, Lambda1_W = {LAMBDA1_W:.3f}")
    print(f"zPlus_le boundary cLam Lambda1 = {HYP:.6f}; witness zPlus = {CLAM_W * LAMBDA1_W * H2 * math.sin(SSTAR):.6f}")
    print("kinds:", ", ".join(f"{n}: {k}" for (n, *_), k in zip(CLAUSES, KINDS)))
    print("counts:", {k: KINDS.count(k) for k in ("cuts", "implied", "other")})
    print(f"final region: cLam in ({CMIN:.3f}, {CMAX:.3f}), Lambda1 in [{LG[FINAL].min():.2f}, {LG[FINAL].max():.2f}]")
    print(f"corners: (9/4, {2 * H2 * 9 / 4:.2f}), (9/4, {HYP / (9 / 4):.2f}), (13/4, {2 * H2 * 13 / 4:.2f}), "
          f"(13/4, {HYP / (13 / 4):.2f})")
    frames = []
    plan = schedule()
    for view, upto, fresh, final in plan:
        fig = plt.figure(figsize=(fs.WIDTH, 4.4))
        draw(fig, view, upto, fresh, final)
        fs.check_no_dashes(fig)
        buf = io.BytesIO()
        fig.savefig(buf, format="png", dpi=80, facecolor="white")
        plt.close(fig)
        buf.seek(0)
        frames.append(Image.open(buf).convert("RGB").quantize(colors=56, method=Image.MEDIANCUT))
    durations = [100] * (len(frames) - 1) + [1800]
    out = fs.ASSETS / "ch18-compatible-region.gif"
    frames[0].save(out, save_all=True, append_images=frames[1:], duration=durations, loop=0,
                   optimize=True)
    print("frames", len(frames), "distinct", Image.open(out).n_frames, "gif bytes", out.stat().st_size)
    fig = plt.figure(figsize=(fs.WIDTH, 4.4))
    draw(fig, *plan[-1])
    fs.save(fig, "ch18-compatible-region.png")


if __name__ == "__main__":
    main()
