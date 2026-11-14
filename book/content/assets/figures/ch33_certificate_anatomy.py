"""Figure 33.4: one certificate chunk, from its integers to the theorem that uses it.

The chunk is BoussinesqBlowup.Num.Cert.OT3H.ch_l153 of the undressed over-tilt family OT3H, hump
length D in [1.53, 1.54], a certificate of the original planar proof of the Boussinesq theorem,
which is kept as the library BoussinesqBlowupOriginal. Its pieces are the elements of the lists
`ot3_l153_p0`, `ot3_l153_p1`, ... in BoussinesqBlowup/Original/Num/Cert/OT3H/OT3_l153_p*.lean, read
in the order in which `ot3_l153` joins them in OT3_l153.lean. The modules named in the figure are
those of that library, below BoussinesqBlowup.Original. A piece is a `PieceCert`
(BoussinesqBlowup/Num/Check.lean): a start
u0 and a length len, both integers over 2^60, and for each of the three states a lower and an
upper polynomial whose coefficients are integers over 2^60, read as `IPoly.evalR` reads them,
value(u) = sum_k (c_k / 2^60) t^k with t = u - u0 / 2^60. The cuts split [0, len] into the leaves
on which `leafOK` checks that the faces push inward. The three states are those of `otField3F`
(Num/OverTiltCertF.lean): C, Phi and r = V/Theta. The landing check `OTChunk.landOK`
(Num/OverTiltRows.lean) reads C, Phi and beta - 1 on the landing stretch u in [1.53, 1.54].

Top left: the lower and upper faces of the three tubes over the whole chunk. Top right: the width
upper minus lower of each tube at the end of every piece (log scale), with the leaf count of each
piece below. Bottom: the declarations that carry the chunk to the headline theorem (left column)
and the soundness theorems that turn a passing check into a statement about real solutions
(right column), with the modules they live in. Every name is a declaration of the library.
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
OT3H = REPO / "BoussinesqBlowup" / fs.ORIGINAL / "Num" / "Cert" / "OT3H"
SCALE = 2.0 ** 60

PIECE = re.compile(r"\{ u0 := \(?(-?\d+)\)?, len := (\d+),\s*lo := #\[(.*?)\],\s*hi := #\[(.*?)\],\s*"
                   r"cuts := \[(.*?)\] \}", re.S)
PART = re.compile(r"def (ot3_l153_p\d+) : List PieceCert := \[(.*?)\]\n\n", re.S)


def ints(s: str) -> list[int]:
    return [int(x) for x in re.findall(r"-?\d+", s)]


def polys(s: str) -> list[list[int]]:
    return [ints(p) for p in re.findall(r"\[([^\[\]]*)\]", s)]


parts: dict[str, list[dict]] = {}
for f in sorted(OT3H.glob("OT3_l153_p*.lean")):
    for pm in PART.finditer(f.read_text(encoding="utf-8")):
        parts[pm.group(1)] = [dict(u0=int(m.group(1)), len=int(m.group(2)), lo=polys(m.group(3)),
                                   hi=polys(m.group(4)), cuts=ints(m.group(5)))
                              for m in PIECE.finditer(pm.group(2))]
listing = (OT3H / "OT3_l153.lean").read_text(encoding="utf-8")
joined = re.search(r"def ot3_l153 : List PieceCert := (.*)", listing).group(1).split(" ++ ")
assert set(joined) == set(parts), (joined, list(parts))
pieces: dict[str, dict] = {}
order: list[str] = []
for part in joined:
    for i, pc in enumerate(parts[part]):
        pieces[f"{part}[{i}]"] = pc
        order.append(f"{part}[{i}]")
assert "ch_l153 : OTChunk := ⟨1.53, 1.54, ot3_l153_P, ot3h_init, ot3_l153, 1775499117094544384, ONE⟩" in listing


def evalR(coeffs: list[int], t: np.ndarray) -> np.ndarray:
    """IPoly.evalR: c0/2^60 + t (c1/2^60 + t (...))."""
    out = np.zeros_like(t)
    for c in reversed(coeffs):
        out = c / SCALE + t * out
    return out


# consecutive pieces must abut, as chainOK requires
for a, b in zip(order, order[1:]):
    assert pieces[b]["u0"] == pieces[a]["u0"] + pieces[a]["len"]

NAMES = ["C", "Φ", "r = V/Θ"]
COLOURS = [fs.BLUE, fs.GREEN, fs.ORANGE]
NS = len(NAMES)

fig = plt.figure(figsize=(fs.WIDTH, 9.0))
ax = fig.add_axes([0.075, 0.665, 0.40, 0.30])
bx = fig.add_axes([0.585, 0.665, 0.40, 0.30])

ends, widths, leaves = [], [[] for _ in range(NS)], []
for name in order:
    p = pieces[name]
    a, length = p["u0"] / SCALE, p["len"] / SCALE
    t = np.linspace(0.0, length, 30)
    for i in range(NS):
        lo, hi = evalR(p["lo"][i], t), evalR(p["hi"][i], t)
        ax.fill_between(a + t, lo, hi, color=COLOURS[i], alpha=0.35, linewidth=0)
        ax.plot(a + t, lo, color=COLOURS[i], lw=0.7)
        ax.plot(a + t, hi, color=COLOURS[i], lw=0.7)
        widths[i].append(float(evalR(p["hi"][i], np.array([length]))[0]
                               - evalR(p["lo"][i], np.array([length]))[0]))
    ends.append(a + length)
    leaves.append(len(p["cuts"]) - 1)

label_at = {0: (1.18, 3.55), 1: (0.35, 1.95), 2: (0.55, 0.42)}
for i in range(NS):
    ax.text(*label_at[i], NAMES[i], color=COLOURS[i], fontsize=10, fontweight="bold")
ax.axvspan(1.53, 1.54, color=fs.MUTED, alpha=0.25, linewidth=0)
ax.annotate("landOK reads C, Φ and β − 1 here", xy=(1.535, 2.3), xytext=(0.45, 3.2),
            fontsize=8.5, arrowprops=dict(arrowstyle="-|>", color=fs.INK, lw=0.9))
ax.set_xlim(0, 1.56)
ax.set_xlabel("u")
ax.set_ylabel("lower and upper face")
ax.set_title(f"the three tubes of ch_l153 ({len(order)} pieces)", fontsize=10)

for i in range(NS):
    bx.step(ends, widths[i], where="post", color=COLOURS[i], lw=1.3, label=NAMES[i])
bx.set_yscale("log")
bx.set_xlim(0, 1.56)
bx.set_xlabel("u (end of each piece)")
bx.set_ylabel("upper minus lower")
bx.set_title("tube width at the end of each piece", fontsize=10)
bx.legend(loc="lower right", fontsize=8.5, ncol=2)
bx.text(0.02, 0.95, f"{sum(leaves)} leaves in all, {min(leaves)} to {max(leaves)} per piece",
        transform=bx.transAxes, fontsize=8.5, va="top")

# ---- the chain of declarations --------------------------------------------------------------
dx = fig.add_axes([0.0, 0.0, 1.0, 0.585])
dx.set_xlim(0, 18)
dx.set_ylim(0, 11.2)
dx.axis("off")
dx.grid(False)

W, H, FS = 8.35, 1.12, 8.0
left = [
    ("OT3H.OT3_Params\not3_l153_P: boxes for ψ0², tan ψ0/ψ0, σ and D ∈ [1.53, 1.54]\n"
     "ot3h_init: the launch box at the crossing", fs.PAPER_2),
    (f"OT3H.OT3_l153_p0 ... p{len(joined) - 1}\n{len(joined)} × def ot3_l153_pK : List PieceCert, {len(order)} pieces in all\n"
     f"{len(joined)} × theorem ot3_l153_pK_ok : List.all ... = true, by decide +kernel", fs.SKY),
    ("OT3H.OT3_l153\not3_l153 : List PieceCert,  l153_all: every piece passes\n"
     "ch_l153 : OTChunk,  ch_l153_land : ch_l153.landOK hTab = true", fs.SKY),
    ("SubBox0, module OT3_Launch\nch_l153_ok : ch_l153.ok hTab pre = true, by decide +kernel\n"
     "(the chain, the barrier, the launch box, the parameter boxes)", fs.SKY),
    ("SubBox0, module All\nland_cov, chunks_all, land_all, then sb0_ok : sb0.Valid hTab", fs.YELLOW),
    ("Num.Cert.All: subBoxes_ok\nNum.Cert.Final01: gradientBlowup :=\n"
     "gradientBlowup_of_certs hTab ... subBoxes_ok ...", fs.YELLOW),
    ("BoussinesqBlowup.Original.Solution\nBoussinesqBlowup.Original.boussinesq_smooth_force_blowup", fs.GREEN),
]
right = [
    ("Num.Check\ncheckPiece_sound: a solution that starts inside stays inside\n"
     "chainOK_sound: the passing pieces join into one tube", fs.PAPER_2),
    ("Num.OverTiltRows\nlanding_chunk: a passing chunk bounds C, Φ and β − 1 at the landing", fs.PAPER_2),
    ("Num.UndressedRows\nsb_ot_rows for the sub-box, then flatWindowsUndressedODE_of_certs", fs.PAPER_2),
    ("Num.Final\nlandingWindowsODE_of_certs: the certificates give LandingWindowsODE", fs.PAPER_2),
    ("Outline\ntheorem01'': LandingWindowsODE gives GradientBlowup", fs.PAPER_2),
    ("Outline\ngradientBlowup_of_certs: passing certificates give GradientBlowup", fs.PAPER_2),
]
ystep = 1.52
ytop = 10.35
xl, xr = 0.2, 9.45
for k, (text, colour) in enumerate(left):
    y = ytop - k * ystep
    fs.box(dx, xl, y - H / 2, W, H, text, facecolor=colour, fontsize=FS)
    if k:
        fs.arrow(dx, (xl + W / 2, y + ystep - H / 2), (xl + W / 2, y + H / 2), color=fs.INK)
for k, (text, colour) in enumerate(right):
    y = ytop - k * ystep
    fs.box(dx, xr, y - H / 2, W, H, text, facecolor=colour, fontsize=FS)
    if k:
        fs.arrow(dx, (xr + W / 2, y + ystep - H / 2), (xr + W / 2, y + H / 2), color=fs.INK)

# gradientBlowup applies gradientBlowup_of_certs to the certificates
y5 = ytop - 5 * ystep
fs.arrow(dx, (xr, y5), (xl + W, y5), color=fs.VERMILION)
dx.text(xl, 0.05, "left: data, and the checks that run in the kernel", fontsize=8.5,
        color=fs.MUTED)
dx.text(xr, 0.05, "right: theorems proved once, for any certificate that passes",
        fontsize=8.5, color=fs.MUTED)
dx.text(xl + W + 0.5, y5 - 0.95, "red arrow: gradientBlowup applies\ngradientBlowup_of_certs to the certificates",
        fontsize=8.5, color=fs.VERMILION, va="top")

fs.save(fig, "ch33-certificate-anatomy.png")
print("pieces", len(order), "leaves", sum(leaves), "u range", pieces[order[0]]["u0"] / SCALE, ends[-1])
print("final faces", [[float(evalR(pieces[order[-1]][f][i], np.array([pieces[order[-1]]["len"] / SCALE]))[0])
                        for f in ("lo", "hi")] for i in range(NS)])
print("widths at end", [w[-1] for w in widths], "leaves", leaves)
