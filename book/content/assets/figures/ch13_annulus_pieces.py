"""How many half planes it takes to cut the annulus of the curl inversion into star-shaped pieces.

Data: the annulus r1 < |x| < r2 with r1 = 5R/4 and r2 = 15R/8 at R = 1, the annulus of
BoussinesqBlowup.CurlInversion.exists_odd_curl_inverse (through
BoussinesqBlowup.CurlInversion.bogovskiiOn_of_H2) and of
BoussinesqBlowup.CurlInversion.cutoffError_supportedIn_annulus. The numbers are those of
BoussinesqBlowup.Lit.exists_parameters: s = 2 r1 / (r1 + r2) = 0.8, t = (r1 + r2) / 2,
kappa = cos(pi / N), c = r1 (2 s + kappa) / 3, c' = r1 (s + 2 kappa) / 3 and
eps = min((r2 - r1) / 4, t r1 (kappa - s) / (3 r2), (t kappa - c') / 2). The directions are
u_k = BoussinesqBlowup.Lit.pieceDir N k at angle 2 pi k / N, the pieces are
BoussinesqBlowup.Lit.piece r1 r2 c u_k, the bumps phi_k sit at t u_k and the transfer bumps
theta_k at t dir((2k + 1) pi / N), as in BoussinesqBlowup.Lit.annulusData_exists and
BoussinesqBlowup.Lit.overlap_disc.

The left panel draws, for N = 3, 4 and 5, the chords <x, u_k> = r1 s = r1^2 / t. Beyond its chord
the annulus is star-shaped with respect to the point t u_k, by BoussinesqBlowup.Lit.segment_norm_gt
(the key inequality r1^2 + eps r2 <= t c of BoussinesqBlowup.Lit.piece_starShaped at eps = 0).
Points of the closed annulus beyond no chord are shaded. A point x runs along the inner circle,
where the cover is tightest (BoussinesqBlowup.Lit.angular_cover), and the segment from the nearest
bump centre t u_k to x is green when <t u_k, x> >= r1^2 and vermilion when it is not. The right
panel plots max_k <x, u_k> / r1 = cos(angle from x to the nearest u_k) for x on the inner circle.
For N = 3 and 4 it falls below s, and exists_parameters has no parameters there. For N = 5 its
minimum cos(pi/5) clears s, and the last frames zoom in on the dip to show that c and c' cut the
interval from s to cos(pi/5) in three equal parts (BoussinesqBlowup.Lit.closedAnnulus_subset_cover
needs c' < r1 cos(pi/N)). No integrator. Writes ch13-annulus-pieces.gif and a still
ch13-annulus-pieces.png of the last frame.
"""

from __future__ import annotations

import io
import sys
from pathlib import Path

import numpy as np
from PIL import Image

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import Circle, Wedge  # noqa: E402

R = 1.0
R1, R2 = 5 * R / 4, 15 * R / 8
S = 2 * R1 / (R1 + R2)
T = (R1 + R2) / 2
NS = (3, 4, 5)
COL = {3: fs.PURPLE, 4: fs.ORANGE, 5: fs.BLUE}
STYLE = {3: (0, (1.5, 1.5)), 4: (0, (5, 2)), 5: "-"}


def parameters(N):
    """The recipe of exists_parameters; None when cos(pi/N) <= s, where it has no parameters."""
    kappa = np.cos(np.pi / N)
    if kappa <= S:
        return None
    c = R1 * (2 * S + kappa) / 3
    cp = R1 * (S + 2 * kappa) / 3
    eps_terms = ((R2 - R1) / 4, T * R1 * (kappa - S) / (3 * R2), (T * kappa - cp) / 2)
    eps = min(eps_terms)
    checks = {
        "0 < c < c'": 0 < c < cp,
        "r1^2 / r2 < c": R1 ** 2 / R2 < c,
        "c' < r1 kappa": cp < R1 * kappa,
        "r1 < t - eps": R1 < T - eps,
        "t + eps < r2": T + eps < R2,
        "r1^2 + eps r2 <= t c": R1 ** 2 + eps * R2 <= T * c + 1e-15,
        "c' < t kappa - eps": cp < T * kappa - eps,
    }
    assert all(checks.values()), checks
    return dict(kappa=kappa, c=c, cp=cp, eps=eps, eps_terms=eps_terms)


def u(N, k):
    a = 2 * np.pi * k / N
    return np.array([np.cos(a), np.sin(a)])


print(f"r1 = {R1}, r2 = {R2}, s = {S:.6f}, t = {T:.6f}, r1 s = {R1 * S:.6f} = r1^2/t = {R1**2 / T:.6f}")
for N in NS:
    print(f"N = {N}: cos(pi/N) = {np.cos(np.pi / N):.6f}", "> s" if np.cos(np.pi / N) > S else "<= s")
P5 = parameters(5)
assert parameters(3) is None and parameters(4) is None
print("N = 5: c = {c:.6f}, c' = {cp:.6f}, c/r1 = {a:.6f}, c'/r1 = {b:.6f}, eps = {eps:.6f}".format(
    a=P5["c"] / R1, b=P5["cp"] / R1, **P5))
print("eps terms", ["%.6f" % e for e in P5["eps_terms"]])
print("trisection: c/r1 - s = %.6f, c'/r1 - c/r1 = %.6f, kappa - c'/r1 = %.6f" % (
    P5["c"] / R1 - S, (P5["cp"] - P5["c"]) / R1, P5["kappa"] - P5["cp"] / R1))

# Grid for the uncovered set of the closed annulus.
G = np.linspace(-R2, R2, 361)
GX, GY = np.meshgrid(G, G)
RAD = np.hypot(GX, GY)
IN_ANN = (RAD >= R1) & (RAD <= R2)
for N in NS:
    best = np.max([GX * u(N, k)[0] + GY * u(N, k)[1] for k in range(N)], axis=0)
    gap = IN_ANN & (best <= R1 * S)
    print(f"N = {N}: uncovered grid points of the closed annulus: {int(gap.sum())}")


def q_curve(N, alpha):
    """max_k <x, u_k> / r1 for x = r1 dir(alpha) with 0 <= alpha <= 2 pi / N."""
    return np.cos(np.minimum(alpha, 2 * np.pi / N - alpha))


def draw_left(ax, N, alpha):
    ax.add_patch(Wedge((0, 0), R2, 0, 360, width=R2 - R1, facecolor=fs.PAPER_2, edgecolor="none"))
    best = np.max([GX * u(N, k)[0] + GY * u(N, k)[1] for k in range(N)], axis=0)
    gap = IN_ANN & (best <= R1 * S)
    if gap.any():
        ax.contourf(GX, GY, gap.astype(float), levels=[0.5, 1.5], colors=[fs.VERMILION], alpha=0.75)
    x = R1 * np.array([np.cos(alpha), np.sin(alpha)])
    kw = int(np.argmax([x @ u(N, k) for k in range(N)]))
    piece = IN_ANN & (GX * u(N, kw)[0] + GY * u(N, kw)[1] > R1 * S)
    ax.contourf(GX, GY, piece.astype(float), levels=[0.5, 1.5], colors=[fs.SKY], alpha=0.35)
    ax.add_patch(Circle((0, 0), R2, facecolor="none", edgecolor=fs.INK, lw=1.2))
    ax.add_patch(Circle((0, 0), R1, facecolor="none", edgecolor=fs.INK, lw=1.2))
    cd = R1 * S
    for k in range(N):
        uk = u(N, k)
        perp = np.array([-uk[1], uk[0]])
        a, b = np.sqrt(R1 ** 2 - cd ** 2), np.sqrt(R2 ** 2 - cd ** 2)
        for sgn in (1, -1):
            p0, p1 = cd * uk + sgn * a * perp, cd * uk + sgn * b * perp
            ax.plot([p0[0], p1[0]], [p0[1], p1[1]], color=fs.MUTED, lw=1.0)
        ax.plot(*(T * uk), "o", color=fs.INK, ms=4)
        if N == 5:
            ang = (2 * k + 1) * np.pi / N
            ax.plot(T * np.cos(ang), T * np.sin(ang), "o", mfc="white", mec=fs.INK, ms=4.5, mew=1.0)
    p = T * u(N, kw)
    ok = p @ x >= R1 ** 2
    ax.plot([p[0], x[0]], [p[1], x[1]], color=fs.GREEN if ok else fs.VERMILION, lw=2.0)
    ax.plot(*x, "o", color=fs.INK, ms=6)
    ax.text(x[0] * 0.80, x[1] * 0.80, "x", fontsize=11, ha="center", va="center")
    ax.text(T, -0.12, "t·u₀", fontsize=9.5, ha="center", va="top")
    ax.set_xlim(-2.0, 2.0)
    ax.set_ylim(-2.0, 2.0)
    ax.set_aspect("equal")
    ax.axis("off")
    ax.text(-2.0, 2.02, f"N = {N} pieces of 5/4 < |x| < 15/8", fontsize=10.5, va="bottom")
    note = ("vermilion: points beyond no chord\nblue: the piece beyond the chord nearest x" if N < 5 else
            "every point is beyond a chord;\nopen circles: transfer bumps θₖ")
    ax.text(-2.0, -2.02, note, fontsize=9, va="top", color=fs.MUTED)


def draw_right(ax, upto, zoom):
    """upto: dict N -> alpha reached; zoom in [0, 1]."""
    for N in NS:
        if N not in upto or (N < 5 and zoom > 0.25):
            continue
        al = np.union1d(np.linspace(0, upto[N], 4001), [a for a in (np.pi / N,) if a <= upto[N]])
        ax.plot(np.degrees(al), q_curve(N, al), color=COL[N], ls=STYLE[N], lw=1.8, label=f"N = {N}")
        ax.plot(np.degrees(upto[N]), q_curve(N, upto[N]), "o", color=COL[N], ms=5)
    ax.axhspan(0.0, S, color=fs.VERMILION, alpha=0.10, lw=0)
    ax.axhline(S, color=fs.INK, lw=1.0)
    if 5 in upto:
        for level in (P5["c"] / R1, P5["cp"] / R1, P5["kappa"]):
            ax.axhline(level, color=fs.MUTED, lw=0.8)
    # Zoom: the width shrinks geometrically, and each limit moves by the same fraction of its
    # way, so the dip at 36 degrees stays in view throughout.
    def limits(lo0, hi0, lo1, hi1):
        w0, w1 = hi0 - lo0, hi1 - lo1
        g = (w0 * (w1 / w0) ** zoom - w1) / (w0 - w1)
        return lo1 + (lo0 - lo1) * g, hi1 + (hi0 - hi1) * g
    x0, x1 = limits(0.0, 120.0, 35.3, 36.7)
    y0, y1 = limits(0.45, 1.02, 0.79725, 0.81175)
    cx, wx, cy, wy = (x0 + x1) / 2, x1 - x0, (y0 + y1) / 2, y1 - y0
    ax.set_xlim(x0, x1)
    ax.set_ylim(y0, y1)
    ax.set_xlabel("angle of x on the inner circle (degrees)")
    ax.set_ylabel("largest ⟨x, uₖ⟩ / r₁")
    xr = cx + wx / 2 - 0.02 * wx
    if zoom < 0.5:
        ax.text(xr, S - 0.012 * wy / 0.57, "s = r₁/t = 0.8: below, the segment\nfrom t·uₖ cuts the inner disc",
                fontsize=9, ha="right", va="top", color=fs.INK)
        ax.legend(loc="upper center", fontsize=9, ncol=3)
    elif zoom > 0.85:
        rows = [(S, f"s = {S:.4f}"), (P5["c"] / R1, f"c/r₁ = {P5['c'] / R1:.4f}"),
                (P5["cp"] / R1, f"c′/r₁ = {P5['cp'] / R1:.4f}"),
                (P5["kappa"], f"cos(π/5) = {P5['kappa']:.4f}")]
        for level, label in rows:
            ax.text(xr, level + 0.03 * wy, label, fontsize=9, ha="right", va="bottom")
        step = (P5["cp"] - P5["c"]) / R1
        ax.text(cx - wx / 2 + 0.03 * wx, S + 0.05 * wy,
                f"three equal steps of {step:.4f}\nε = t r₁(κ − s)/(3 r₂) = {P5['eps']:.4f}",
                fontsize=9.5, va="bottom")
    ax.set_title("x on the inner circle |x| = r₁", fontsize=10)


def frame(N, alpha, upto, zoom):
    fig = plt.figure(figsize=(fs.WIDTH, 4.5))
    axl = fig.add_axes([0.0, 0.08, 0.46, 0.84])
    axr = fig.add_axes([0.575, 0.14, 0.41, 0.74])
    draw_left(axl, N, alpha)
    draw_right(axr, upto, zoom)
    return fig


SWEEP = 14
ZOOM = 12
plan = []
done = {}
for N in NS:
    for a in np.linspace(0, 2 * np.pi / N, SWEEP):
        plan.append((N, a, {**done, N: a}, 0.0))
    done[N] = 2 * np.pi / N
for z in np.linspace(0, 1, ZOOM + 1)[1:]:
    plan.append((5, np.pi / 5, dict(done), z ** 0.8))

rgb = []
durations = []
for i, (N, a, upto, z) in enumerate(plan):
    fig = frame(N, a, upto, z)
    fs.check_no_dashes(fig)
    buf = io.BytesIO()
    fig.savefig(buf, format="png", dpi=80, facecolor="white")
    plt.close(fig)
    buf.seek(0)
    rgb.append(Image.open(buf).convert("RGB"))
    end_of_sweep = i < len(plan) - ZOOM and (i + 1) % SWEEP == 0
    durations.append(700 if end_of_sweep else 100)
durations[-1] = 1800
# One median cut palette for all frames, from every fourth frame and a swatch of each line
# colour, so that thin coloured lines keep their colour.
w, h = rgb[0].size
sample = rgb[::4]
sheet = Image.new("RGB", (w, h * len(sample) + 24 * 8), "white")
for j, im in enumerate(sample):
    sheet.paste(im, (0, j * h))
for j, colour in enumerate((fs.BLUE, fs.ORANGE, fs.GREEN, fs.VERMILION, fs.PURPLE, fs.SKY, fs.INK, "#ffffff")):
    sheet.paste(Image.new("RGB", (w, 24), colour), (0, h * len(sample) + 24 * j))
palette = sheet.quantize(colors=64, method=Image.MEDIANCUT)
entries = palette.getpalette()
for j in range(len(entries) // 3):            # the page stays pure white
    if min(entries[3 * j:3 * j + 3]) >= 247:
        entries[3 * j:3 * j + 3] = [255, 255, 255]
palette = Image.new("P", (1, 1))
palette.putpalette(entries)
frames = [im.quantize(palette=palette, dither=Image.Dither.NONE) for im in rgb]
out = fs.ASSETS / "ch13-annulus-pieces.gif"
frames[0].save(out, save_all=True, append_images=frames[1:], duration=durations, loop=0, optimize=True)
print("frames", len(frames), "gif bytes", out.stat().st_size)
N, a, upto, z = plan[-1]
print(fs.save(frame(N, a, upto, z), "ch13-annulus-pieces.png"))
