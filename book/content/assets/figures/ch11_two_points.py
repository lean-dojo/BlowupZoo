"""Figure 11.2: the two-point argument of readout_grad.

During stage k the temperature near the origin is a sum of layers. The parked layers 0 to k give a
gradient a at the origin and a' at the point x_h = (pi / |xi|^2) xi, with |a' - a| at most
1e-2 A_k (parked_sum_two_points). The growing layer k + 1 is a wave with wave vector xi. Its
gradient is within E of +b at the origin and within E of -b at x_h, where b = Theta xi and
E <= 1e-4 A_(k+1) + 1e-3 A_k (growing_site_grad_two_points, readout_errors_small). Summing the two
points cancels b, so |grad theta(0)| + |grad theta(x_h)| >= 2|a| - |a' - a| - 2E >= 1.97 A_k when
A_(k+1) < 3 A_k (the case in the proof of readout_grad where the origin alone may fail).

Data sources, all in BoussinesqBlowup/SolutionConstruction/Readout/Gradient.lean: readout_grad,
parked_site_grad, parked_sum_two_points, growing_site_grad_two_points, readout_errors_small. The
fields drawn are synthetic: one slow parked wave with gradient a of size A_k = 1 at the origin, one
fast growing wave of amplitude A_(k+1) = 0.9 A_k whose gradient at the origin nearly cancels a, and
a small fast perturbation of gradient size 1.3e-3 A_k, the size of E allowed by
readout_errors_small.
"""

from __future__ import annotations

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.colors import LinearSegmentedColormap  # noqa: E402

AK = 1.0
A1 = 0.9 * AK
E_SIZE = 1.3e-3 * AK
PARK_SHIFT = 1e-2 * AK


def rot(v: np.ndarray, deg: float) -> np.ndarray:
    t = np.deg2rad(deg)
    return np.array([np.cos(t) * v[0] - np.sin(t) * v[1], np.sin(t) * v[0] + np.cos(t) * v[1]])


def main() -> None:
    ahat = np.array([0.8, 0.6])
    a_vec = AK * ahat
    u = rot(-ahat, 20.0)
    kxi = 7.0
    xi = kxi * u
    theta_amp = A1 / kxi                   # Theta, so |Theta xi| = A_(k+1)
    xip = 0.2 * ahat                       # slow parked wave vector
    xin = 23.0 * rot(ahat, 61.0)           # fast perturbation
    pert_amp = E_SIZE / np.linalg.norm(xin)

    def theta(x, y):
        return (AK / np.linalg.norm(xip) * np.sin(xip[0] * x + xip[1] * y)
                + theta_amp * np.sin(xi[0] * x + xi[1] * y)
                + pert_amp * np.sin(xin[0] * x + xin[1] * y))

    def grad(x, y):
        gp = AK / np.linalg.norm(xip) * np.cos(xip[0] * x + xip[1] * y) * xip
        gg = theta_amp * np.cos(xi[0] * x + xi[1] * y) * xi
        gn = pert_amp * np.cos(xin[0] * x + xin[1] * y) * xin
        return gp + gg + gn, gp, gg

    xh = np.pi / kxi ** 2 * xi
    g0, a0, b0 = grad(0.0, 0.0)
    g1, a1, b1 = grad(*xh)
    print(f"|grad at 0| = {np.linalg.norm(g0):.3f}, |grad at x_h| = {np.linalg.norm(g1):.3f}, "
          f"sum = {np.linalg.norm(g0) + np.linalg.norm(g1):.3f}, |a' - a| = {np.linalg.norm(a1 - a0):.2e}")

    fig, axes = plt.subplots(1, 3, figsize=(fs.WIDTH, 3.5),
                             gridspec_kw={"width_ratios": [1.1, 1.0, 1.1]})

    ax = axes[0]
    lo, hi = -0.6, 0.6
    gx = np.linspace(lo, hi, 400)
    X, Y = np.meshgrid(gx, gx)
    cp = AK / np.linalg.norm(xip) * np.cos(xip[0] * X + xip[1] * Y)
    cg = theta_amp * np.cos(xi[0] * X + xi[1] * Y)
    cn = pert_amp * np.cos(xin[0] * X + xin[1] * Y)
    G = np.hypot(cp * xip[0] + cg * xi[0] + cn * xin[0], cp * xip[1] + cg * xi[1] + cn * xin[1])
    cmap = LinearSegmentedColormap.from_list("wb", ["white", fs.SKY, fs.BLUE])
    ax.imshow(G, origin="lower", extent=(lo, hi, lo, hi), cmap=cmap, vmin=0, vmax=G.max())
    ax.plot([0, xh[0]], [0, xh[1]], color=fs.INK, lw=1.4)
    for p, name, off in [((0.0, 0.0), "0", (0.04, 0.03)), (xh, "x_h", (0.04, -0.08))]:
        ax.plot(*p, "o", color=fs.VERMILION, ms=5)
        ax.text(p[0] + off[0], p[1] + off[1], name, fontsize=10, color=fs.INK)
    ax.set_xlim(lo, hi)
    ax.set_ylim(lo, hi)
    ax.set_aspect("equal")
    ax.grid(False)
    ax.set_xticks([])
    ax.set_yticks([])
    ax.set_title("(a) gradient size near the origin")

    ax = axes[1]
    b = A1 * u
    origin = np.zeros(2)

    def arrow(start, vec, col, lw=1.8, ls="-"):
        ax.annotate("", xy=start + vec, xytext=start,
                    arrowprops=dict(arrowstyle="-|>", color=col, lw=lw, linestyle=ls,
                                    shrinkA=0, shrinkB=0))

    def perp(v):
        return np.array([-v[1], v[0]]) / np.linalg.norm(v)

    arrow(origin, a_vec, fs.BLUE)
    ax.text(*(0.55 * a_vec + 0.09 * perp(a_vec)), "a", color=fs.BLUE, fontsize=11, ha="center")
    arrow(a_vec, b, fs.ORANGE)
    ax.text(*(a_vec + 0.5 * b + 0.15 * perp(b)), "+b", color=fs.ORANGE, fontsize=11, ha="center")
    arrow(a_vec, -b, fs.ORANGE, ls="--")
    ax.text(*(a_vec - 0.5 * b - 0.13 * perp(b)), "-b", color=fs.ORANGE, fontsize=11, ha="center")
    arrow(origin, a_vec + b, fs.GREEN, lw=2.2)
    arrow(origin, a_vec - b, fs.GREEN, lw=2.2)
    ax.text(*(a_vec - b + np.array([-0.1, 0.1])), "at x_h: a' - b", color=fs.GREEN, fontsize=9,
            ha="right")
    ax.text(*(a_vec + b + np.array([0.08, -0.12])), "at 0: a + b", color=fs.GREEN, fontsize=9)
    rad = PARK_SHIFT + 2 * E_SIZE
    for c in (a_vec + b, a_vec - b):
        ax.add_patch(plt.Circle(c, rad, fill=False, color=fs.MUTED, lw=0.8))
    ax.plot(0, 0, "o", color=fs.INK, ms=3)
    ax.set_xlim(-0.3, 2.1)
    ax.set_ylim(-0.45, 1.75)
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_title("(b) b cancels in the sum")

    ax = axes[2]
    s = np.linspace(0, 1, 400)
    sizes = [np.linalg.norm(grad(*(si * xh))[0]) for si in s]
    ax.plot(s, sizes, color=fs.GREEN)
    ax.plot([0, 1], [sizes[0], sizes[-1]], "o", color=fs.INK, ms=5)
    ax.axhline(0.5 * AK, color=fs.VERMILION, ls="--", lw=1.2)
    ax.text(0.5, 0.5 * AK + 0.04, "A_k / 2, the claimed lower bound", color=fs.VERMILION,
            fontsize=8, ha="center")
    ax.set_xticks([0, 1])
    ax.set_xticklabels(["0", "x_h"])
    ax.set_xlabel("position on the segment")
    ax.set_ylabel("gradient size, in units of A_k")
    ax.set_ylim(0, 2.1)
    ax.set_title("(c) along the segment")
    fig.tight_layout()
    print(fs.save(fig, "ch11-two-points.png"))


if __name__ == "__main__":
    main()
