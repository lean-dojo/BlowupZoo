"""The initial temperature of the affine core theorem for three values of A0.

Data: AffineCore.External.thetaIn A0 chi0 x = -(A0 / N0) sin(N0 x1) chi0(x) with
N0 = datumN0 A0 = ceil(sqrt(A0) / 2) (ComparatorChallenges.AffineCore, where the Lean `x 1` is the vertical coordinate x1;
coordinates are numbered from 0 as in the source). The statement allows any
radial smooth compactly supported cutoff equal to 1 on the open ball of radius 2 (IsRadialCutoff).
The figure uses one such cutoff, chi0(x) = 1 - flatStep(|x| - 2), with flatStep the smooth step of
BoussinesqBlowup.Reduced (the normalized integral of exp(-1/(y(1-y))) from 0 to the clamp of its
argument to [0, 1]). The dashed circle has radius 2. The small disk is where the datum is within
one percent of the affine function -A0 x1, that is where sin(y)/y >= 0.99 with y = N0 x1, which
holds for |y| <= 0.2453 (solved here by bisection).
"""

import math
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

# flatStep as a table: cumulative trapezoid of exp(-1/(y(1-y))) on [0, 1].
Y = np.linspace(0.0, 1.0, 20001)
with np.errstate(divide="ignore"):
    B = np.where((Y > 0) & (Y < 1), np.exp(-1.0 / (Y * (1.0 - Y))), 0.0)
CUM = np.concatenate([[0.0], np.cumsum((B[1:] + B[:-1]) / 2 * np.diff(Y))])
CUM /= CUM[-1]


def flat_step(x):
    return np.interp(np.clip(x, 0.0, 1.0), Y, CUM)


def chi0(r):
    return 1.0 - flat_step(r - 2.0)


def n0(a0: float) -> int:
    return math.ceil(math.sqrt(a0) / 2)


def theta_in(a0, x1, x2):
    n = n0(a0)
    return -(a0 / n) * np.sin(n * x2) * chi0(np.hypot(x1, x2))


# one percent radius in y = N0 x1 (the vertical coordinate)
lo, hi = 1e-6, 1.0
for _ in range(80):
    mid = (lo + hi) / 2
    lo, hi = (mid, hi) if math.sin(mid) / mid >= 0.99 else (lo, mid)
Y1 = lo
print(f"sin(y)/y >= 0.99 for |y| <= {Y1:.4f}")

fs.setup()
fig = fs.plt.figure(figsize=(fs.WIDTH, 5.6))
A0S = [1, 16, 100]
g = np.linspace(-3.4, 3.4, 681)
X1, X2 = np.meshgrid(g, g)
cmap = fs.plt.get_cmap("RdBu_r")
for k, a0 in enumerate(A0S):
    n = n0(a0)
    ax = fig.add_axes([0.04 + k * 0.325, 0.36, 0.28, 0.56])
    th = theta_in(a0, X1, X2)
    lim = a0 / n
    ax.imshow(th, extent=(g[0], g[-1], g[0], g[-1]), origin="lower", cmap=cmap, vmin=-lim, vmax=lim)
    t = np.linspace(0, 2 * np.pi, 400)
    ax.plot(2 * np.cos(t), 2 * np.sin(t), ls=(0, (4, 3)), color=fs.INK, lw=0.9)
    r1 = Y1 / n
    ax.plot(r1 * np.cos(t), r1 * np.sin(t), color=fs.INK, lw=1.2)
    ax.annotate("", xy=(0, -0.9), xytext=(0, 0),
                arrowprops=dict(arrowstyle="-|>", color=fs.INK, lw=1.3))
    ax.grid(False)
    ax.set_xticks([-3, 0, 3])
    ax.set_yticks([-3, 0, 3])
    ax.set_title(f"A₀ = {a0}, N₀ = {n}\nsupremum A₀/N₀ = {lim:g}, |∇θ(0)| = {a0}", fontsize=9.5)
    ax.set_xlabel("x₀", fontsize=9)
    if k == 0:
        ax.set_ylabel("x₁ (buoyancy acts upward)", fontsize=9)
    print(a0, n, "one percent disk radius", round(r1, 4))

# profiles along the vertical axis, normalized by A0
ax = fig.add_axes([0.08, 0.07, 0.88, 0.2])
s = np.linspace(-3.4, 3.4, 2001)
for a0, colour in zip(A0S, [fs.BLUE, fs.GREEN, fs.VERMILION]):
    ax.plot(s, theta_in(a0, 0 * s, s) / a0, color=colour, lw=1.4, label=f"A₀ = {a0}")
ax.plot(s, -s, color=fs.MUTED, lw=0.9, ls=(0, (4, 3)), label="affine −x₁")
ax.set_ylim(-1.2, 1.2)
ax.set_xlim(s[0], s[-1])
ax.set_xlabel("x₁ on the vertical axis x₀ = 0", fontsize=9)
ax.set_ylabel("θ(0, x) / A₀", fontsize=9)
ax.legend(fontsize=8, ncol=4, loc="upper right", frameon=False)
fs.save(fig, "ch01-datum.png")
