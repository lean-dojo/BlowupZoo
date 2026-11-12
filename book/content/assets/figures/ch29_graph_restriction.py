"""Lifting the phase to an independent angle and restricting to the physical graph.

Left: a lifted coefficient a(y, theta) = chi_1(y) f'(theta) on [-1/2, 1/2] x T, where f is the Lean
profile Euler.PeriodicProfile.profile delta t = arctan(sin t / (1 + delta - cos t)), whose derivative
is ((1 + delta) cos t - 1)/((1 + delta)^2 - 2 (1 + delta) cos t + 1), with f'(0) = 1/delta
(profile_deriv_zero) and f' >= -1 (profile_deriv_lower).  Here delta = 1/4.  The black lines are
the physical phase graph theta = k y (mod 2 pi) of Section 3.2 in the Euler paper, for one line of
labels y = (s, 0, 0) and m0 = e1.

Right: the graph restriction a(y, k y), the leading gradient profile of (3.13).  As k grows, the
restriction samples the same lifted function along ever steeper lines; the lifted coefficients
and their derivative bounds do not depend on k, which is why the expansion (3.34) is built on
R^3 x T before restriction.

Writes ch29-graph-restriction.gif (50 frames) and the key frame ch29-graph-restriction.png.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.animation import FuncAnimation, PillowWriter  # noqa: E402

DELTA = 0.25


def fprime(t, d=DELTA):
    return ((1 + d) * np.cos(t) - 1) / ((1 + d) ** 2 - 2 * (1 + d) * np.cos(t) + 1)


def chi1(s):
    z = np.asarray(s, float) / 0.5
    out = np.zeros_like(z)
    inside = np.abs(z) < 1
    out[inside] = np.exp(1 - 1 / (1 - z[inside] ** 2))
    return out


ys = np.linspace(-0.5, 0.5, 160)
th = np.linspace(-np.pi, np.pi, 160)
YY, TT = np.meshgrid(ys, th)
LIFT = chi1(YY) * fprime(TT)
yfine = np.linspace(-0.5, 0.5, 3000)


def build():
    fig = plt.figure(figsize=(fs.WIDTH, 4.0))
    ax = fig.add_axes([0.07, 0.14, 0.36, 0.7])
    bx = fig.add_axes([0.52, 0.14, 0.46, 0.7])
    ax.imshow(LIFT, extent=[ys[0], ys[-1], th[0], th[-1]], origin="lower", aspect="auto",
              cmap="PuOr_r", vmin=-1 / DELTA, vmax=1 / DELTA, interpolation="bilinear")
    ax.grid(False)
    ax.set_xlabel("label $s$")
    ax.set_ylabel(r"angle $\theta$")
    ax.set_title(r"(a) lifted coefficient on $\mathbb{R}\times\mathbb{T}$" + "\n"
                 + r"black: the graph $\theta = ks$ mod $2\pi$", fontsize=10.5)
    lines, = ax.plot([], [], color=fs.BLACK, lw=1.2)
    ax.set_xlim(-0.5, 0.5); ax.set_ylim(-np.pi, np.pi)
    curve, = bx.plot([], [], color=fs.BLUE, lw=1.1)
    bx.set_xlim(-0.5, 0.5)
    bx.set_ylim(-1.5, 1 / DELTA + 0.4)
    bx.axhline(1 / DELTA, color=fs.GREEN, lw=0.9, ls=":")
    bx.axhline(-1, color=fs.VERMILION, lw=0.9, ls=":")
    bx.text(0.49, 1 / DELTA + 0.1, r"$1/\delta = 4$", ha="right", va="bottom", fontsize=9,
            color=fs.GREEN)
    bx.text(0.49, -1.1, r"floor $-1$", ha="right", va="top", fontsize=9, color=fs.VERMILION)
    bx.set_xlabel("label $s$")
    title = bx.set_title("", fontsize=10.5)

    def draw(k):
        seg_y, seg_t = [], []
        wrapped = (k * yfine + np.pi) % (2 * np.pi) - np.pi
        jumps = np.where(np.abs(np.diff(wrapped)) > np.pi)[0]
        prev = 0
        for j in list(jumps) + [len(yfine) - 1]:
            seg_y += list(yfine[prev:j + 1]) + [np.nan]
            seg_t += list(wrapped[prev:j + 1]) + [np.nan]
            prev = j + 1
        lines.set_data(seg_y, seg_t)
        curve.set_data(yfine, chi1(yfine) * fprime(k * yfine))
        title.set_text("(b) restriction to the graph\n" + rf"$a(s, ks)$ with $k = {k:.1f}$")
        return lines, curve, title

    return fig, draw


if __name__ == "__main__":
    fs.setup()
    ks = np.geomspace(3, 60, 50)
    fig, draw = build()
    anim = FuncAnimation(fig, lambda i: draw(ks[i]), frames=len(ks))
    anim.save(fs.ASSETS / "ch29-graph-restriction.gif", writer=PillowWriter(fps=10), dpi=100)
    plt.close(fig)
    fig, draw = build()
    draw(20.0)
    fs.save(fig, "ch29-graph-restriction.png")
    t = np.linspace(-np.pi, np.pi, 200001)
    print("f'(0)", fprime(0.0), "min", fprime(t).min(), "mean", fprime(t).mean())
