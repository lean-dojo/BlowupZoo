"""The Poisson tilt of the loop of NS paper Lemma C.1, used in Lemma 4.11.

The shear ratio is moved around the loop by t(theta) = t_s + (d0/p2) (K_q(theta) - 1), with the
Poisson kernel K_q(theta) = (1 - q^2)/(1 - 2 q cos theta + q^2), the radius q = p2 r/L and
L = sqrt(2 d0^2 + p2^2 r^2), where r is the signed root of the required variance
(Lean: NavierStokes.SmoothLoop.poissonTilt, written as
t_s + (2 d0 r/L) (cos theta - q)/(1 - 2 q cos theta + q^2)).
Lean proves that its mean is t_s (NavierStokes.SmoothLoop.poissonTilt_mean), that its variance is
r^2 (NavierStokes.SmoothLoop.poissonTilt_variance) and that p2 (t - t_s) stays above -d0
(NavierStokes.SmoothLoop.poissonTilt_projection).
Left: t - t_s over one period for d0 = p2 = 1 and three roots r, with the floor -d0/p2.
Right: the variance 2 q^2/(1 - q^2), in units of (d0/p2)^2, against q, with the radii of the three
curves on the left. The script checks the mean, the variance and the floor of each curve by
quadrature before drawing it.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

theta = np.linspace(0, 2 * np.pi, 721)


def tilt(r: float, d0: float = 1.0, p2: float = 1.0):
    """The radius q and the values of t - t_s on the grid `theta`."""
    scale = np.sqrt(2 * d0 ** 2 + (p2 * r) ** 2)
    q = p2 * r / scale
    return q, 2 * d0 * r / scale * (np.cos(theta) - q) / (1 - 2 * q * np.cos(theta) + q ** 2)


def main():
    fs.setup()
    fig, (ax1, ax2) = fs.figure(3.6, ncols=2)
    marks = []
    for r, col, ls in [(0.5, fs.BLUE, "-"), (1.0, fs.ORANGE, "--"), (2.0, fs.GREEN, "-.")]:
        q, t = tilt(r)
        mean = np.trapezoid(t, theta) / (2 * np.pi)
        variance = np.trapezoid(t ** 2, theta) / (2 * np.pi)
        assert abs(mean) < 1e-12 and abs(variance - r ** 2) < 1e-10 and t.min() > -1.0
        ax1.plot(theta / (2 * np.pi), t, color=col, ls=ls, label=rf"$r = {r:g}$")
        marks.append((q, r, col))
        print(r, q, mean, variance, t.min())
    ax1.axhline(0, color=fs.INK, lw=0.8)
    ax1.axhline(-1, color=fs.MUTED, ls=":", lw=1.3, label=r"floor $-d_0/p_2$")
    ax1.set_xlabel(r"$\theta'/2\pi$")
    ax1.set_ylabel(r"$t - t_s$")
    ax1.set_title("Tilted loops of the shear ratio")
    ax1.legend(loc="upper center", fontsize=8.5)
    q = np.linspace(0, 0.9, 300)
    ax2.plot(q, 2 * q ** 2 / (1 - q ** 2), color=fs.VERMILION, label=r"$2q^2/(1 - q^2)$")
    for qm, r, col in marks:
        ax2.plot([qm], [r ** 2], marker="o", ls="none", color=col, markeredgecolor="white",
                 markeredgewidth=1.0, markersize=7.5, zorder=3)
        ax2.annotate(rf"$r = {r:g}$", (qm, r ** 2), textcoords="offset points", xytext=(-8, 5),
                     ha="right", fontsize=9)
    ax2.set_xlabel(r"radius $q$")
    ax2.set_ylabel(r"variance, in units of $(d_0/p_2)^2$")
    ax2.set_title("Variance of the tilt")
    ax2.legend(loc="upper left")
    fig.tight_layout()
    fs.save(fig, "ch21-loop.png")


if __name__ == "__main__":
    main()
