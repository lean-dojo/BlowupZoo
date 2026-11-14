"""The growth rate of a plane-wave layer against the tilt of its wave vector.

Data: the amplitude generator of BoussinesqBlowup.Layer.Objects, sigma times ampGen a b, which is
the matrix [[0, a], [b, 0]] acting on the normalized amplitudes, with
a = aCoef = -<perp xi, G> / (|xi|^2 A_flat), b = bCoef = xi_0 (the horizontal component) and
sigma = sqrt(kappa A_flat), A_flat = |G|. The largest real eigenvalue is sigma sqrt(ab) when
ab > 0 and 0 otherwise. It is computed here with numpy.linalg.eigvals over a sweep of the
wave-vector angle phi, for gradients G at angle gamma. The rate is divided by sqrt(kappa |G|),
so the figure holds for every kappa and |G|. The closed form is
sqrt(max(0, -sin(gamma - phi) cos(phi))), with maximum sqrt((1 - sin gamma) / 2).
"""

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

KAPPA, GNORM = 1.0, 1.0
SIGMA = np.sqrt(KAPPA * GNORM)


def perp(v):
    return np.array([-v[1], v[0]])


def rate(phi, gamma):
    xi = np.array([np.cos(phi), np.sin(phi)])
    G = GNORM * np.array([np.cos(gamma), np.sin(gamma)])
    a = -(perp(xi) @ G) / ((xi @ xi) * GNORM)
    b = xi[0]
    ev = np.linalg.eigvals(SIGMA * np.array([[0.0, a], [b, 0.0]]))
    return max(0.0, ev.real.max())


phis = np.linspace(-np.pi / 2, np.pi / 2, 721)
fs.setup()
fig = fs.plt.figure(figsize=(fs.WIDTH, 4.0))
ax = fig.add_axes([0.08, 0.14, 0.62, 0.76])
cases = [(-90, "G points down (warm below)", fs.VERMILION), (-45, "G at −45°", fs.ORANGE),
         (0, "G horizontal", fs.GREEN), (45, "G at 45°", fs.SKY), (90, "G points up (warm above)", fs.BLUE)]
for deg, label, colour in cases:
    gam = np.radians(deg)
    r = np.array([rate(p, gam) for p in phis]) / np.sqrt(KAPPA * GNORM)
    closed = np.sqrt(np.maximum(0.0, -np.sin(gam - phis) * np.cos(phis)))
    assert np.allclose(r, closed, atol=1e-6)
    ax.plot(np.degrees(phis), r, color=colour, lw=1.6, label=label)
    k = r.argmax()
    if r[k] > 0:
        ax.plot(np.degrees(phis[k]), r[k], "o", color=colour, ms=4)
    print(deg, "max", round(r.max(), 4), "at phi", round(np.degrees(phis[k]), 2),
          "closed form", round(np.sqrt((1 - np.sin(gam)) / 2), 4))
ax.axhline(1.0, color=fs.MUTED, lw=0.9, ls=(0, (4, 3)))
ax.text(88, 1.02, "√(κ|G|)", ha="right", va="bottom", fontsize=9, color=fs.MUTED)
ax.set_xlim(-90, 90)
ax.set_ylim(0, 1.15)
ax.set_xticks([-90, -45, 0, 45, 90])
ax.set_xlabel("angle φ of the wave vector ξ from the horizontal (degrees)")
ax.set_ylabel("growth rate / √(κ|G|)")
ax.legend(fontsize=8.5, loc="upper left", bbox_to_anchor=(1.02, 1.0), frameon=False)
fig.text(0.72, 0.3, "0° : vertical stripes\n±90° : horizontal stripes", fontsize=8.5, color=fs.MUTED)
fs.save(fig, "ch03-growth-rate.png")
