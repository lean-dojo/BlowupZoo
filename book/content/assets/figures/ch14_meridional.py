"""Figure 14.1: the ring, its meridional half-plane and the planar coordinates on it.

Schematic. The geometry is the one the ring design uses:
* EulerBlowup.Ring.RingGeom (Geometry/Objects.lean): ring radius r0, height z0, core radius R0 with
  R0 <= r0 / 4 and 1 <= R0, so r0 >= 4; the torus is the closed ball of radius R0 around the ring
  centre in the coordinates x = merid(y) = (y_2 - z0, cylR y - r0), slot 0 the height z and slot 1
  the radius r.
* EulerBlowup.Ring.SolutionConstruction.ringDesignExists
  (SolutionConstruction/TimeRegularity/Design.lean) builds the geometry with z0 = 0 and
  R0 = 1 for every r0 >= 4; the picture uses r0 = 4.
* The centrifugal acceleration u_phi^2 / r = Gamma^2 / r^3 points along +r; its meridional curl is
  the torque r^-3 d_z(Gamma^2) of EulerBlowup.Ring.torque.
The left panel is an oblique projection of the torus (tilt 22 degrees), drawn as a wire frame.
"""

from __future__ import annotations

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import Circle, Polygon  # noqa: E402

R0_RING = 4.0   # r0
R_CORE = 1.0    # R0
TILT = np.deg2rad(22.0)


def project(X, Y, Z):
    """Oblique view: the image x is X, the image y mixes height and depth."""
    return X, Z * np.cos(TILT) + Y * np.sin(TILT)


fig = plt.figure(figsize=(fs.WIDTH, 4.3))
axL = fig.add_axes([0.0, 0.02, 0.5, 0.96])
axR = fig.add_axes([0.53, 0.02, 0.47, 0.96])
for ax in (axL, axR):
    ax.set_aspect("equal")
    ax.axis("off")
    ax.grid(False)

# Left: the torus in space.
theta = np.linspace(0, 2 * np.pi, 200)
for phi in np.linspace(0, 2 * np.pi, 25)[:-1]:
    rr = R0_RING + R_CORE * np.cos(theta)
    zz = R_CORE * np.sin(theta)
    x, y = project(rr * np.cos(phi), rr * np.sin(phi), zz)
    axL.plot(x, y, color=fs.LINE, lw=0.8, zorder=1)
for th in (0.0, np.pi / 2, np.pi, 3 * np.pi / 2):
    phis = np.linspace(0, 2 * np.pi, 300)
    rr = R0_RING + R_CORE * np.cos(th)
    x, y = project(rr * np.cos(phis), rr * np.sin(phis), np.full_like(phis, R_CORE * np.sin(th)))
    axL.plot(x, y, color=fs.MUTED, lw=0.9, zorder=1)
# Ring centre circle.
phis = np.linspace(0, 2 * np.pi, 300)
x, y = project(R0_RING * np.cos(phis), R0_RING * np.sin(phis), 0 * phis)
axL.plot(x, y, color=fs.BLUE, lw=1.4, ls="--", zorder=2)
# The symmetry axis.
xa, ya = project(np.array([0.0, 0.0]), np.array([0.0, 0.0]), np.array([-2.6, 4.4]))
axL.plot(xa, ya, color=fs.INK, lw=1.4, zorder=3)
axL.text(0.15, ya[1], "symmetry axis", fontsize=9.5, va="top")
# The meridional half plane phi = 0 (Y = 0, X > 0).
corners = [project(0, 0, -2.2), project(6.2, 0, -2.2), project(6.2, 0, 2.2), project(0, 0, 2.2)]
axL.add_patch(Polygon(corners, closed=True, facecolor=fs.SKY, alpha=0.18, edgecolor=fs.SKY, lw=1.0,
                      zorder=0))
cx, cy = project(R0_RING + R_CORE * np.cos(theta), 0 * theta, R_CORE * np.sin(theta))
axL.fill(cx, cy, color=fs.ORANGE, alpha=0.55, zorder=4)
axL.plot(cx, cy, color=fs.VERMILION, lw=1.2, zorder=4)
axL.text(6.25, project(6.2, 0, 2.2)[1] - 0.1, "meridional\nhalf plane", fontsize=9.5, va="top")
axL.text(-5.9, -3.2, "the ring: a torus around the axis", fontsize=10)
axL.set_xlim(-6.2, 8.0)
axL.set_ylim(-3.6, 4.3)

# Right: the meridional half plane with z across and r up.
axR.set_xlim(-3.6, 3.9)
axR.set_ylim(-0.9, 6.3)
axR.plot([-3.3, 3.3], [0, 0], color=fs.INK, lw=2.0)
axR.text(-3.3, -0.35, "axis r = 0", fontsize=9.5, va="top")
axR.annotate("", xy=(3.6, 0), xytext=(3.3, 0), arrowprops=dict(arrowstyle="-|>", color=fs.INK))
axR.text(3.62, 0.08, "z", fontsize=10)
axR.annotate("", xy=(-3.3, 6.1), xytext=(-3.3, 0), arrowprops=dict(arrowstyle="-|>", color=fs.INK))
axR.text(-3.2, 6.05, "r", fontsize=10)
axR.add_patch(Circle((0, R0_RING), R_CORE, facecolor=fs.ORANGE, alpha=0.35, edgecolor=fs.VERMILION,
                     lw=1.2))
axR.add_patch(Circle((0, R0_RING), R_CORE / 2, facecolor="none", edgecolor=fs.VERMILION, lw=0.9,
                     ls=":"))
axR.plot([0], [R0_RING], "o", color=fs.INK, ms=4)
fs.arrow(axR, (0, R0_RING), (0.95, R0_RING), color=fs.BLUE, linewidth=1.4, shrink=0)
fs.arrow(axR, (0, R0_RING), (0, R0_RING + 0.95), color=fs.BLUE, linewidth=1.4, shrink=0)
axR.text(1.0, R0_RING - 0.05, "x₀ = z", color=fs.BLUE, fontsize=10, va="top")
axR.text(0.1, R0_RING + 0.98, "x₁ = r − r₀", color=fs.BLUE, fontsize=10)
axR.text(-1.1, R0_RING - 0.05, "centre\n(z, r) = (0, r₀)", fontsize=9.5, ha="right", va="center")
axR.text(1.1, R0_RING + 0.55, "torus |x| ≤ R₀", fontsize=9.5, color=fs.VERMILION)
axR.text(0.3, R0_RING - 1.45, "background swirl constant\ninside the dotted circle |x| ≤ R₀/2", fontsize=9, color=fs.MUTED,
         ha="center", va="top")
fs.arrow(axR, (2.6, 1.0), (2.6, 2.3), color=fs.GREEN, linewidth=1.6)
axR.text(2.72, 1.1, "centrifugal push\nΓ²/r³ along +r", fontsize=9.5, color=fs.GREEN)
fs.arrow(axR, (-2.95, 0), (-2.95, R0_RING), color=fs.MUTED, linewidth=0.9, style="<|-|>")
axR.text(-2.85, 1.6, "r₀ = 4", fontsize=9.5, ha="left", color=fs.MUTED)
axR.text(-2.9, 5.75, "R₀ = 1 ≤ r₀/4", fontsize=9.5, color=fs.MUTED)

print(fs.save(fig, "ch14-meridional.png"))
