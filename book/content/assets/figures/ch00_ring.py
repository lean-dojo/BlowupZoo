"""A smoke ring with its meridional half-plane, and the planar picture drawn inside that plane.

A schematic with no data. The geometry follows EulerBlowup.Ring and EulerBlowup.Ring3D: the flow
is axisymmetric about the vertical axis, a point is described by its height z and its distance r
from the axis, the swirl is Gamma = r u_theta, and the planar construction runs in the (z, r)
half-plane around a node at distance r0 from the axis, with Gamma playing the temperature.
`EulerBlowup.Ring.merid` sends a point to (z - z0, r - r0), so the planar vertical coordinate x 1 is
the distance from the axis: outward plays up. A parked layer depends on x 1 only, so its stripes are
drawn as level lines of r, circles around the axis.
"""

import math
import sys
from pathlib import Path

import numpy as np
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyArrowPatch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
fig = plt.figure(figsize=(fs.WIDTH, 4.2))
ax = fig.add_axes([0.0, 0.0, 0.52, 1.0], projection="3d")
R0, a = 1.0, 0.33
u = np.linspace(0.35, 2 * math.pi - 0.35, 120)       # leave a wedge open at angle 0
v = np.linspace(0, 2 * math.pi, 60)
U, V = np.meshgrid(u, v)
X = (R0 + a * np.cos(V)) * np.cos(U)
Y = (R0 + a * np.cos(V)) * np.sin(U)
Z = a * np.sin(V)
ax.plot_surface(X, Y, Z, color=fs.SKY, alpha=0.55, linewidth=0, antialiased=True, shade=True)
# The meridional half-plane at angle 0: points (r, 0, z) with r >= 0.
rr, zz = np.meshgrid(np.linspace(0, 1.6, 2), np.linspace(-0.6, 0.6, 2))
ax.plot_surface(rr, 0 * rr, zz, color=fs.ORANGE, alpha=0.18, linewidth=0)
th = np.linspace(0, 2 * math.pi, 100)
ax.plot(R0 + a * np.cos(th), 0 * th, a * np.sin(th), color=fs.INK, lw=1.2)
# Stripes inside the cross section: level lines of r clipped to the disk.
for c in np.linspace(-a, a, 9)[1:-1]:
    half = math.sqrt(max(a * a - c * c, 0))
    ax.plot([R0 + c, R0 + c], [0, 0], [-half, half], color=fs.VERMILION, lw=1.0)
ax.plot([0, 0], [0, 0], [-0.8, 0.8], color=fs.INK, lw=1.2, ls="--")
ax.text(0, 0, 0.9, "axis", fontsize=9, ha="center")
ax.text(1.7, 0, 0.62, "meridional\nhalf-plane", fontsize=9, color=fs.INK)
ax.set_box_aspect((1, 1, 0.45))
ax.set_xlim(-1.4, 1.4)
ax.set_ylim(-1.4, 1.4)
ax.set_zlim(-0.6, 0.6)
ax.view_init(elev=22, azim=-60)
ax.axis("off")

bx = fig.add_axes([0.56, 0.1, 0.42, 0.8])
bx.set_xlim(-0.1, 2.2)
bx.set_ylim(-1.05, 1.0)
bx.set_aspect("equal")
bx.axis("off")
bx.axvline(0, color=fs.INK, lw=1.2, ls="--")
bx.text(0.03, 0.92, "axis r = 0, height z upward", fontsize=9, color=fs.MUTED)
bx.add_patch(Circle((R0 * 1.3, 0), 0.62, facecolor=fs.PAPER_2, edgecolor=fs.INK, lw=1.0))
xs = np.linspace(-0.62, 0.62, 200)
for c in np.linspace(-0.62, 0.62, 12)[1:-1]:
    half = math.sqrt(0.62 ** 2 - c * c)
    bx.plot([R0 * 1.3 + c, R0 * 1.3 + c], [-half, half], color=fs.VERMILION, lw=1.4)
bx.plot([R0 * 1.3], [0], "o", color=fs.INK, ms=4)
bx.text(R0 * 1.3 + 0.05, -0.12, "node", fontsize=9)
bx.add_patch(FancyArrowPatch((R0 * 1.3 + 0.35, 0.35), (R0 * 1.3 - 0.35, 0.35),
                             connectionstyle="arc3,rad=0.5", arrowstyle="-|>", mutation_scale=12,
                             color=fs.BLUE, lw=1.4))
bx.text(R0 * 1.3, 0.75, "stirred as in the plane", fontsize=9, ha="center", color=fs.BLUE)
bx.annotate("", xy=(2.15, -0.88), xytext=(0.0, -0.88),
            arrowprops=dict(arrowstyle="-|>", color=fs.INK, lw=1.0))
bx.text(2.15, -0.93, "r", fontsize=10, ha="right", va="top")
bx.text(R0 * 1.3, -0.78, "stripes of swirl play temperature, outward plays up", fontsize=9,
        ha="center", color=fs.VERMILION)
fs.save(fig, "ch00-ring.png")
