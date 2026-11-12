"""Figure 16.1: a swirl field on the meridional half plane and its lift to a ring of rotation in space.

The swirl profile is synthetic: a smooth bump Gamma(z, r) = exp(1 - 1/(1 - s^2)) for s < 1, zero
otherwise, with s^2 = (z / 0.9)^2 + ((r - r0) / 0.75)^2, so it is compactly supported inside the
core disc of radius R0 = 1 around (r, z) = (r0, 0) with r0 = 4. It is not a field of the proof. The
geometry is the one EulerBlowup.Ring.SolutionConstruction.ringDesignExists builds: ring radius r0 = 4, axial
position 0, core radius R0 = 1.

What is drawn follows the Lean definitions in EulerBlowup.Ring3D.Cyl (Ring3D/Cyl.lean):
* merid r0 z0 x = (x_2 - z0, cylR x - r0): slot 0 is the height z, slot 1 the radial offset r - r0.
* liftSwirl r0 z0 Gamma x = (Gamma (merid x) / cylR x) e_phi: the lifted velocity is azimuthal
  with speed Gamma / r. The initial velocity of the theorem is of this form
  (EulerBlowup.Ring3D.uR3_data: u 0 = liftSwirl r0 0 (Gam 0)).
* curl3_lift with v = 0: curl u = -(d_z Gamma / r) e_r + (d_r Gamma / r) e_z, so the vorticity lies
  in the meridional planes, is perpendicular to grad Gamma, and has length |grad Gamma| / r. The
  vorticity lines are therefore the level curves of Gamma, drawn in both panels.
* EulerBlowup.Ring.Theorem01primeStatement': u 0 = 0 where cylR x < r0 / 2 (shaded strip).
The right panel is an oblique projection (tilt 22 degrees) of the torus, with the vorticity loop
Gamma = 1/2 drawn in 8 meridional planes
(12 equally spaced, minus the 4 seen nearly edge on) and the swirl velocity drawn as arrows along the core.
"""

from __future__ import annotations

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402

R0_RING = 4.0
R_CORE = 1.0
AZ, AR = 0.9, 0.75
TILT = np.deg2rad(22.0)


def gamma(r, z):
    s2 = (z / AZ) ** 2 + ((r - R0_RING) / AR) ** 2
    out = np.zeros_like(s2)
    inside = s2 < 1
    out[inside] = np.exp(1.0 - 1.0 / (1.0 - s2[inside]))
    return out


def project(X, Y, Z):
    return X, Z * np.cos(TILT) + Y * np.sin(TILT)


fig = plt.figure(figsize=(fs.WIDTH, 4.4))
axL = fig.add_axes([0.07, 0.13, 0.38, 0.8])
axR = fig.add_axes([0.5, 0.02, 0.5, 0.96])

# Left: the meridional half plane, r across, z up.
r = np.linspace(0.02, 6.0, 600)
z = np.linspace(-2.0, 2.0, 400)
Rg, Zg = np.meshgrid(r, z)
G = gamma(Rg, Zg)
dGdz, dGdr = np.gradient(G, z, r)
wr = -dGdz / Rg
wz = dGdr / Rg
axL.axvspan(0, R0_RING / 2, color=fs.PAPER_2, zorder=0)
axL.contourf(Rg, Zg, G, levels=np.linspace(0.02, 1.0, 11), cmap="Blues", zorder=1)
mask = G > 0.03
speed = np.hypot(wr, wz)
wr_m = np.where(mask, wr, np.nan)
wz_m = np.where(mask, wz, np.nan)
axL.streamplot(r, z, wr_m, wz_m, color=fs.VERMILION, linewidth=0.9, density=0.9, arrowsize=0.9,
               zorder=3)
th = np.linspace(0, 2 * np.pi, 300)
axL.plot(R0_RING + R_CORE * np.cos(th), R_CORE * np.sin(th), color=fs.INK, lw=1.0, ls="--", zorder=4)
axL.axvline(0, color=fs.INK, lw=2.0)
axL.text(0.12, 1.75, "axis", fontsize=9)
axL.text(0.12, -1.85, "u(0) = 0 for r < r₀/2", fontsize=8.5, color=fs.MUTED)
axL.text(R0_RING + 0.72, 0.98, "core, radius 1", fontsize=8.5)
axL.set_xlim(0, 6)
axL.set_ylim(-2, 2)
axL.set_aspect("equal")
axL.set_xlabel("r, distance to the axis")
axL.set_ylabel("z, height")
axL.set_title("swirl Γ (blue) and vorticity lines (red)", fontsize=10)
axL.grid(False)

# Right: the lift, oblique view.
axR.set_aspect("equal")
axR.axis("off")
axR.grid(False)
for phi in np.linspace(0, 2 * np.pi, 25)[:-1]:
    rr = R0_RING + R_CORE * np.cos(th)
    zz = R_CORE * np.sin(th)
    x, y = project(rr * np.cos(phi), rr * np.sin(phi), zz)
    axR.plot(x, y, color=fs.LINE, lw=0.6, zorder=1)
# The level curve Gamma = 1/2 is the ellipse s = s_half.
s_half = np.sqrt(1.0 - 1.0 / (1.0 + np.log(2.0)))
loop_r = R0_RING + AR * s_half * np.cos(th)
loop_z = AZ * s_half * np.sin(th)
for k in range(12):
    phi = (k + 0.5) * 2 * np.pi / 12
    if abs(np.cos(phi)) < 0.3:
        continue  # planes seen almost edge on would lie on top of the axis
    x, y = project(loop_r * np.cos(phi), loop_r * np.sin(phi), loop_z)
    front = np.sin(phi) < 0.2
    axR.plot(x, y, color=fs.VERMILION, lw=1.3 if front else 0.8, alpha=1.0 if front else 0.45, zorder=3)
    # Direction of the vorticity at the top of the loop points away from the axis (+e_r).
    i = 70
    j = 80
    # theta decreases from index j to index i, so r grows: the arrow points outward.
    fs.arrow(axR, (x[j], y[j]), (x[i], y[i]), color=fs.VERMILION, linewidth=1.0, shrink=0)
phis = np.linspace(0, 2 * np.pi, 400)
x, y = project(R0_RING * np.cos(phis), R0_RING * np.sin(phis), 0 * phis)
axR.plot(x, y, color=fs.BLUE, lw=1.2, ls="--", zorder=2)
for phi in np.linspace(0, 2 * np.pi, 9)[:-1]:
    p0 = np.array([R0_RING * np.cos(phi), R0_RING * np.sin(phi), 0.0])
    tang = np.array([-np.sin(phi), np.cos(phi), 0.0])
    p1 = p0 + 1.1 * tang
    a = project(*p0)
    b = project(*p1)
    fs.arrow(axR, a, b, color=fs.BLUE, linewidth=1.6, shrink=0)
xa, ya = project(np.array([0.0, 0.0]), np.array([0.0, 0.0]), np.array([-2.4, 3.6]))
axR.plot(xa, ya, color=fs.INK, lw=1.6, zorder=4)
axR.text(0.15, ya[1] - 0.1, "axis", fontsize=9, va="top")
axR.text(-5.6, -3.15, "blue: swirl velocity (Γ/r) e_φ along the core", fontsize=8.5, color=fs.BLUE)
axR.text(-5.6, -3.6, "red: vorticity loops, the level curve Γ = 1/2 in 8 planes", fontsize=8.5,
         color=fs.VERMILION)
axR.set_xlim(-6.0, 6.0)
axR.set_ylim(-3.9, 3.8)

print(fs.save(fig, "ch16-lift.png"))
