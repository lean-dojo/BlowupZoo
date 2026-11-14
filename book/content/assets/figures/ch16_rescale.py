"""Figure 16.3: the ring at radius r0 = 4 and its image at r0 = 1 under the scaling. Schematic.

Both panels are meridional half planes (r across, z up), each drawn in its own units; the right
panel is the left one shrunk by c = 4. Every radius drawn comes from the Lean statements:
* EulerBlowup.Ring.Theorem01primeStatement' (Geometry/Statement.lean) and Ring3D.StatementAt
  (Ring3D/Rescale.lean): u 0 = 0 where cylR x < r0 / 2 (grey strip); u 0, the swirl and the curl
  vanish outside the torus of radius r0/4 + r0/10^7 around the ring centre (solid circle); the force
  vanishes outside radius 3 r0/4 + r0/10^7 (dashed circle) and near the axis.
* EulerBlowup.Ring3D.theorem01prime_of_design' (Outline.lean): for r0 >= 4 the construction
  is direct. EulerBlowup.Ring.SolutionConstruction.ringDesignOutput_of_tower reports the support radius
  R0 = 1 + r0/10^7 (core radius 1 of the geometry plus 10^-7 r0), which is at most r0/4 + r0/10^7.
  The force is built on the disc of radius 2R with R = (R0 + r0/2)/2
  (EulerBlowup.Ring3D.polPair_exists), and EulerBlowup.Ring3D.designed_force3 makes it vanish for
  cylR < r0 - 2R. At r0 = 4: R0 = 1 + 4e-7 = r0/4 + r0/10^7, 2R = 3 + 4e-7 = 3 r0/4 + r0/10^7, and
  r0 - 2R = 1 - 4e-7 (orange strip).
* For r0 < 4 the proof calls statementAt_rescale with R = 4 and c = R / r0, which for r0 = 1 is 4:
  scaleU c U t x = U (c t, c x), scaleF c F t x = c F (c t, c x), staircase times t_k / c with the
  same heights A_k, so T becomes T / c. The curl gains a factor c, and c / (2 R) = 1 / (2 r0).
The slack r0/10^7 is far below the line width and is not visible. At r0 = 4 the design's support
and force radii equal the statement's circles, so only the statement's circles are drawn.
"""

from __future__ import annotations

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402

fig = plt.figure(figsize=(fs.WIDTH, 4.6))
axL = fig.add_axes([0.05, 0.2, 0.34, 0.72])
axR = fig.add_axes([0.65, 0.2, 0.34, 0.72])
axM = fig.add_axes([0.41, 0.2, 0.2, 0.72])
axM.axis("off")
axM.grid(False)
axM.set_xlim(0, 1)
axM.set_ylim(0, 1)
th = np.linspace(0, 2 * np.pi, 400)


def panel(ax, r0, core, force_r, axis_free, title):
    ax.axvspan(0, r0 / 2, color=fs.PAPER_2, zorder=0)
    ax.axvspan(0, axis_free, color=fs.ORANGE, alpha=0.18, zorder=0)
    ax.fill(r0 + core * np.cos(th), core * np.sin(th), color=fs.SKY, alpha=0.55, zorder=2)
    tor = r0 / 4 + r0 / 1e7
    ax.plot(r0 + tor * np.cos(th), tor * np.sin(th), color=fs.BLUE, lw=1.6, zorder=3)
    frc = 3 * r0 / 4 + r0 / 1e7
    ax.plot(r0 + frc * np.cos(th), frc * np.sin(th), color=fs.VERMILION, lw=1.4, ls="--", zorder=3)
    ax.plot([r0], [0], "o", color=fs.INK, ms=3.5, zorder=4)
    ax.axvline(0, color=fs.INK, lw=2.0)
    ax.set_xlim(0, 2 * r0)
    ax.set_ylim(-r0, r0)
    ax.set_aspect("equal")
    ax.set_xlabel("r")
    ax.set_ylabel("z")
    ax.set_title(title, fontsize=10)
    ax.grid(False)


panel(axL, 4.0, 1.0, 3.0, 1.0, "r₀ = 4, built directly")
panel(axR, 1.0, 0.25, 0.75, 0.25, "r₀ = 1, the left picture shrunk by 4")

axL.text(4.0, 0.25, "core", ha="center", fontsize=8.5)
axL.text(4.75, 1.02, "r₀/4 + r₀/10⁷", fontsize=8.5, color=fs.BLUE)
axL.text(4.3, 3.1, "3r₀/4 + r₀/10⁷", fontsize=8.5, color=fs.VERMILION)
axL.text(0.08, -3.3, "u(0) = 0\nfor r < r₀/2", fontsize=8, color=fs.MUTED)
axL.text(0.08, 3.25, "f = 0 for\nr < 1 - 4·10⁻⁷", fontsize=8, color=fs.ORANGE)
axR.text(1.0, 0.0625, "core", ha="center", fontsize=8.5)
axR.text(1.19, 0.255, "1/4 + 10⁻⁷", fontsize=8.5, color=fs.BLUE)
axR.text(1.075, 0.775, "3/4 + 10⁻⁷", fontsize=8.5, color=fs.VERMILION)
axR.text(0.02, -0.83, "u(0) = 0\nfor r < 1/2", fontsize=8, color=fs.MUTED)
axR.text(0.02, 0.81, "f = 0 for\nr < 1/4 - 10⁻⁷", fontsize=8, color=fs.ORANGE)

fs.arrow(axM, (0.06, 0.55), (0.84, 0.55), color=fs.INK, linewidth=1.4, shrink=0)
axM.text(0.5, 0.6, "c = 4", ha="center", va="bottom", fontsize=10)
axM.text(0.5, 0.5, "u(t, x) ↦ u(4t, 4x)\nf(t, x) ↦ 4 f(4t, 4x)\nt_k ↦ t_k / 4\nsame heights A_k",
         ha="center", va="top", fontsize=8.5, linespacing=1.5)
fig.text(0.05, 0.04, "swirl readout A/2 unchanged, vorticity readout A/(2·4) becomes 4·A/8 = A/(2·1), "
         "blowup time T becomes T/4", fontsize=8.5, color=fs.INK)

print(fs.save(fig, "ch16-rescale.png"))
