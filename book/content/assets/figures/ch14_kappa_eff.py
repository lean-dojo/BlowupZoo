"""Figure 14.2: the effective buoyancy kappa_eff = 2 Gammabar / r^3 across the ring core.

Data sources:
* EulerBlowup.Ring.kappaEff (Geometry/Objects.lean): kappaEff g Gb x = 2 * Gb x / g.rad x ^ 3 with
  g.rad x = r0 + x 1.
* EulerBlowup.Ring.Tower.RingBaseParams (TowerData/Base.lean): GamBar x = Gbar0 * eta |x| with
  eta = 1 for |x| <= R0 / 2 and eta = 0 for |x| >= R0; kapC = kappa0 g Gbar0 = 2 Gbar0 / r0^3.
* EulerBlowup.Ring.SolutionConstruction.ringDesignExists
  (SolutionConstruction/TimeRegularity/Design.lean): Gbar0 = 1e5 r0^3 / 2, so kapC = 1e5,
  with R0 = 1, for any r0 >= 4.
* EulerBlowup.Ring.SolutionConstruction.node_near_ring: the node stays within |x_c| <= 1e-7 r0.
On |x| <= R0/2 the background swirl is the constant Gbar0, so kappa_eff / kapC = (r0 / r)^3 there
exactly. Between R0/2 and R0 its value depends on the cutoff eta, which the source leaves free, so
that band is shaded and not drawn. The right panel plots |kappa_eff / kapC - 1| = |(1 + d)^-3 - 1|
against the relative radial offset d = (r - r0) / r0.
"""

from __future__ import annotations

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402

KAPPA_C = 1e5
R_CORE = 1.0

fig, (axL, axR) = fs.figure(3.8, ncols=2)
fig.subplots_adjust(wspace=0.32)

colours = [fs.BLUE, fs.ORANGE, fs.GREEN]
styles = ["-", "--", "-."]
x1 = np.linspace(-R_CORE / 2, R_CORE / 2, 400)
for r0, colour, style in zip((4.0, 8.0, 16.0), colours, styles):
    ratio = (r0 / (r0 + x1)) ** 3
    axL.plot(x1, ratio, color=colour, ls=style, label=f"r₀ = {r0:g}")
for side in (-1, 1):
    lo, hi = sorted((side * R_CORE / 2, side * R_CORE))
    axL.axvspan(lo, hi, color=fs.PAPER_2, zorder=0)
axL.text(0.75, 0.62, "cutoff band\n(shape set by η)", ha="center", fontsize=9, color=fs.MUTED)
axL.text(-0.75, 0.62, "cutoff band", ha="center", fontsize=9, color=fs.MUTED)
axL.axhline(1.0, color=fs.MUTED, lw=0.8)
axL.set_xlim(-R_CORE, R_CORE)
axL.set_xticks([-1, -0.5, 0, 0.5, 1])
axL.set_ylim(0.55, 2.5)
axL.set_xlabel("radial offset x₁ = r − r₀ on the line z = 0 (R₀ = 1)")
axL.set_ylabel("κ_eff / κ_c  with  κ_c = 10⁵")
axL.legend(loc="upper right")
axL.set_title("across the core, where the background swirl is constant")

d = np.logspace(-10, np.log10(0.125), 300)
dev_out = np.abs((1 + d) ** -3 - 1)
dev_in = np.abs((1 - d) ** -3 - 1)
axR.loglog(d, dev_in, color=fs.VERMILION, label="inside the ring (r < r₀)")
axR.loglog(d, dev_out, color=fs.BLUE, ls="--", label="outside the ring (r > r₀)")
axR.axvline(1e-7, color=fs.GREEN, lw=1.2)
axR.text(1.3e-7, 2e-2, "node bound\n|x_c| ≤ 10⁻⁷ r₀", fontsize=9, color=fs.GREEN)
node_dev = (1 - 1e-7) ** -3 - 1
axR.plot([1e-7], [node_dev], "o", color=fs.GREEN)
axR.text(1.6e-7, node_dev / 3, f"{node_dev:.1e}".replace("e-0", "e−"), fontsize=9,
         color=fs.GREEN)
axR.axvline(0.125, color=fs.MUTED, lw=0.8, ls=":")
axR.text(0.1, 1e-5, "R₀/(2r₀)\nat r₀ = 4", fontsize=9, color=fs.MUTED, ha="right")
axR.set_xlabel("relative radial offset |r − r₀| / r₀")
axR.set_ylabel("|κ_eff / κ_c − 1|")
axR.set_title("relative change of the buoyancy")
axR.legend(loc="lower right", fontsize=8.5)

print(fs.save(fig, "ch14-kappa-eff.png"))
