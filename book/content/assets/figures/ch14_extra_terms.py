"""Figure 14.3: the size of the ring's corrections to the reduced ODE against the dressing budgets
of the planar boxes.

Every bar is a bound stated in the source or arithmetic on one.
Ring corrections (upper bounds):
* stretching: the rate mu = (radial node speed) / r_c enters the ring amplitude generator
  (Ring.Layer.ampGenRing, read off by Ring.Layer.ampGenRing_apply). The ring stage hypotheses bound its integral
  over a stage: Ring.Layer.DressHyp.mu_small, int |mu| <= 1e-7.
* conjugation factor: the conjugated propagator Ring.Layer.NodeRecipeKin.Rtil rescales the vorticity entry
  by exp(-imu) (Ring.Layer.Rtil_prop, Ring.Layer.Rtil_design), so the coefficients pick up exp(+imu) and exp(-imu).
  With |imu| <= int |mu| <= 1e-7, |exp(+-imu) - 1| <= exp(1e-7) - 1 = 1.0e-7. The tower pins the same
  factor at every node: Ring.Tower.SiteJetBoundsRing.conj, exp(-1e-7) <= conjFactor <= exp(1e-7).
* node drift: Ring.SolutionConstruction.node_near_ring, |x_c| <= 1e-7 r0, so |r_c / r0 - 1| <= 1e-7.
* relative buoyancy: Ring.Tower.kappaC_close_at, |kappaC / (kappa_c conjFactor) - 1| <= 1e-6 at the nodes
  of each stage.
Dressing budgets (box sizes, BoussinesqBlowup.ReducedSystem.Dressing boxes in ReducedSystem/Dressed/Manoeuvre.lean and
BoussinesqBlowup.ReducedSystem.LandingWindows): InRealizedBigBox eps_i <= 0.0015, |Lambda| <= 0.00032,
|eta_add| <= 1e-10; InRealizedSmallBox eps_i <= 0.0008, |Lambda| <= 4e-12, |eta_add| <= 1e-10.
"""

from __future__ import annotations

import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402

conj = math.exp(1e-7) - 1

rows = [
    ("stretching, ∫|μ| over a stage", 1e-7, fs.BLUE),
    ("conjugation factor, |e^(±∫μ) − 1|", conj, fs.BLUE),
    ("node drift, |r_c / r₀ − 1|", 1e-7, fs.BLUE),
    ("relative buoyancy after conjugation", 1e-6, fs.BLUE),
    ("big box: ε₁, ε₂, ε₃", 0.0015, fs.ORANGE),
    ("big box: Λ", 0.00032, fs.ORANGE),
    ("small box: ε₁, ε₂, ε₃", 0.0008, fs.ORANGE),
    ("small box: Λ", 4e-12, fs.ORANGE),
    ("both boxes: η_add", 1e-10, fs.ORANGE),
]

fig, ax = fs.figure(4.2)
ys = [10, 9, 8, 7, 4, 3, 2, 1, 0]
for y, (label, value, colour) in zip(ys, rows):
    ax.barh(y, math.log10(value) + 13, left=-13, color=colour, alpha=0.85, height=0.62)
    ax.text(math.log10(value) + 0.15, y, f"{value:.2g}".replace("e-", "e−"), va="center",
            fontsize=9)
ax.set_yticks(ys)
ax.set_yticklabels([row[0] for row in rows])
ax.set_xlim(-13, 0)
ticks = list(range(-13, 1))
ax.set_xticks(ticks)
ax.set_xticklabels([f"$10^{{{t}}}$" if t else "1" for t in ticks])
ax.set_xlabel("size (log scale)")
ax.axhline(5.6, color=fs.MUTED, lw=0.8)
ax.text(-12.9, 10.75, "ring corrections, bounds in the source", fontsize=9.5, color=fs.BLUE, va="center")
ax.text(-12.9, 4.75, "dressing budgets of the planar boxes", fontsize=9.5, color=fs.ORANGE,
        va="center")
ax.set_ylim(-0.6, 11.2)
ax.grid(axis="y", visible=False)

print(fs.save(fig, "ch14-extra-terms.png"))
