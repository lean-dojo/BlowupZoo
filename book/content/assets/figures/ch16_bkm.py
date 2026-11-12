"""Figure 16.2: the vorticity lower bound stage by stage, and why its integral passes every level.

Left panel: a schematic, not to scale. It shows the step function A(stage t) / (2 r0) of the
theorem's vorticity readout (EulerBlowup.Ring3D.readout_vort3) over the stage times t_k, with the
rectangle of stage k shaded: height A_k / (2 r0), width at least 0.7 / sigma_(k-1).

Right panel: numbers. They are lower bounds that follow from the Lean statements, evaluated with
mpmath at 40 digits because the values overflow a double:
* EulerBlowup.Ring.SolutionConstruction.bkm_ring
  (SolutionConstruction/TimeRegularity/VelocityForce/VelocityBounds.lean): for k >= 1 the
  stage length t (k + 1) - t k is at least 0.7 / sigmaFlat (k - 1), and on stage k the integrand
  is A_k / (2 r0) with A_k = Aflat k (BoussinesqBlowup.SolutionConstruction.staircaseOf). So
  stage k contributes at least 0.7 A_k / (2 r0 sigmaFlat (k - 1)) to the BKM integral.
* BoussinesqBlowup.Tower.TowerData.sigmaFlat m = sqrt (kappa Aflat m) and frakA m = kappa Aflat m
  (TowerData/State.lean), so sigmaFlat = sqrt frakA and A_k = frakA_k / kappa. The ring design takes
  kappa = 2 Gbar0 / r0^3 = 1e5 (EulerBlowup.Ring.SolutionConstruction.ringDesignExists), and the
  figure takes r0 = 4.
* BoussinesqBlowup.SolutionConstruction.Tstar_le_gap_aux (SolutionConstruction/ForceSum.lean),
  applied to the planar record of the ring tower: it satisfies
  BoussinesqBlowup.Tower.Schedule.GapLaw: frakA 0 >= 1e5,
  frakA n = frakA (n - 1) rho n, rho 1 >= 2.8e23 (frakA 0 / 1e5)^2 and
  rho (n + 1) >= e^67 frakA n ^ (2.5 + 3.17 (n - 1)). The figure takes every inequality at equality.
  Since each lower bound on rho is increasing in frakA, the true frakA_k and rho_k are at least
  these values, so the plotted heights are lower bounds. The width 0.7 / sigma_(k-1) is plotted at
  the same equality and is not a bound in either direction for the true tower, but the area
  0.7 sqrt(frakA_(k-1)) rho_k / (2 r0 kappa) is increasing in both factors, so the plotted areas
  are lower bounds for the actual ring tower at r0 = 4. After stage k the running integral agrees
  with the area of stage k to the printed precision, so it is not drawn separately.
"""

from __future__ import annotations

import sys
from pathlib import Path

import mpmath as mp
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402

mp.mp.dps = 40
K = 5
R0 = 4
KAPPA = mp.mpf("1e5")

fA = {0: mp.mpf("1e5")}
rho = {1: mp.mpf("2.8e23")}
fA[1] = fA[0] * rho[1]
for n in range(1, K):
    rho[n + 1] = mp.e ** 67 * fA[n] ** (mp.mpf("2.5") + mp.mpf("3.17") * (n - 1))
    fA[n + 1] = fA[n] * rho[n + 1]

height, width, area, total = {}, {}, {}, {}
running = mp.mpf(0)
for k in range(1, K + 1):
    height[k] = fA[k] / KAPPA / (2 * R0)
    width[k] = mp.mpf("0.7") / mp.sqrt(fA[k - 1])
    area[k] = height[k] * width[k]
    running += area[k]
    total[k] = running
    print(f"stage {k}: log10 height {mp.nstr(mp.log10(height[k]), 8)}, "
          f"log10 width {mp.nstr(mp.log10(width[k]), 8)}, log10 area {mp.nstr(mp.log10(area[k]), 8)}, "
          f"log10 running integral {mp.nstr(mp.log10(total[k]), 10)}")

fig, (axL, axR) = fs.figure(4.0, ncols=2, gridspec_kw={"width_ratios": [1.0, 1.1]})
fig.subplots_adjust(wspace=0.32)

# Left: schematic staircase.
t = [0.0, 1.0, 1.55, 1.8, 1.92, 1.975, 2.0]
h = [0.6, 1.0, 1.6, 2.4, 3.3, 4.2]
for k in range(len(h)):
    colour = fs.SKY if k != 2 else fs.ORANGE
    axL.fill_between([t[k], t[k + 1]], 0, h[k], color=colour, alpha=0.35 if k != 2 else 0.6, lw=0)
    axL.plot([t[k], t[k + 1]], [h[k], h[k]], color=fs.BLUE, lw=1.8)
    if k + 1 < len(h):
        axL.plot([t[k + 1], t[k + 1]], [h[k], h[k + 1]], color=fs.BLUE, lw=1.0)
axL.axvline(2.0, color=fs.INK, lw=1.0, ls="--")
axL.text(2.02, 0.2, "T", fontsize=10)
for k in range(1, 4):
    axL.text(t[k], -0.35, f"t{k}", ha="center", fontsize=9)
axL.annotate("", xy=(1.55, 1.9), xytext=(1.8, 1.9),
             arrowprops=dict(arrowstyle="<->", color=fs.INK, lw=0.9))
axL.text(1.3, 2.05, "at least 0.7/σ₁", fontsize=8.5)
axL.text(0.3, 1.25, "height A₂/(2r₀)", fontsize=8.5, color=fs.VERMILION)
fs.arrow(axL, (0.95, 1.3), (1.6, 1.45), color=fs.VERMILION, linewidth=0.9)
axL.text(0.05, 4.1, "schematic, not to scale", fontsize=8.5, color=fs.MUTED)
axL.set_xlim(0, 2.15)
axL.set_ylim(-0.5, 4.6)
axL.set_xticks([])
axL.set_yticks([])
axL.set_xlabel("time")
axL.set_ylabel("vorticity lower bound")
axL.set_title("one rectangle per stage", fontsize=10)
axL.grid(False)

# Right: decimal digits, log scale.
ks = np.arange(1, K + 1)
dig_h = [float(mp.log10(height[k])) for k in ks]
dig_w = [float(-mp.log10(width[k])) for k in ks]
dig_a = [float(mp.log10(area[k])) for k in ks]
axR.semilogy(ks, dig_h, "o-", color=fs.BLUE, label="digits of the height A_k/(2r₀)")
axR.semilogy(ks, dig_w, "s--", color=fs.MUTED, mfc="white", label="digits lost by the width 0.7/σ_(k−1)")
axR.semilogy(ks, dig_a, "D-", color=fs.VERMILION, label="digits of the stage's area")
lines = []
for k in ks:
    e = int(mp.floor(mp.log10(area[k])))
    m = float(area[k] / mp.mpf(10) ** e)
    lines.append(f"k = {k}:  ${m:.1f}\\times10^{{{e:,}}}$".replace(",", "{,}"))
axR.text(0.985, 0.03, "area of stage k, at least\n" + "\n".join(lines), transform=axR.transAxes,
         ha="right", va="bottom", fontsize=8, color=fs.VERMILION, linespacing=1.45,
         bbox=dict(facecolor="white", edgecolor=fs.LINE, pad=4))
axR.set_xticks(ks)
axR.set_xlim(0.6, K + 0.4)
axR.set_xlabel("stage k")
axR.set_ylabel("decimal digits (log scale)")
axR.legend(loc="upper left", fontsize=8)
axR.set_title("the gap law taken at equality, r₀ = 4", fontsize=10)

print(fs.save(fig, "ch16-bkm.png"))
