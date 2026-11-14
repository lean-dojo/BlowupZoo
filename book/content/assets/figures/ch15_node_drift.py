"""Figure 15.2: two consecutive nodes, and the separation bounds of lemma 9.84 at the base constants.

Left panel: a schematic, not to scale and not simulation data (the source has no node trajectories
to plot). It shows the quantities of EulerBlowup.Ring.Tower.TowerData (TowerData/State.lean):
sepVec m = node (m+1) - node m, xiHat m = xi m / |xi m|, xiHatPerp m = J xiHat m,
sepPerp m = <xiHat m, sepVec m> (across the crests of layer m), sepPar m = <xiHatPerp m, sepVec m>
(along the crests), phaseOff m = <xi m, sepVec m> = Nprime m * sepPerp m.

Right panel: the bounds of EulerBlowup.Ring.Tower.node_separation_le (TowerData/Drift.lean) with the
witness constants c = 230000, k = 5 from its proof, at P = 1 and beta = 1/80:
  |sepPar| <= c N^(-2+2 beta),  |sepPerp| + |sepPar| <= c N^(-2+2 beta),
  Nprime |sepPerp| <= c N^(-1+3 beta/2), hence |sepPerp| <= sqrt 2 c N^(-2+3 beta/2) since
  DriftHyps.stretch gives Nprime >= 2^(-1/2) N,
against the bootstrap bar N^(-2+9 beta/4) of the proof and the starting bound the tower supplies,
half the bar (hdat9 in Evolution/PDE/Rows.lean). The lemma applies once c P^k <= N^(beta/4), which at
P = 1 and beta = 1/80 is log10 N >= 320 log10 230000 = 1715.75; the tower asks for
2 c P^k <= N^(beta/4) (hthr2), log10 N >= 320 log10 460000 = 1812.08 at P = 1.
Each bound B is plotted as its exponent log B / log N, so that constants fade as N grows.
"""

from __future__ import annotations

import math
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402

C = 230000.0
BETA = 1 / 80
THRESH = 320 * math.log10(C)
THRESH_TOWER = 320 * math.log10(2 * C)
WHITE = dict(facecolor="white", edgecolor="none", pad=1.5)
print(f"thresholds log10 N >= {THRESH:.2f} (lemma), {THRESH_TOWER:.2f} (tower)")

fig = plt.figure(figsize=(fs.WIDTH, 4.0))
axL = fig.add_axes([0.0, 0.05, 0.42, 0.9])
axR = fig.add_axes([0.53, 0.14, 0.46, 0.78])

# Left: schematic.
axL.set_aspect("equal")
axL.axis("off")
axL.grid(False)
theta = math.radians(28)
xi_hat = np.array([math.cos(theta), math.sin(theta)])
xi_perp = np.array([-xi_hat[1], xi_hat[0]])
spacing = 0.9
for j in range(-3, 4):
    base = j * spacing * xi_hat
    p0 = base - 3.2 * xi_perp
    p1 = base + 3.2 * xi_perp
    axL.plot([p0[0], p1[0]], [p0[1], p1[1]], color=fs.SKY, lw=1.0, zorder=1)
node_m = np.array([0.0, 0.0])
d_perp, d_par = 0.55, 1.6
node_n = node_m + d_perp * xi_hat + d_par * xi_perp
foot = node_m + d_perp * xi_hat
fs.arrow(axL, tuple(node_m), tuple(node_n), color=fs.INK, linewidth=1.5, shrink=3)
fs.arrow(axL, tuple(node_m), tuple(foot), color=fs.VERMILION, linewidth=1.6, shrink=3)
fs.arrow(axL, tuple(foot), tuple(node_n), color=fs.ORANGE, linewidth=1.6, shrink=3)
axL.plot(*node_m, "o", color=fs.BLUE, ms=6, zorder=3)
axL.plot(*node_n, "o", color=fs.GREEN, ms=6, zorder=3)
axL.text(node_m[0] - 0.2, node_m[1] - 0.3, "node m", ha="right", fontsize=9.5, color=fs.BLUE, bbox=WHITE)
axL.text(node_n[0] + 0.15, node_n[1] + 0.1, "node m + 1", fontsize=9.5, color=fs.GREEN, bbox=WHITE)
axL.text(foot[0] + 0.12, foot[1] - 0.32, "δ⊥ along ξ̂\n(across the crests)", fontsize=8.5,
         color=fs.VERMILION, bbox=WHITE)
mid = (foot + node_n) / 2
axL.text(mid[0] + 0.15, mid[1] - 0.05, "δ∥ along ξ̂⊥\n(along the crests)", fontsize=8.5,
         color=fs.ORANGE, bbox=WHITE)
fs.arrow(axL, (-2.6, -2.2), tuple(np.array([-2.6, -2.2]) + 0.9 * xi_hat), color=fs.SKY,
         linewidth=1.2, shrink=0)
axL.text(-2.55, -2.55, "ξ̂, normal to the crests of layer m", fontsize=8.5, color=fs.SKY, bbox=WHITE)
axL.text(-3.0, 3.1, "crest spacing 2π/N′, drawn huge", fontsize=8.5, color=fs.MUTED, bbox=WHITE)
axL.set_xlim(-3.3, 3.3)
axL.set_ylim(-2.9, 3.4)

# Right: exponents of the bounds.
L = np.linspace(1000, 8000, 800)
bar = np.full_like(L, -2 + 9 * BETA / 4)
sum_bound = -2 + 2 * BETA + math.log10(C) / L
perp_bound = -2 + 1.5 * BETA + math.log10(math.sqrt(2) * C) / L
datum = -2 + 9 * BETA / 4 - math.log10(2) / L
axR.plot(L, bar, color=fs.INK, lw=1.6, label="bar of the bootstrap, N^(−2 + 9β/4)")
axR.plot(L, sum_bound, color=fs.BLUE, lw=2.0, label="|δ⊥| + |δ∥| ≤ c N^(−2 + 2β)")
axR.plot(L, perp_bound, color=fs.VERMILION, lw=1.6, ls="--", label="|δ⊥| ≤ √2 c N^(−2 + 3β/2)")
axR.plot(L, datum, color=fs.GREEN, lw=1.4, ls=":", label="start: half the bar")
axR.axvspan(1000, THRESH, color=fs.PAPER_2, zorder=0)
axR.axvline(THRESH, color=fs.MUTED, lw=0.9)
axR.axvline(THRESH_TOWER, color=fs.MUTED, lw=0.9, ls=":")
axR.text(THRESH + 60, -1.9818, "lemma applies from 1715.75", fontsize=8.5, color=fs.MUTED)
axR.text(THRESH_TOWER + 60, -1.9832, "tower asks for twice c: 1812.08", fontsize=8.5, color=fs.MUTED)
axR.set_xlim(1000, 8000)
axR.set_ylim(-1.984, -1.960)
axR.set_xlabel("log10 N  (c = 230000, P = 1, β = 1/80)")
axR.set_ylabel("exponent  log B / log N")
axR.legend(loc="upper right", fontsize=8)
axR.set_title("separation bounds as powers of N", fontsize=10)

print(fs.save(fig, "ch15-node-drift.png"))
