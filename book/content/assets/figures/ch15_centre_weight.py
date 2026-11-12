"""Figure 15.1: the centre weight of a new layer against the slow clock of its stage.

Data sources, all in the Lean source:
* EulerBlowup.Ring.Tower.TowerData.chiK and .cwt (TowerData/State.lean):
  chiK k t = flatStep ((slow k t - 8/5) / (1/4)), cwt m t = 1 if m = 0, else chiK (m - 1) t.
  So layer m >= 1 enters the centre velocity with weight flatStep ((s - 8/5) / (1/4)), s the slow
  clock of stage m - 1, and the base layer m = 0 always has weight 1.
* BoussinesqBlowup.flatStep (Reduced.lean): flatStep x = (int_0^(min (max x 0) 1) e^(-1/(y(1-y))) dy)
  / flatZ, flatZ = int_0^1 e^(-1/(y(1-y))) dy. The script computes flatZ by quadrature and checks it
  against BoussinesqBlowup.Lit.flatZ_mem, flatZ in [0.0070298584058, 0.0070298584238].
* Crossing windows for the slow time sv at which the over-tilt first reaches 1:
  FlatWindowsDressedSmall.crossing (dressing in InAdditiveBox 0.0008 0.0002): sv in [1.8994, 1.9084],
  used by the ring base stage (EulerBlowup.Ring.Tower.base_sv_window_ring);
  the realized big box: sv in [1.8990, 1.9087];
  the planar undressed window (FlatWindowsUndressedODE): sv in [1.90026, 1.90748], which the ring
  never uses.
The right panel is the derivative of the weight in slow time, 4 e^(-1/(y(1-y))) / flatZ with
y = (s - 8/5) / (1/4), largest at s = 1.725 where it equals 4 e^(-4) / flatZ.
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


def bump(y):
    y = np.asarray(y, dtype=float)
    out = np.zeros_like(y)
    inside = (y > 0) & (y < 1)
    yi = y[inside]
    out[inside] = np.exp(-1.0 / (yi * (1.0 - yi)))
    return out


# flatZ by composite Simpson on a fine grid; the integrand is flat at both ends.
n = 200000
ys = np.linspace(0.0, 1.0, n + 1)
fy = bump(ys)
h = 1.0 / n
Z = h / 3 * (fy[0] + fy[-1] + 4 * fy[1:-1:2].sum() + 2 * fy[2:-1:2].sum())
assert 0.0070298584058 <= Z <= 0.0070298584238, Z
cum = np.concatenate([[0.0], np.cumsum((fy[1:] + fy[:-1]) / 2 * h)]) / Z


def flat_step(x):
    x = np.clip(np.asarray(x, dtype=float), 0.0, 1.0)
    return np.interp(x, ys, cum)


s = np.linspace(0.0, 2.4, 2401)
arg = (s - 1.6) / 0.25
weight = flat_step(arg)
rate = 4.0 * bump(arg) / Z
peak = 4.0 * math.exp(-4.0) / Z
print(f"flatZ = {Z:.13f}, peak rate = {peak:.4f} at s = 1.725, weight(1.725) = {flat_step(0.5):.6f}")

fig, (axL, axR) = fs.figure(3.9, ncols=2)
fig.subplots_adjust(wspace=0.28)

axL.plot(s, np.ones_like(s), color=fs.MUTED, lw=1.2, ls="--", label="base layer")
axL.plot(s, weight, color=fs.BLUE, lw=2.0, label="new layer")
for x0 in (1.6, 1.725, 1.85):
    axL.axvline(x0, color=fs.LINE, lw=0.9, zorder=0)
axL.plot([1.725], [0.5], "o", color=fs.BLUE, ms=4)
windows = [
    ((1.8994, 1.9084), 0.40, fs.GREEN, "dressed,\nsmall box"),
    ((1.8990, 1.9087), 0.58, fs.ORANGE, "dressed,\nbig box"),
    ((1.90026, 1.90748), 0.74, fs.MUTED, "planar undressed,\nunused"),
]
for (lo, hi), y, colour, label in windows:
    axL.plot([lo, hi], [y, y], color=colour, lw=6, solid_capstyle="butt")
    axL.text(hi + 0.012, y, label, ha="left", va="center", fontsize=8, color=colour)
axL.text(1.905, 0.82, "windows for sv", ha="center", va="bottom", fontsize=8.5, color=fs.INK)
axL.set_xlim(1.4, 2.05)
axL.set_ylim(-0.05, 1.12)
axL.set_xticks([1.4, 1.6, 1.725, 1.85, 2.0])
axL.set_xticklabels(["1.4", "8/5", "1.725", "37/20", "2.0"])
axL.set_yticks([0, 0.5, 1.0])
axL.set_xlabel("slow clock s of the stage that steers the layer")
axL.set_ylabel("weight in the centre velocity")
axL.legend(loc="lower right", fontsize=8)

axR.plot(s, rate, color=fs.VERMILION, lw=2.0)
axR.axhline(peak, color=fs.LINE, lw=0.9)
axR.text(1.42, peak + 0.3, f"largest rate {peak:.2f} per unit s", fontsize=9, color=fs.MUTED)
axR.set_xlim(1.4, 2.05)
axR.set_ylim(0, 12.5)
axR.set_xlabel("slow clock s")
axR.set_ylabel("rate of change of the weight")
axR.axvspan(1.6, 1.85, color=fs.PAPER_2, zorder=0)
axR.text(1.87, 5.0, "shaded: switch on,\n8/5 to 37/20", ha="left", fontsize=8.5, color=fs.MUTED)

print(fs.save(fig, "ch15-centre-weight.png"))
