"""The family of stages run one hump length at a time, until the first one whose new layer parks.

Data: one stage of the reduced equation at the box point psi0 = 1/800, c0 = 0, w = 0, Theta0 = 1
(BoussinesqBlowup.IsBoxPoint, BoussinesqBlowup.InBox), integrated by ch05_common.py with the
trivial dressing. Before the crossing the run follows BoussinesqBlowup.rsField under
BoussinesqBlowup.flatControl from BoussinesqBlowup.rsInit and stops where
BoussinesqBlowup.overTilt reaches 1, at slow time s_v; this part is the same for every hump
length, as BoussinesqBlowup.Evolution.Tower.members_agree_preCrossing says of the tower. After it the
over-tilt follows BoussinesqBlowup.ReducedSystem.flatBeta, which blends into 1 + BoussinesqBlowup.ReducedSystem.flatHump
(a BoussinesqBlowup.bProfile hump with sigma = BoussinesqBlowup.coastSigma, cut off over the last
BoussinesqBlowup.ReducedSystem.u0 = 1/5) under BoussinesqBlowup.ReducedSystem.flatOverTiltField, for slow time D. The
value r = V/Theta at s_v + D is BoussinesqBlowup.ReducedSystem.FlatLandingSlope; it has the sign of
BoussinesqBlowup.Tower.TowerData.landingFn, the landing function of the family of runs over the hump
lengths of BoussinesqBlowup.Tower.flatScheme (BoussinesqBlowup.Tower.ControlMember, 0.2 <= D <= 1.60).
The first zero is the choice of BoussinesqBlowup.Tower.theoremH_select, found here by brentq on
[1.47, 1.60], the window of BoussinesqBlowup.FlatWindowsUndressed. The cut points
BoussinesqBlowup.rbZlo = 6468109919 / 2^32 and BoussinesqBlowup.rbZhi = 6674268347 / 2^32 (the
first cell, psi0 c0 <= 1/800) are where BoussinesqBlowup.FlatWindowsDressedBig certifies r > 0 below and
r < 0 at the upper one for every dressing in the Big box, as BoussinesqBlowup.Tower.hii_of_W uses
them. Integrator: scipy LSODA before the crossing and DOP853 after it, rtol 1e-10, atol 1e-12.
The sweep takes 40 hump lengths from 0.2 to 1.44 and 12 from 1.453 to 1.60, then shows the run at
the root.
Writes ch09-hump-sweep.gif and a still ch09-hump-sweep.png of the last frame.
"""

from __future__ import annotations

import io
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
from PIL import Image
from scipy.optimize import brentq

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402
import ch05_common as c5  # noqa: E402

PSI, C0, W = 1 / 800, 0.0, 0.0
D_LO, D_HI = 0.2, 1.60                     # flatScheme.u0, flatScheme.Dhi
ROOT_LO, ROOT_HI = 1.47, 1.60              # W7 of FlatWindowsUndressed
ZLO = float(Fraction(6468109919, 2 ** 32))  # rbZlo, first cell
ZHI = float(Fraction(6674268347, 2 ** 32))  # rbZhi, first cell
assert PSI * C0 <= 5 / 800

sv, xv, pre = c5.pre_crossing(PSI, C0, W)
sig = c5.coast_sigma(PSI, xv[1])
assert 1.90026 <= sv <= 1.90748 and 1.40024 <= sig <= 1.40752 and 0.29240 <= xv[2] <= 0.29652

s_pre = np.linspace(0.0, sv, 400)
y_pre = pre.sol(s_pre)
r_pre = y_pre[2]
b_pre = c5.over_tilt(PSI, c5.flat_step(s_pre), y_pre[0])


def run(D: float):
    """Slow times, r = V/Theta and the over-tilt target along the window of hump length D."""
    sol = c5.over_tilt_run(PSI, sig, D, xv, dense=True)
    u = np.linspace(0.0, D, 160)
    y = sol.sol(u)
    beta = np.array([c5.flat_beta(PSI, sig, D, uu, C) for uu, C in zip(u, y[0])])
    return sv + u, y[2], beta, float(sol.y[2, -1]), float(sol.y[0, -1]), float(sol.y[1, -1])


D_land = brentq(lambda D: c5.landing_slope(PSI, sig, D, xv), ROOT_LO, ROOT_HI, xtol=1e-12)
D_SWEEP = np.concatenate([np.linspace(D_LO, 1.44, 40), np.linspace(1.44, D_HI, 13)[1:]])
RUNS = [run(D) for D in D_SWEEP]
LAND = run(D_land)
f_vals = np.array([R[3] for R in RUNS])
for D, f in zip(D_SWEEP, f_vals):
    assert (f > 0) if D < D_land else (f < 0), (D, f)
assert ZLO < D_land < ZHI and ROOT_LO <= D_land <= ROOT_HI
i_neg = int(np.argmax(f_vals < 0))
hump_max = max(R[2].max() for R in RUNS)

print(f"box point psi0 = 1/{round(1 / PSI)}, c0 = {C0:g}, w = {W:g}; {len(D_SWEEP)} hump lengths "
      f"from {D_SWEEP[0]:.2f} to {D_SWEEP[-1]:.2f}")
print(f"crossing s_v = {sv:.4f}, coastSigma = {sig:.4f}, r at the crossing = {xv[2]:.4f}")
print(f"r at the end: D = {D_SWEEP[0]:.2f} gives {f_vals[0]:.4f}, D = {D_SWEEP[-1]:.2f} gives {f_vals[-1]:.4f}")
print(f"first swept D with r < 0: {D_SWEEP[i_neg]:.4f} (r = {f_vals[i_neg]:.4f})")
print(f"D_land = {D_land:.6f}, ends at slow time {sv + D_land:.4f}, C = {LAND[4]:.4f}, Phi = {LAND[5]:.4f}")
print(f"cut points rbZlo = {ZLO:.6f}, rbZhi = {ZHI:.6f}; largest over-tilt in the sweep {hump_max:.4f}")

S_MAX = sv + D_HI + 0.08
FADE = "#d4d4d1"


def draw(fig, n: int, final: bool = False) -> None:
    """Frame after the first n runs of the sweep; final shows the run at the root on top."""
    cur = LAND if final else RUNS[n - 1]
    D = D_land if final else D_SWEEP[n - 1]
    done = RUNS if final else RUNS[:n]
    Ds = D_SWEEP if final else D_SWEEP[:n]

    ab = fig.add_axes([0.088, 0.665, 0.46, 0.25])
    ar = fig.add_axes([0.088, 0.12, 0.46, 0.44])
    af = fig.add_axes([0.655, 0.12, 0.325, 0.795])

    # the stirring: over-tilt target, common up to the crossing, then a hump of length D
    for R in (done if final else done[:-1]):
        ab.plot(R[0], R[2], color=FADE, lw=0.8)
    ab.plot(s_pre, b_pre, color=fs.INK, lw=1.6)
    ab.plot(cur[0], cur[2], color=fs.ORANGE, lw=2.0)
    ab.axvline(sv, color=fs.MUTED, lw=0.8, ls=(0, (1, 2)))
    ab.axhline(1.0, color=fs.MUTED, lw=0.6)
    ab.set_xlim(0, S_MAX)
    ab.set_ylim(0, 1.42)
    ab.set_yticks([0, 1])
    ab.tick_params(labelbottom=False)
    ab.set_ylabel("over-tilt", fontsize=9.5)
    ab.text(0.12, 1.08, "ramp and coast:\nthe same for every D", fontsize=9, color=fs.INK, va="bottom")
    ab.text(sv + 0.08, 0.45, f"hump of length D = {D:.3f}", fontsize=9.5, color=fs.ORANGE,
            ha="left", va="center")
    ab.set_title("One stage per hump length D", fontsize=10.5, loc="left")

    # the landing slope r = V / Theta along each run
    for R in (done if final else done[:-1]):
        ar.plot(R[0], R[1], color=FADE, lw=0.8)
    ar.plot(s_pre, r_pre, color=fs.INK, lw=1.6)
    ar.plot(cur[0], cur[1], color=fs.GREEN if final else fs.BLUE, lw=2.0)
    ends_s = [R[0][-1] for R in done]
    ends_r = [R[3] for R in done]
    ar.plot(ends_s, ends_r, "o", color=fs.BLUE, ms=2.6, alpha=0.55)
    ar.plot([cur[0][-1]], [cur[3]], "o", color=fs.GREEN if final else fs.BLUE, ms=7)
    ar.axhline(0, color=fs.INK, lw=0.7)
    ar.axvline(sv, color=fs.MUTED, lw=0.8, ls=(0, (1, 2)))
    ar.text(sv - 0.04, -0.035, f"crossing $s_v$ = {sv:.3f}", fontsize=9, color=fs.MUTED, ha="right")
    ar.set_xlim(0, S_MAX)
    ar.set_ylim(-0.05, 0.33)
    ar.set_xlabel("slow time s")
    ar.set_ylabel(r"landing slope $r = V/\Theta$", fontsize=9.5)
    if final:
        ar.text(S_MAX - 0.05, 0.322, f"parked: r = 0 at s = {sv + D_land:.3f}", fontsize=9.5,
                color=fs.GREEN, ha="right", va="top")
    else:
        ar.text(S_MAX - 0.05, 0.322, f"ends at r = {cur[3]:+.4f}", fontsize=9.5, color=fs.BLUE,
                ha="right", va="top")

    # the landing function, one value per run
    af.axvspan(D_LO, ZLO, color=fs.SKY, alpha=0.16, zorder=0)
    af.axvline(ZHI, color=fs.VERMILION, lw=1.1)
    af.axhline(0, color=fs.INK, lw=0.7)
    af.text(0.24, 0.012, f"certified r > 0 for\nD up to {ZLO:.6f}", fontsize=9, color=fs.BLUE)
    af.text(ZHI + 0.014, 0.02, f"certified r < 0 at D = {ZHI:.6f}", fontsize=9, color=fs.VERMILION,
            rotation=90, ha="left", va="bottom")
    af.plot([ROOT_LO, ROOT_LO, ROOT_HI, ROOT_HI], [0.285, 0.295, 0.295, 0.285], color=fs.INK, lw=1.0)
    af.text((ROOT_LO + ROOT_HI) / 2, 0.30, "root window", fontsize=9, ha="center", va="bottom")
    af.plot(Ds, f_vals[:len(Ds)], color=fs.BLUE, lw=1.4)
    af.plot(Ds, f_vals[:len(Ds)], "o", color=fs.BLUE, ms=2.6, alpha=0.55)
    if final:
        af.axvline(D_land, color=fs.GREEN, lw=1.4)
        af.plot([D_land], [0], "o", color=fs.GREEN, ms=7)
        af.text(D_land - 0.03, -0.042, f"first zero $D_{{land}}$ = {D_land:.4f}", fontsize=9.5,
                color=fs.GREEN, ha="right", va="bottom")
    else:
        af.plot([D], [cur[3]], "o", color=fs.BLUE, ms=7)
    af.set_xlim(D_LO, 1.75)
    af.set_ylim(-0.05, 0.33)
    af.set_xticks([0.2, 0.6, 1.0, 1.4])
    af.set_xlabel("hump length D")
    af.set_ylabel("r at the end of the stage", fontsize=9.5)
    af.set_title("Its sign is the landing function", fontsize=10.5, loc="left")


fs.setup()
FRAMES = [(n, False) for n in range(1, len(RUNS) + 1)] + [(len(RUNS), True)]
images = []
for n, final in FRAMES:
    fig = fs.plt.figure(figsize=(fs.WIDTH, 4.6))
    draw(fig, n, final)
    fs.check_no_dashes(fig)
    buf = io.BytesIO()
    fig.savefig(buf, format="png", dpi=80, facecolor="white")
    fs.plt.close(fig)
    buf.seek(0)
    images.append(Image.open(buf).convert("RGB").quantize(colors=56, method=Image.MEDIANCUT))
durations = [100] * (len(images) - 1) + [1800]
out = fs.ASSETS / "ch09-hump-sweep.gif"
images[0].save(out, save_all=True, append_images=images[1:], duration=durations, loop=0, optimize=True)
print("frames", len(images), "gif bytes", out.stat().st_size)
fig = fs.plt.figure(figsize=(fs.WIDTH, 4.6))
draw(fig, len(RUNS), True)
print(fs.save(fig, "ch09-hump-sweep.png"))
