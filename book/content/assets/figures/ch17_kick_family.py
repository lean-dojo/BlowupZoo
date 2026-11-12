"""The first stage run for a family of kick strengths, and the landing function forming during the kick.

Data: the reduced first stage of ch17_stage_timeline.py, imported from it. On the clock tau = Gam (t
- t_a) the new layer obeys dX/dtau = Y, dY/dtau = r(tau) X with X = Theta/Theta(t_a) and Y =
Omega/Omega(t_a). These are the stage equations of AffineCore.StageField.fieldWith with the first
stage coefficients AffineCore.Readings.acoef and AffineCore.Readings.bcoef
(AffineCore.LemmaS.FirstStageFrame), in the form AffineCore.LemmaS.FirstStageSteerAt states them on
the steer, where r is AffineCore.LemmaS.firstStagePrescription, the prescription
AffineCore.SkeletonReadout.ZsteerAt divided by sin sStar: r = 1 in growth and blend and r = 1 -
eta(tau - 1) - mu eta2(Lam (tau - 2)) in the steer, with mu = lam / sin sStar. The ray slope Y/X is
the normalised slope AffineCore.LemmaS.firstStageSlope, whose Riccati law dV/dtau = r - V^2 is the
last clause of FirstStageSteerAt. One solution per kick strength is the kick family
AffineCore.Protocol.StageSetup.family, read out by AffineCore.Protocol.familyReadout, and
AffineCore.LemmaS.FirstStageSteer asks FirstStageSteerAt for every member. Omega(t_b) is
AffineCore.Protocol.StageSetup.landing, and the kick of the stage is the least root
AffineCore.Protocol.StageSetup.lam, taken by AffineCore.ODE.leastRoot on [0, lamMax]. What the
animation shows (negative at mu = 0, positive at lamMax, a least root inside [Lambda1/2 - 1/4,
Lambda1]) is AffineCore.LemmaS.FirstKickChoice and the first stage clause of
AffineCore.LemmaS.LemSPlus.
Parameters: the witness AffineCore.DesignParams.AdmissibleInhabited.designW, with eta =
smoothTransition and eta2 = eta2Raw / eta2Mass (AffineCore.DesignParams.AdmissibleInhabited.eta2W),
where eta2Mass = 1/4 by quadrature, so H2 = AffineCore.DesignParams.AdmissibleInhabited.H2W = 6,
Lambda1 = Lam = 36 (AffineCore.steerRate) and cLam = 3, so lamMax / sin sStar = cLam Lambda1 = 108
(AffineCore.steerRange); blendLen = 1 and steerLen = 1 + 1/Lambda1 (AffineCore.Protocol.scheduleOf).
The landing function is drawn on the grid of 109 kicks mu = 0, 1, ..., 108, and five kicks are
followed in the phase plane: mu = 0, the ends 17.75 and 36 of the Lemma S range, the least root
(found by brentq on the landing function, 24.21) and lamMax = 108. Integrator: the fixed step RK4 of
ch17_stage_timeline.run, step 1e-4 in tau, started at t_a from X = Y = 1; before t_a the stage is
the exact growing mode X = Y = e^tau (AffineCore.LemmaS.FirstStageGrowth), shown from tau = -2.
Frames are uniform in tau up to the kick and denser in the kick clock Lam (tau - 2) where eta2 is
nonzero.
Writes ch17-kick-family.gif and a still ch17-kick-family.png of the last frame.
"""

from __future__ import annotations

import io
import sys
from pathlib import Path

import numpy as np
from PIL import Image
from scipy.optimize import brentq

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402
from ch17_stage_timeline import BLEND, GRID, LAM, LAMBDA1, MU_MAX, STEER, landing, r_parts, run  # noqa: E402

fs.setup()
plt = fs.plt

KICK0 = BLEND + 1.0                 # the kick occupies the last 1/Lam of the clock
TB = BLEND + STEER
MU_GRID = np.linspace(0.0, MU_MAX, 109)


def least_root():
    mus = np.linspace(0, MU_MAX, 217)
    L = landing(mus)
    i = int(np.argmax(L >= 0))
    return brentq(lambda m: float(landing(m)[0]), mus[i - 1], mus[i], xtol=1e-10)


MU_ROOT = least_root()
FAN = [(0.0, fs.BLUE, "0"), (LAMBDA1 / 2 - 0.25, fs.SKY, f"{LAMBDA1 / 2 - 0.25:.2f}"),
       (MU_ROOT, fs.VERMILION, f"{MU_ROOT:.2f}"), (LAMBDA1, fs.GREEN, f"{LAMBDA1:.0f}"),
       (MU_MAX, fs.PURPLE, f"{MU_MAX:.0f}")]
FAN_MU = np.array([m for m, _, _ in FAN])
XS, YS = run(np.concatenate([MU_GRID, FAN_MU]))
NG = len(MU_GRID)
A_R, B_R = r_parts(GRID)


def state(s):
    """X and Y of every kick (grid then fan) at clock s = Gam (t - t_a)."""
    if s <= 0:
        e = np.exp(s)
        return np.full(XS.shape[1], e), np.full(XS.shape[1], e)
    i = min(int(round(s / (GRID[1] - GRID[0]))), len(GRID) - 1)
    return XS[i], YS[i]


def trail(s, j):
    """The path of fan member j from s = -2 to s."""
    pre = np.linspace(-2.0, min(s, 0.0), 60)
    xs, ys = list(np.exp(pre)), list(np.exp(pre))
    if s > 0:
        i = min(int(round(s / (GRID[1] - GRID[0]))), len(GRID) - 1)
        idx = np.unique(np.concatenate([np.arange(0, i + 1, 40), [i]]))
        xs += list(XS[idx, NG + j])
        ys += list(YS[idx, NG + j])
    return np.array(xs), np.array(ys)


def phase_name(s):
    if s >= TB - 1e-9:
        return f"landed at t_b, Γ(t_b − t_a) = {TB:.3f}"
    if s < 0:
        return f"growth, Γ(t − t_a) = {s:.2f}"
    if s < BLEND:
        return f"blend, Γ(t − t_a) = {s:.2f}"
    if s < KICK0:
        return f"steer, Γ(t − t_a) = {s:.2f}"
    return f"kick, Λ(Γ(t − t₁) − 1) = {LAM * (s - KICK0):.2f}"


def draw(fig, s):
    X, Y = state(s)
    ax = fig.add_axes([0.075, 0.13, 0.4, 0.72])
    bx = fig.add_axes([0.585, 0.13, 0.39, 0.72])

    # Phase plane of the new layer.
    d = np.linspace(0, 5.4, 2)
    ax.plot(d, d, color=fs.MUTED, lw=0.9, ls=(0, (4, 3)))
    ax.text(0.75, 1.15, "growing mode, V = 1", fontsize=9, color=fs.MUTED, ha="left", va="bottom",
            rotation=40.5, rotation_mode="anchor")
    ax.axhline(0, color=fs.INK, lw=0.7)
    ax.text(0.9, -0.12, "landed: Ω = 0", fontsize=9, color=fs.INK, va="top")
    ir = NG + 2
    ax.plot([0, X[ir]], [0, Y[ir]], color=fs.MUTED, lw=0.8)
    YLO = -3.0
    for j, (mu, col, lab) in reversed(list(enumerate(FAN))):
        xs, ys = trail(s, j)
        lw = 2.2 if j == 2 else 1.4
        ax.plot(xs, ys, color=col, lw=lw, zorder=3 + (j == 2))
        x, y = X[NG + j], Y[NG + j]
        if y > YLO:
            ax.plot([x], [y], "o", color=col, ms=6 if j == 2 else 4.5, zorder=5, clip_on=False)
        if s < KICK0 + 0.3 / LAM:
            continue
        if y > YLO + 0.15:
            ax.text(x + 0.15, y, lab, fontsize=9, color=col, va="center",
                    fontweight="bold" if j == 2 else "normal")
        else:
            verb = "lands" if s >= TB - 1e-9 else "is now"
            ax.annotate(f"{lab} {verb} at\nY = {y:.1f}, below", xy=(x, YLO), xytext=(4.9, -2.1),
                        fontsize=9, color=col, ha="right", va="center",
                        arrowprops=dict(arrowstyle="-|>", color=col, lw=0.9))
    if s >= KICK0 + 0.3 / LAM:
        ax.text(7.0, 5.25, "λ / sin s*", fontsize=9, color=fs.INK, ha="left", va="center")
    a, b = r_parts(np.array([max(s, 0.0)]))
    r = float(a[0] - MU_ROOT * b[0]) if s > 0 else 1.0
    v = Y[ir] / X[ir]
    v = 0.0 if abs(v) < 5e-3 else v
    ax.text(0.03, 0.97, f"least root kick:\ntilt r = ζ₀ / sin s* = {r:.2f}\nslope V = Y/X = {v:.2f}",
            transform=ax.transAxes, fontsize=9, va="top", ha="left", color=fs.VERMILION,
            bbox=dict(facecolor="white", edgecolor=fs.LINE, boxstyle="round,pad=0.3"))
    ax.set_xlim(0, 8.6)
    ax.set_ylim(YLO, 5.6)
    ax.set_xlabel("X = Θ / Θ(t_a)")
    ax.set_ylabel("Y = Ω / Ω(t_a)")
    ax.set_title("the new layer, one path per kick λ", fontsize=10.5)

    # Omega(t; lambda) over all kicks at the current time.
    lo, hi = LAMBDA1 / 2 - 0.25, LAMBDA1
    bx.axvspan(lo, hi, color=fs.GREEN, alpha=0.15, lw=0)
    bx.text((lo + hi) / 2, 15.2, "Lemma S\nrange", ha="center", va="top", fontsize=9, color=fs.GREEN)
    bx.axhline(0, color=fs.INK, lw=0.7)
    bx.plot(MU_GRID, -Y[:NG], color=fs.INK, lw=1.6)
    for j, (mu, col, _) in enumerate(FAN):
        bx.plot([mu], [-Y[NG + j]], "o", color=col, ms=6 if j == 2 else 4.5, zorder=5)
    if s >= TB - 1e-9:
        bx.annotate(f"least root {MU_ROOT:.2f}", xy=(MU_ROOT, 0), xytext=(MU_ROOT + 18, -3.6),
                    fontsize=9, color=fs.VERMILION,
                    arrowprops=dict(arrowstyle="-|>", color=fs.VERMILION, lw=0.9))
        bx.text(60, 4.0, "the landing\nfunction Ω(t_b; λ)", fontsize=9, color=fs.INK, ha="left")
        bx.text(4, -Y[NG] - 0.15, f"{-Y[NG]:.2f} at λ = 0", fontsize=9, color=fs.BLUE, va="center")
        bx.text(MU_MAX - 2, -Y[-1] + 0.2, f"{-Y[-1]:.2f}", fontsize=9, color=fs.PURPLE, ha="right",
                va="bottom")
    bx.set_xlim(-2, MU_MAX + 2)
    bx.set_ylim(-5.5, 16.5)
    bx.set_xlabel("kick λ / sin s*")
    bx.set_ylabel("Ω(t; λ) / |Ω(t_a)|")
    bx.set_title("vorticity at this time, every kick", fontsize=10.5)
    fig.suptitle(f"first stage, {phase_name(s)}", fontsize=11, y=0.985)


def frame_times():
    growth = np.linspace(-2.0, 0.0, 7, endpoint=False)
    blend = np.linspace(0.0, BLEND, 7, endpoint=False)
    turn = np.linspace(BLEND, KICK0, 12, endpoint=False)
    u = np.concatenate([[0.0, 0.125], np.linspace(0.25, 0.75, 21), [0.875, 1.0]])
    kick = KICK0 + u / LAM
    return np.concatenate([growth, blend, turn, kick])


def main():
    print(f"least root mu = {MU_ROOT:.2f}, Lemma S range [{LAMBDA1 / 2 - 0.25:.2f}, {LAMBDA1:.0f}], "
          f"muMax = {MU_MAX:.0f}")
    print("fan kicks:", " ".join(f"{m:.2f}" for m in FAN_MU))
    print("landing Omega(t_b)/|Omega(t_a)| at the fan kicks:", " ".join(f"{-y:.2f}" for y in YS[-1, NG:]))
    print(f"landing at mu = 0: {-YS[-1, 0]:.2f}, at mu = {MU_MAX:.0f}: {-YS[-1, NG - 1]:.2f}")
    i0 = int(round(KICK0 / (GRID[1] - GRID[0])))
    print(f"at the kick start X = {XS[i0, 0]:.2f}, Y = {YS[i0, 0]:.2f}, V = {YS[i0, 0] / XS[i0, 0]:.2f}; "
          f"X(t_b) at the least root = {XS[-1, NG + 2]:.2f}")
    print(f"least tilt r at the least root = {(A_R - MU_ROOT * B_R).min():.2f}; growth shown from tau = -2")
    times = frame_times()
    frames = []
    for s in times:
        fig = plt.figure(figsize=(fs.WIDTH, 4.3))
        draw(fig, s)
        fs.check_no_dashes(fig)
        buf = io.BytesIO()
        fig.savefig(buf, format="png", dpi=80, facecolor="white")
        plt.close(fig)
        buf.seek(0)
        frames.append(Image.open(buf).convert("RGB").quantize(colors=56, method=Image.MEDIANCUT))
    durations = [100] * (len(frames) - 1) + [1800]
    out = fs.ASSETS / "ch17-kick-family.gif"
    frames[0].save(out, save_all=True, append_images=frames[1:], duration=durations, loop=0,
                   optimize=True)
    print("frames", len(frames), "gif bytes", out.stat().st_size)
    fig = plt.figure(figsize=(fs.WIDTH, 4.3))
    draw(fig, times[-1])
    fs.save(fig, "ch17-kick-family.png")


if __name__ == "__main__":
    main()
