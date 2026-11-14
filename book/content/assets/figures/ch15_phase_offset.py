"""Two consecutive nodes drifting apart while the phase offset between them stays fixed.

Data: a model run of the node equations of the ring tower, not the tower's own nodes, whose
velocities the source only bounds. Node j moves with the steering plus the layers older than j,
read at the node (field `nodes` of EulerBlowup.Ring.Tower.TowerData.NodeKinematics, with the
velocity EulerBlowup.Ring.Tower.TowerData.Vlt), so node m + 1 feels the velocity of layer m and
node m does not. The wave vector of layer m is carried by its background, xi' = -(DU)^T xi
(BoussinesqBlowup.Layer.hasDerivWithinAt_xiN). The velocity of layer m is a shear along its crests with
gradient Omega xiHatPerp <xiHat, .> at node m, the shape that the field `vel` of
EulerBlowup.Ring.Tower.SiteJetBoundsRing asks for. The plotted quantities are those of
EulerBlowup.Ring.Tower.TowerData: sepVec = node (m + 1) - node m, xiHat, xiHatPerp, Nprime = |xi|,
sepPerp = <xiHat, sepVec>, sepPar = <xiHatPerp, sepVec> and phaseOff = <xi, sepVec>. The bound on
the derivative of phaseOff by the leftover terms is the field `normal_eq` of
EulerBlowup.Ring.Tower.DriftHyps, the hypothesis of EulerBlowup.Ring.Tower.node_separation_le.
Model, in the frame of node m (put at the origin): the background is linear, U(x) = A x with
A = [[0, 0.1], [0.4, 0]], a shear 0.5 x_0 e_1 standing for an older layer plus a rotation at rate
-0.1 standing for the steering, which near the centre is a rotation (EulerBlowup.Ring.ReducedSystem.vSt with
the profile BoussinesqBlowup.ReducedSystem.steerH); coordinates are numbered from 0 as in the Lean source. Layer m has velocity u(x) = (Omega/|xi|) J xiHat sin <xi, x> with
Omega = 0.6 and J the quarter turn of xiHatPerp; xi(0) = (0, 4); sepVec(0) = (2 pi/10)/4 xiHat +
0.25 xiHatPerp, so phaseOff(0) = 2 pi/10. In this model the four leftover terms of the chapter's
equation for d/dt <xi, delta> (the velocity of layer m at node m, the error of its jet and the two
Taylor remainders) are zero or point along the crests, so their pairing with xi is zero and
phaseOff stays constant; the script prints its largest change.
Integrated on 0 <= t <= 8 with scipy's DOP853, rtol 1e-11, atol 1e-13, together with the running
integrals of the two large terms <xi, A delta> and <xi', delta>, which cancel.
Writes ch15-phase-offset.gif and a still ch15-phase-offset.png of the last frame.
"""

from __future__ import annotations

import io
import sys
from pathlib import Path

import numpy as np
from PIL import Image
from scipy.integrate import solve_ivp

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

A = np.array([[0.0, 0.1], [0.4, 0.0]])
J = np.array([[0.0, -1.0], [1.0, 0.0]])
OMEGA = 0.6
XI0 = np.array([0.0, 4.0])
PHI0 = 2 * np.pi / 10
T_END = 8.0


def unit(v):
    return v / np.linalg.norm(v)


def rhs(t, y):
    xi, d = y[:2], y[2:4]
    n = np.linalg.norm(xi)
    u = OMEGA / n * (J @ (xi / n)) * np.sin(xi @ d)
    dxi = -A.T @ xi
    return np.concatenate([dxi, A @ d + u, [xi @ (A @ d), dxi @ d]])


xh0 = unit(XI0)
d0 = PHI0 / np.linalg.norm(XI0) * xh0 + 0.25 * (J @ xh0)
sol = solve_ivp(rhs, (0, T_END), np.concatenate([XI0, d0, [0.0, 0.0]]), method="DOP853",
                rtol=1e-11, atol=1e-13, dense_output=True)
ts = np.linspace(0, T_END, 801)
Y = sol.sol(ts)
XI, D = Y[:2], Y[2:4]
NP = np.linalg.norm(XI, axis=0)
XH = XI / NP
XP = np.array([-XH[1], XH[0]])
PHI = np.sum(XI * D, axis=0)
PERP = np.sum(XH * D, axis=0)
PAR = np.sum(XP * D, axis=0)
I_D, I_XI = Y[4], Y[5]
SPACING = 2 * np.pi / NP
turn = np.degrees(np.arctan2(XI[1, -1], XI[0, -1]) - np.arctan2(XI[1, 0], XI[0, 0]))
print(f"A = {A.tolist()}: shear {A[1, 0] + A[0, 1]:.1f} plus rotation {-A[0, 1]:.1f}; "
      f"Omega = {OMEGA}, xi(0) = {XI0.tolist()}, phaseOff(0) = 2 pi/10, sepPar(0) = 0.25, "
      f"t in [0, {T_END:.0f}]")
print("eigenvalues of A", np.linalg.eigvals(A).real)
print(f"phaseOff(0) = {PHI[0]:.6f}, largest |phaseOff - phaseOff(0)| = {np.abs(PHI - PHI[0]).max():.2e}")
print(f"|xi|: {NP[0]:.2f} -> {NP[-1]:.2f}; crests turn by {turn:.1f} degrees; "
      f"crest spacing {SPACING[0]:.3f} -> {SPACING[-1]:.3f}")
print(f"sepPar: {PAR[0]:.3f} -> {PAR[-1]:.3f} (factor {PAR[-1] / PAR[0]:.2f}); "
      f"sepPerp: {PERP[0]:.4f} -> {PERP[-1]:.4f}")
print(f"sepPerp / crest spacing = {np.min(PERP / SPACING):.6f} .. {np.max(PERP / SPACING):.6f}")
print(f"running integrals at t = 8: <xi, A delta> {I_D[-1]:.3f}, <xi', delta> {I_XI[-1]:.3f}, "
      f"sum {I_D[-1] + I_XI[-1]:.1e}; |xi| |delta| at t = 8: {NP[-1] * np.hypot(*D[:, -1]):.1f}")

R = 2.4
grid = np.linspace(-R, R, 601)
X0, X1 = np.meshgrid(grid, grid)
TINT = fs.plt.matplotlib.colors.LinearSegmentedColormap.from_list("tint", ["#ffffff", fs.SKY])
WHITE = dict(facecolor="white", edgecolor="none", pad=1.2, alpha=0.85)


def draw(fig, t):
    i = int(round(t / T_END * (len(ts) - 1)))
    xi, d = XI[:, i], D[:, i]
    xh, xp = XH[:, i], XP[:, i]
    ax = fig.add_axes([0.01, 0.07, 0.44, 0.83])
    bands = (np.sin(xi[0] * X0 + xi[1] * X1) > 0).astype(float)
    ax.imshow(bands, extent=(-R, R, -R, R), origin="lower", cmap=TINT, vmin=0, vmax=3.2,
              interpolation="nearest")
    L = np.array([-4.0, 4.0])
    ax.plot(L * xp[0], L * xp[1], color=fs.BLUE, lw=1.0)
    ax.plot(PERP[i] * xh[0] + L * xp[0], PERP[i] * xh[1] + L * xp[1], color=fs.GREEN, lw=1.0)
    ax.plot(D[0, :i + 1], D[1, :i + 1], color=fs.GREEN, lw=1.0, alpha=0.7)
    foot = PERP[i] * xh
    fs.arrow(ax, (0, 0), tuple(foot), color=fs.VERMILION, linewidth=2.0, shrink=0)
    fs.arrow(ax, tuple(foot), tuple(d), color=fs.ORANGE, linewidth=2.0, shrink=0)
    ax.plot([0], [0], "o", color=fs.BLUE, ms=7, mec="white", zorder=5)
    ax.plot([d[0]], [d[1]], "o", color=fs.GREEN, ms=7, mec="white", zorder=5)
    ax.text(0.18, -0.12, "node m", color=fs.BLUE, fontsize=9.5, ha="left", va="top", bbox=WHITE)
    ax.text(d[0] - 0.16, d[1] - 0.1, "node m + 1", color=fs.GREEN, fontsize=9.5, ha="right",
            va="top", bbox=WHITE)
    base = np.array([1.35, -2.1])
    fs.arrow(ax, tuple(base), tuple(base + 0.7 * xh), color=fs.INK, linewidth=1.6, shrink=0)
    ax.text(*(base + 0.88 * xh), "ξ", fontsize=12, color=fs.INK, ha="center", va="center")
    ax.text(-2.3, 2.25, "blue line: phase 0 of layer m\ngreen line: phase Φ", fontsize=8.5,
            color=fs.INK, va="top", bbox=WHITE)
    ax.set_xlim(-R, R)
    ax.set_ylim(-R, R)
    ax.axis("off")
    ax.set_title(f"t = {t:4.2f}, in the frame of node m", fontsize=10)

    ax2 = fig.add_axes([0.56, 0.58, 0.41, 0.33])
    ax2.plot(ts, I_D, color=fs.BLUE, lw=1.5)
    ax2.plot(ts, I_XI, color=fs.ORANGE, lw=1.5)
    ax2.plot(ts, PHI - PHI[0], color=fs.VERMILION, lw=2.0)
    for arr, col in ((I_D, fs.BLUE), (I_XI, fs.ORANGE), (PHI - PHI[0], fs.VERMILION)):
        ax2.plot([ts[i]], [arr[i]], "o", color=col, ms=5)
    ax2.text(5.6, 3.9, "∫⟨ξ′, δ⟩ dt", color=fs.ORANGE, fontsize=9, ha="right", va="bottom")
    ax2.text(5.6, -3.9, "∫⟨ξ, Aδ⟩ dt", color=fs.BLUE, fontsize=9, ha="right", va="top")
    ax2.text(7.9, 0.5, "Φ(t) − Φ(0), their sum", color=fs.VERMILION, fontsize=9, ha="right",
             va="bottom")
    ax2.set_xlim(0, T_END)
    ax2.set_ylim(-6.2, 6.2)
    ax2.tick_params(labelbottom=False)
    ax2.set_ylabel("radians", fontsize=9)
    ax2.set_title(f"Φ = ⟨ξ, δ⟩ stays {PHI[0]:.3f}: the two large terms cancel", fontsize=9.5)

    ax3 = fig.add_axes([0.56, 0.12, 0.41, 0.38])
    ax3.semilogy(ts, PAR, color=fs.ORANGE, lw=1.6)
    ax3.semilogy(ts, SPACING, color=fs.MUTED, lw=1.2, ls=(0, (4, 3)))
    ax3.semilogy(ts, PERP, color=fs.VERMILION, lw=1.6)
    for arr, col in ((PAR, fs.ORANGE), (SPACING, fs.MUTED), (PERP, fs.VERMILION)):
        ax3.plot([ts[i]], [arr[i]], "o", color=col, ms=5)
    ax3.text(7.9, PAR[-1] * 1.3, "δ∥, along the crests", color=fs.ORANGE, fontsize=9,
             ha="right", va="bottom")
    ax3.text(0.15, SPACING[0] * 1.2, "crest spacing 2π/|ξ|", color=fs.MUTED, fontsize=9,
             ha="left", va="bottom")
    ax3.text(7.9, PERP[-1] * 0.75, f"δ⊥ = Φ/|ξ|, {PERP[0] / SPACING[0]:.2f} of a spacing", color=fs.VERMILION,
             fontsize=9, ha="right", va="top")
    ax3.set_xlim(0, T_END)
    ax3.set_ylim(0.008, 8)
    ax3.set_xlabel("time t", fontsize=9)
    ax3.set_ylabel("length", fontsize=9)


fs.setup()
frames = []
for t in np.linspace(0, T_END, 50):
    fig = fs.plt.figure(figsize=(fs.WIDTH, 4.3))
    draw(fig, t)
    fs.check_no_dashes(fig)
    buf = io.BytesIO()
    fig.savefig(buf, format="png", dpi=80, facecolor="white")
    fs.plt.close(fig)
    buf.seek(0)
    frames.append(Image.open(buf).convert("RGB").quantize(colors=56, method=Image.MEDIANCUT))
durations = [100] * (len(frames) - 1) + [1800]
out = fs.ASSETS / "ch15-phase-offset.gif"
frames[0].save(out, save_all=True, append_images=frames[1:], duration=durations, loop=0, optimize=True)
print("gif bytes", out.stat().st_size)
fig = fs.plt.figure(figsize=(fs.WIDTH, 4.3))
draw(fig, T_END)
fs.save(fig, "ch15-phase-offset.png")
