"""The background swirl of the ring design turned about the axis into the initial ring of rotation.

Data: the geometry and the background swirl that EulerBlowup.Ring.SolutionConstruction.ringDesignExists builds:
ring radius r0 = 4, axial position 0 and core radius R0 = 1, and the background swirl
EulerBlowup.Ring.Tower.RingBaseParams.GamBar, Gbar(y) = Gbar0 eta(|y|), with Gbar0 = 1e5 r0^3 / 2 =
3.2e6 and a radial cutoff eta that is 1 for |y| <= R0/2 and 0 for |y| >= R0 (the fields η_one and
η_zero of EulerBlowup.Ring.Tower.RingBaseParams). The cutoff comes from a steering cutoff
(EulerBlowup.Ring.ReducedSystem.SteerCutoff) that EulerBlowup.Ring.SolutionConstruction.steerCutoff_exists takes to be a
Mathlib ContDiffBump with radii 1/2 and 1, whose profile between the two radii is the unnamed base
someContDiffBumpBase. So the picture shows only what the source fixes: the plateau |y| <= 1/2
where Gbar = Gbar0, the shell 1/2 < |y| < 1 where Gbar falls to 0, and nothing outside. The
designed swirl EulerBlowup.Ring.SolutionConstruction.Designed.Gam is Gbar plus the wave layers; the layers are not
drawn. At time zero the vorticity of the design vanishes, so the initial velocity is
u(0) = liftSwirl r0 0 (Gam 0) (EulerBlowup.Ring3D.uR3_data). The lift EulerBlowup.Ring3D.liftSwirl
is (Gam (merid x) / r) e_phi with EulerBlowup.Ring3D.merid x = (x_2, r - r0), the same field in
every plane through the axis. By EulerBlowup.Ring3D.curl3_lift with zero meridional velocity, the
lift of Gbar has curl -(d_z Gbar / r) e_r + (d_r Gbar / r) e_z, which is tangent to the circles
|y| = const and vanishes off the shell; the circle |y| = 3/4 is drawn in twelve planes 30 degrees
apart. The swirl speed Gbar0 / r in the plateau, between r = 3.5 and 4.5, is printed. The grey
strip r < r0/2 is where EulerBlowup.Ring.Theorem01primeStatement' asks u(0) to vanish.
The right panel is an orthographic view, elevation 24 degrees and azimuth -30 degrees, of the
half-plane turned by phi from 0 to 360 degrees in 38 frames, after which the view turns to azimuth
20 degrees in 10 frames. The turned half-plane leaves behind the wire frame of the solid torus
EulerBlowup.Ring3D.solidTorus of radius R0, the circle |y| = 3/4 and the swirl velocity along the
core circle r = r0. Elements on the viewer's side of the plane of the half-plane are drawn over it,
the others under it.
Writes ch16-initial-ring.gif and a still ch16-initial-ring.png of the last frame.
"""

from __future__ import annotations

import io
import sys
from pathlib import Path

import numpy as np
from matplotlib.patches import Polygon
from PIL import Image

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

R0_RING = 4.0
R_CORE = 1.0
GBAR0 = 1e5 * R0_RING ** 3 / 2
PLATEAU = R_CORE / 2
LOOP = 0.75
ARROW = 1.3
EL = np.deg2rad(24.0)
N_SWEEP, N_HOLD = 38, 10
speed_out = GBAR0 / (R0_RING + PLATEAU)
speed_in = GBAR0 / (R0_RING - PLATEAU)
print(f"Gbar0 = {GBAR0:.3e}; swirl speed Gbar0/r in the plateau from {speed_out:.3e} (r = 4.5) "
      f"to {speed_in:.3e} (r = 3.5); statement torus radius r0/4 + r0/1e7 = {R0_RING / 4 + R0_RING / 1e7:.7f}")

print(f"r0 = {R0_RING:.0f}, core radius {R_CORE:.0f}, plateau radius {PLATEAU}, vorticity circle "
      f"|y| = {LOOP} in {len(range(0, 360, 30))} planes")
TH = np.linspace(0, 2 * np.pi, 121)
GB, GB0, VEL = r"$\bar\Gamma$", r"$\bar\Gamma_0$", r"$(\bar\Gamma/r)\,e_\varphi$"


def proj(P, az):
    """Orthographic view: screen x, screen y and depth (larger is farther)."""
    x, y, z = P
    x1 = x * np.cos(az) + y * np.sin(az)
    y1 = -x * np.sin(az) + y * np.cos(az)
    return x1, z * np.cos(EL) + y1 * np.sin(EL), y1 * np.cos(EL) - z * np.sin(EL)


def meridian(phi, rr, zz):
    return np.array([rr * np.cos(phi), rr * np.sin(phi), zz])


def circle(phi, rho):
    return meridian(phi, R0_RING + rho * np.cos(TH), rho * np.sin(TH))


def zo(depth, eps=0.0):
    return 50.0 - float(np.mean(depth)) + eps


def draw_key(ax):
    ax.axvspan(0, R0_RING / 2, color=fs.PAPER_2, zorder=0)
    ax.add_patch(Polygon(np.c_[R0_RING + R_CORE * np.cos(TH), R_CORE * np.sin(TH)], closed=True,
                         facecolor=fs.SKY, alpha=0.45, edgecolor=fs.MUTED, lw=0.8, zorder=1))
    ax.add_patch(Polygon(np.c_[R0_RING + PLATEAU * np.cos(TH), PLATEAU * np.sin(TH)], closed=True,
                         facecolor=fs.BLUE, alpha=0.8, edgecolor="none", zorder=2))
    ax.plot(R0_RING + LOOP * np.cos(TH), LOOP * np.sin(TH), color=fs.VERMILION, lw=1.4, zorder=3)
    ax.axvline(0, color=fs.INK, lw=2.0)
    ax.plot([R0_RING], [0], "o", color="white", ms=3, zorder=4)
    ax.text(0.12, 2.05, "axis", fontsize=9, va="top")
    ax.text(0.12, -2.05, "u(0) = 0\nfor r < r₀/2", fontsize=8.5, color=fs.MUTED, va="bottom")
    ax.text(R0_RING, 1.12, "shell: " + GB + " falls\nfrom " + GB0 + " to 0", fontsize=8.5, ha="center",
            va="bottom", color=fs.INK)
    ax.text(R0_RING, -1.12, GB + " = 0 for |y| ≥ 1", fontsize=8.5, ha="center", va="top",
            color=fs.INK)
    ax.text(0.12, 0.75, f"{GB} = {GB0}\n= {GBAR0 / 1e6:.1f}·10⁶\nfor |y| ≤ 1/2", fontsize=8.5,
            ha="left", va="center", color=fs.BLUE)
    fs.arrow(ax, (1.55, 0.45), (R0_RING - 0.2, 0.08), color=fs.BLUE, linewidth=0.9, shrink=0)
    ax.set_xlim(0, 5.6)
    ax.set_ylim(-2.2, 2.2)
    ax.set_aspect("equal")
    ax.set_xticks([0, 2, 4])
    ax.set_xlabel("r, distance to the axis", fontsize=9)
    ax.set_ylabel("z", fontsize=9)
    ax.set_title("the half-plane, every φ alike", fontsize=10)
    ax.grid(False)


def draw_3d(ax, phi, az):
    card = phi < 2 * np.pi - 1e-9
    rect = meridian(phi, np.array([0.0, 5.4, 5.4, 0.0]), np.array([-1.4, -1.4, 1.4, 1.4]))
    normal = np.array([-np.sin(phi), np.cos(phi), 0.0])
    view = np.array([-np.sin(az) * np.cos(EL), np.cos(az) * np.cos(EL), -np.sin(EL)])
    toward = -(normal @ view)

    def order(P, eps=0.0, wire=False):
        """Depth order, and with the card up: above it on the viewer's side of its plane, else
        below. The wire frame always goes below, so that it never crosses the discs on the card."""
        z = zo(proj(P, az)[2], eps)
        if not card:
            return z
        front = (normal @ np.mean(P, axis=1)) * toward > 0
        return z + 100 if front and not wire else z - 100

    def line(P, eps=0.0, wire=False, **kw):
        X, Y, _ = proj(P, az)
        ax.plot(X, Y, zorder=order(P, eps, wire), solid_capstyle="round", **kw)

    # Wire frame of the solid torus swept so far: meridian circles and four parallels.
    for p in np.deg2rad(np.arange(0, 360, 30)):
        if p <= phi + 1e-9:
            line(circle(p, R_CORE), wire=True, color=fs.LINE, lw=0.8)
    edges = np.linspace(0, phi, max(2, int(np.degrees(phi) / 10) + 1))
    for a0, a1 in zip(edges[:-1], edges[1:]):
        ps = np.linspace(a0, a1, 6)
        for rr, zz in ((R0_RING + R_CORE, 0.0), (R0_RING - R_CORE, 0.0), (R0_RING, R_CORE),
                       (R0_RING, -R_CORE)):
            line(meridian(ps, rr + 0 * ps, zz + 0 * ps), wire=True, color=fs.LINE, lw=0.8)
    # Vorticity circles |y| = 3/4 and the swirl velocity along the core, in the planes passed.
    for p in np.deg2rad(np.arange(0, 360, 30)):
        if p <= phi + 1e-9:
            line(circle(p, LOOP), color=fs.VERMILION, lw=1.3)
    for p in np.deg2rad(np.arange(15, 360, 30)):
        if p + ARROW / R0_RING <= phi + 1e-9:
            P0 = meridian(p, R0_RING, 0.0)
            t = np.array([-np.sin(p), np.cos(p), 0.0])
            P1 = P0 + ARROW * t
            X0, Y0, _ = proj(P0, az)
            X1, Y1, _ = proj(P1, az)
            ax.annotate("", xy=(X1, Y1), xytext=(X0, Y0), zorder=order(np.c_[P0, P1], 0.05),
                        arrowprops=dict(arrowstyle="-|>", color=fs.BLUE, lw=1.6, shrinkA=0,
                                        shrinkB=0))
    # The half-plane at angle phi, with the shell, the plateau and one vorticity circle on it.
    if card:
        X, Y, _ = proj(rect, az)
        base = 0.0
        ax.add_patch(Polygon(np.c_[X, Y], closed=True, facecolor=fs.PAPER_2, edgecolor=fs.MUTED,
                             lw=0.9, zorder=base))
        X, Y, _ = proj(circle(phi, R_CORE), az)
        ax.add_patch(Polygon(np.c_[X, Y], closed=True, facecolor=fs.SKY, alpha=0.5,
                             edgecolor=fs.MUTED, lw=0.8, zorder=base + 0.01))
        X, Y, _ = proj(circle(phi, PLATEAU), az)
        ax.add_patch(Polygon(np.c_[X, Y], closed=True, facecolor=fs.BLUE, alpha=0.8,
                             edgecolor="none", zorder=base + 0.02))
        X, Y, _ = proj(circle(phi, LOOP), az)
        ax.plot(X, Y, color=fs.VERMILION, lw=1.6, zorder=base + 0.03)
    X, Y, Dp = proj(np.array([[0.0, 0.0], [0.0, 0.0], [-2.4, 2.7]]), az)
    ax.plot(X, Y, color=fs.INK, lw=2.0, zorder=zo(Dp) + (100 if card else 0))
    ax.text(X[1] + 0.15, Y[1], "axis", fontsize=9, va="top")
    ax.set_xlim(-5.6, 5.6)
    ax.set_ylim(-3.55, 3.55)
    ax.set_aspect("equal")
    ax.axis("off")


def frame(k):
    n = N_SWEEP + N_HOLD
    phi = min(k / (N_SWEEP - 1), 1.0) * 2 * np.pi
    az = np.deg2rad(-30.0 + 50.0 * max(k - N_SWEEP + 1, 0) / N_HOLD)
    fig = fs.plt.figure(figsize=(fs.WIDTH, 4.4))
    axL = fig.add_axes([0.07, 0.13, 0.3, 0.78])
    draw_key(axL)
    axR = fig.add_axes([0.39, 0.1, 0.61, 0.8])
    draw_3d(axR, phi, az)
    if phi < 2 * np.pi - 1e-9:
        title = f"the half-plane turned by φ = {np.degrees(phi):3.0f}° about the axis"
    else:
        title = f"the lift of {GB}: the velocity {VEL} in the solid torus"
    axR.set_title(title, fontsize=10)
    fig.text(0.40, 0.075, f"blue arrows: swirl velocity {VEL}, from {speed_out / 1e5:.1f}·10⁵ "
             f"to {speed_in / 1e5:.1f}·10⁵ in the plateau", fontsize=8.5, color=fs.BLUE)
    fig.text(0.40, 0.025, f"red circles: vorticity lines of the lift of {GB}; its curl lies in the shell",
             fontsize=8.5, color=fs.VERMILION)
    return fig


fs.setup()
images = []
for k in range(N_SWEEP + N_HOLD):
    fig = frame(k)
    fs.check_no_dashes(fig)
    buf = io.BytesIO()
    fig.savefig(buf, format="png", dpi=80, facecolor="white")
    fs.plt.close(fig)
    buf.seek(0)
    images.append(Image.open(buf).convert("RGB").quantize(colors=48, method=Image.MEDIANCUT))
durations = [100] * (len(images) - 1) + [1800]
out = fs.ASSETS / "ch16-initial-ring.gif"
images[0].save(out, save_all=True, append_images=images[1:], duration=durations, loop=0, optimize=True)
print("gif bytes", out.stat().st_size)
fs.save(frame(N_SWEEP + N_HOLD - 1), "ch16-initial-ring.png")
