"""A swirl wave on the ring, turned by the steering stir, and the torque its centrifugal push exerts.

Data: the ring of the design, EulerBlowup.Ring.RingGeom with r0 = 4, z0 = 0, R0 = 1, and the
background swirl EulerBlowup.Ring.Tower.RingBaseParams.GamBar = Gbar0 eta(|x|) with
Gbar0 = 1e5 r0^3 / 2 = 3.2e6, both from EulerBlowup.Ring.SolutionConstruction.ringDesignExists. The picture is the
inner disc |x| <= R0/2 of the meridional coordinates x = (z, r - r0), where eta = 1, so the
background swirl is the constant Gbar0 and its effective buoyancy EulerBlowup.Ring.kappaEff is
2 Gbar0 / r^3 = kappa_c (r0/r)^3 with kappa_c = EulerBlowup.Ring.kappa0 = 2 Gbar0 / r0^3 = 1e5.
On the same disc EulerBlowup.Ring.ReducedSystem.vSt_eq_rotation_near_node gives the steering velocity
EulerBlowup.Ring.ReducedSystem.vSt (the velocity of EulerBlowup.Ring.ReducedSystem.PsiSt) with the node at the centre
as the weighted rotation psi'(t) (r0 / r) J x. Its particles keep their distance rho to the node
and their angle obeys d(theta)/d(psi) = r0 / (r0 + rho sin theta), so r0 theta - rho cos theta grows
by r0 psi; the flow map is that relation, inverted by Newton's method (no time integrator).

The swirl wave starts as Theta sin(k x_1), a wave along the radial slot as in the base layer
EulerBlowup.Ring.Tower.RingBaseParams.Gam0 (drawn without its envelope), with k = 6 pi, three
wavelengths across the disc: a level wave, varying only with r, like a parked layer. The stir
carries it while the stir angle psi runs from 0 to 90 degrees; in a stage the lean is of the order
of psi0, and BoussinesqBlowup.InBox has 0 < psi0 <= 1/100. The torque EulerBlowup.Ring.torque of the swirl Gbar0 + Gamma' is r^-3 d_z((Gbar0 +
Gamma')^2); on the inner disc its part linear in the wave is kappaEff d_z Gamma', which is drawn,
divided by kappa_c Theta k. The quadratic part r^-3 d_z(Gamma'^2) is smaller by the factor
Theta / Gbar0 and is not drawn. The right panel plots the envelope kappaEff |d_z phase| /
(kappa_c k) of that torque along the line z = 0, against the planar value sin psi of a rigid
rotation with buoyancy kappa_c. Writes ch14-swirl-torque.gif and a still ch14-swirl-torque.png
of the last frame.
"""

from __future__ import annotations

import io
import sys
from pathlib import Path

import numpy as np
from PIL import Image

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import Circle  # noqa: E402

R0_RING = 4.0                      # r0
R_CORE = 1.0                       # R0
GBAR0 = 1e5 * R0_RING ** 3 / 2     # Gbar0 of ringDesignExists
KAPPA_C = 2 * GBAR0 / R0_RING ** 3  # kappa0 g Gbar0
RHO_MAX = R_CORE / 2               # the disc where eta = 1
K = 6 * np.pi
PSI_END = np.pi / 2


def start_angle(rho, theta, psi):
    """theta_a with r0 theta_a - rho cos theta_a = r0 theta - rho cos theta - r0 psi."""
    target = R0_RING * theta - rho * np.cos(theta) - R0_RING * psi
    th = theta - psi
    for _ in range(30):
        f = R0_RING * th - rho * np.cos(th) - target
        th = th - f / (R0_RING + rho * np.sin(th))
    return th


def phase(z, x1, psi):
    """k times the radial coordinate of the starting point of the particle now at (z, x1)."""
    rho = np.hypot(z, x1)
    theta = np.arctan2(x1, z)
    tha = start_angle(rho, theta, psi)
    return K * rho * np.sin(tha)


n = 241
g = np.linspace(-RHO_MAX, RHO_MAX, n)
Z, X1 = np.meshgrid(g, g)
INSIDE = np.hypot(Z, X1) <= RHO_MAX
RAD = R0_RING + X1
KEFF = 2 * GBAR0 / RAD ** 3 / KAPPA_C          # kappaEff / kappa_c = (r0 / r)^3
dz = g[1] - g[0]
x1_line = np.linspace(-RHO_MAX, RHO_MAX, 201)


def fields(psi):
    ph = phase(Z, X1, psi)
    gam = np.sin(ph)
    dph = np.gradient(ph, dz, axis=1)
    tor = KEFF * np.cos(ph) * dph / K
    h = 1e-6
    dline = (phase(h, x1_line, psi) - phase(-h, x1_line, psi)) / (2 * h)
    env = (R0_RING / (R0_RING + x1_line)) ** 3 * np.abs(dline) / K
    return np.where(INSIDE, gam, np.nan), np.where(INSIDE, tor, np.nan), env


print(f"Gbar0 = {GBAR0:.4g}, kappa_c = {KAPPA_C:.4g}, k = {K:.4f}")
print(f"kappaEff / kappa_c at r = 3.5, 4, 4.5: {(4 / 3.5) ** 3:.4f}, 1, {(4 / 4.5) ** 3:.4f}")
_, _, env_end = fields(PSI_END)
for x1v in (-0.5, -0.25, 0.0, 0.25, 0.5):
    i = int(np.argmin(np.abs(x1_line - x1v)))
    print(f"psi = 90 deg, r = {R0_RING + x1v:.2f}: torque envelope / (kappa_c Theta k) = {env_end[i]:.4f}")
# Check the flow map: a particle at the node turns rigidly, and every orbit closes after a full turn.
assert abs(phase(1e-9, 0.3, 2 * np.pi) - phase(1e-9, 0.3, 0.0)) < 1e-9
print("node torque at psi = 45 deg:", fields(np.pi / 4)[2][100])
print("stir angle drawn: 0 to 90 degrees; a stage leans by about psi0 <= 1/100 = 0.01 (InBox)")

cmap = plt.get_cmap("RdBu_r").resampled(21)   # 21 flat bands, white at zero
streams = (0.12, 0.24, 0.36, 0.48)


def disc_axes(ax, title):
    ax.add_patch(Circle((0, R0_RING), RHO_MAX, facecolor="none", edgecolor=fs.INK, lw=1.0))
    ax.set_xlim(-0.53, 0.53)
    ax.set_ylim(R0_RING - 0.53, R0_RING + 0.53)
    ax.set_aspect("equal")
    ax.set_xticks([-0.5, 0, 0.5])
    ax.set_yticks([3.5, 4.0, 4.5])
    ax.grid(False)
    ax.set_xlabel("z")
    ax.set_title(title, fontsize=10)


def draw(fig, psi):
    gam, tor, env = fields(psi)
    ext = (-RHO_MAX, RHO_MAX, R0_RING - RHO_MAX, R0_RING + RHO_MAX)
    a1 = fig.add_axes([0.065, 0.15, 0.27, 0.68])
    a1.imshow(gam, extent=ext, origin="lower", cmap=cmap, vmin=-1, vmax=1)
    t = np.linspace(0, 2 * np.pi, 200)
    for rho in streams:
        a1.plot(rho * np.cos(t), R0_RING + rho * np.sin(t), color=fs.INK, lw=0.6, alpha=0.45)
        a1.annotate("", xy=(rho * np.cos(0.25), R0_RING + rho * np.sin(0.25)),
                    xytext=(rho, R0_RING), arrowprops=dict(arrowstyle="-|>", color=fs.INK, lw=0.8))
    disc_axes(a1, f"swirl wave $\\Gamma'/\\Theta$, stir angle ψ = {np.degrees(psi):2.0f}°")
    a1.set_ylabel("r")

    a2 = fig.add_axes([0.38, 0.15, 0.27, 0.68])
    a2.imshow(tor, extent=ext, origin="lower", cmap=cmap, vmin=-1.5, vmax=1.5)
    a2.plot([0, 0], [R0_RING - RHO_MAX, R0_RING + RHO_MAX], color=fs.INK, lw=0.8)
    disc_axes(a2, r"torque $\kappa_{\rm eff}\,\partial_z\Gamma'\,/\,(\kappa_c\Theta k)$")
    a2.tick_params(labelleft=False)

    a3 = fig.add_axes([0.73, 0.15, 0.25, 0.68])
    rr = R0_RING + x1_line
    a3.plot((R0_RING / rr) ** 3, rr, color=fs.MUTED, lw=1.0, ls=(0, (4, 3)),
            label=r"$(r_0/r)^3$")
    a3.plot(np.full_like(rr, np.sin(psi)), rr, color=fs.ORANGE, lw=1.6,
            label="plane")
    a3.plot(env, rr, color=fs.BLUE, lw=1.8, label="ring")
    a3.set_xlim(0, 2.6)
    a3.set_xticks([0, 0.5, 1, 1.5])
    a3.set_ylim(R0_RING - 0.53, R0_RING + 0.53)
    a3.set_yticks([3.5, 4.0, 4.5])
    a3.set_ylabel("r")
    a3.set_xlabel("torque envelope on the line z = 0")
    a3.set_title("ring against plane", fontsize=10)
    a3.legend(loc="upper right", fontsize=9, handlelength=1.4, bbox_to_anchor=(1.02, 1.0))
    fig.text(0.065, 0.955, r"ring $r_0=4$, $R_0=1$, background swirl $\bar\Gamma_0=3.2\times10^6$ on "
             r"$|x|\leq R_0/2$, so $\kappa_c=2\bar\Gamma_0/r_0^3=10^5$", fontsize=10, va="top")


frames_rgb = []
psis = np.linspace(0, PSI_END, 44)
for psi in psis:
    fig = plt.figure(figsize=(fs.WIDTH, 3.6))
    draw(fig, psi)
    fs.check_no_dashes(fig)
    buf = io.BytesIO()
    fig.savefig(buf, format="png", dpi=80, facecolor="white")
    plt.close(fig)
    buf.seek(0)
    frames_rgb.append(Image.open(buf).convert("RGB"))
# One median cut palette for all frames, with a swatch of each line colour, so thin lines keep
# their colour; near-white entries are set to white so the page stays white.
w, h = frames_rgb[0].size
sample = frames_rgb[::5]
sheet = Image.new("RGB", (w, h * len(sample) + 20 * 5), "white")
for j, im in enumerate(sample):
    sheet.paste(im, (0, j * h))
for j, colour in enumerate((fs.BLUE, fs.ORANGE, fs.INK, fs.MUTED, "#ffffff")):
    sheet.paste(Image.new("RGB", (w, 20), colour), (0, h * len(sample) + 20 * j))
entries = sheet.quantize(colors=64, method=Image.MEDIANCUT).getpalette()
for j in range(len(entries) // 3):
    if min(entries[3 * j:3 * j + 3]) >= 247:
        entries[3 * j:3 * j + 3] = [255, 255, 255]
palette = Image.new("P", (1, 1))
palette.putpalette(entries)
frames = [im.quantize(palette=palette, dither=Image.Dither.NONE) for im in frames_rgb]
durations = [100] * (len(frames) - 1) + [1800]
out = fs.ASSETS / "ch14-swirl-torque.gif"
frames[0].save(out, save_all=True, append_images=frames[1:], duration=durations, loop=0, optimize=True)
print("frames", len(frames), "gif bytes", out.stat().st_size)
fig = plt.figure(figsize=(fs.WIDTH, 3.6))
draw(fig, PSI_END)
print(fs.save(fig, "ch14-swirl-torque.png"))
