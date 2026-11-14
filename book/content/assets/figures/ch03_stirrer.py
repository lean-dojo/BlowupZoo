"""The stirrer: the rotated gradient of the steering profile H.

Data: BoussinesqBlowup.Layer.IsSteeringProfile asks H to be smooth, compactly supported, radial and
equal to |x|^2 / 2 on the closed disk of radius 2. The profile drawn is the one built in
BoussinesqBlowup.Layer.ProfilesExist (profiles_exist_aux_steer): H(x) = g(x) |x|^2 / 2 with g the
Mathlib bump ContDiffBumpBase.ofInnerProductSpace at R = 3/2 applied to x/2, that is
g(x) = smoothTransition(3 - |x|), equal to 1 for |x| <= 2 and 0 for |x| >= 3. The stirring
velocity of BoussinesqBlowup.Tower.TowerData.uSt is psi'(t) times perpGrad H = (-d1 H, d0 H) (coordinates numbered from 0), drawn
here for psi' = 1. Its vorticity is the Laplacian of H, equal to 2 on the core.
"""

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402


def glue(t):
    t = np.asarray(t, dtype=float)
    out = np.zeros_like(t)
    pos = t > 0
    out[pos] = np.exp(-1.0 / t[pos])
    return out


def smooth_transition(t):
    a, b = glue(t), glue(1.0 - np.asarray(t, dtype=float))
    return a / (a + b)


def H_of_r(r):
    return smooth_transition(3.0 - r) * r**2 / 2


r = np.linspace(0, 3.4, 3401)
h = H_of_r(r)
dr = r[1] - r[0]
Hp = np.gradient(h, dr)            # H'(r) = speed of perpGrad H
Hpp = np.gradient(Hp, dr)
with np.errstate(divide="ignore", invalid="ignore"):
    lap = Hpp + np.where(r > 0, Hp / r, Hpp)
core = r <= 2
print("max speed", Hp.max(), "at r =", r[Hp.argmax()], "; vorticity on core in [", lap[5:][core[5:]].min(),
      lap[5:][core[5:]].max(), "]")

fs.setup()
fig = fs.plt.figure(figsize=(fs.WIDTH, 4.0))
ax = fig.add_axes([0.03, 0.1, 0.42, 0.8])
g = np.linspace(-3.4, 3.4, 241)
X1, X2 = np.meshgrid(g, g)
R = np.hypot(X1, X2)
speed_r = np.interp(R, r, Hp)
with np.errstate(divide="ignore", invalid="ignore"):
    fac = np.where(R > 0, speed_r / R, 1.0)
U1, U2 = -X2 * fac, X1 * fac
ax.imshow(np.abs(np.interp(R, r, Hp)), extent=(g[0], g[-1], g[0], g[-1]), origin="lower",
          cmap="Greys", vmin=0, vmax=7.0, alpha=0.5)
ax.streamplot(g, g, U1, U2, color=fs.BLUE, density=1.0, linewidth=0.8, arrowsize=0.8)
t = np.linspace(0, 2 * np.pi, 300)
for rad, style in [(2, "-"), (3, (0, (4, 3)))]:
    ax.plot(rad * np.cos(t), rad * np.sin(t), color=fs.INK, lw=0.9, ls=style)
    ax.text(rad * 0.71 + 0.08, -rad * 0.71 - 0.08, f"|x| = {rad}", ha="left", va="top", fontsize=8.5,
            backgroundcolor="white")
ax.set_xlim(g[0], g[-1])
ax.set_ylim(g[0], g[-1])
ax.set_aspect("equal")
ax.axis("off")
ax.set_title("stirring velocity ∇⊥H (shade: speed)", fontsize=9.5)

ax = fig.add_axes([0.56, 0.56, 0.4, 0.34])
ax.plot(r, h, color=fs.GREEN, lw=1.5, label="H, equal to |x|²/2 on the core")
ax.plot(r, Hp, color=fs.BLUE, lw=1.5, label="turning velocity H′(r)")
ax.axvspan(0, 2, color=fs.PAPER_2, zorder=0)
ax.set_xlim(0, 3.4)
ax.tick_params(labelbottom=False)
ax.legend(fontsize=8, loc="lower left", frameon=False)
ax = fig.add_axes([0.56, 0.12, 0.4, 0.36])
ax.plot(r[5:], lap[5:], color=fs.VERMILION, lw=1.5, label="vorticity ΔH")
ax.axvspan(0, 2, color=fs.PAPER_2, zorder=0)
ax.text(1.0, 8, "core: rigid rotation,\nvorticity 2", ha="center", fontsize=8.5, color=fs.MUTED)
ax.set_xlim(0, 3.4)
ax.set_xlabel("radius r = |x|")
ax.legend(fontsize=8, loc="lower left", frameon=False)
fs.save(fig, "ch03-stirrer.png")
