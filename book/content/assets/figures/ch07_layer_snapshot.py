"""One layer's temperature at three times, near the origin (chapter 07, figure ch07-layer-snapshot).

The recipe is the one in `BoussinesqBlowup.Layer.Recipe`:

* `seedMode`: a single harmonic (l = 1, q = 0) with coefficient -(thetaSeed * f(x / ell)), realized
  as coefficient times sin(N X), where X is the phase;
* `mainPiece`: the seed carried by `solOp` and multiplied by `ramp` = wb(Nprev (t - tIn)). In
  `solOp` the envelope is carried by the linear flow `Phi` of the Jacobian D(t) = DU(t, 0) at the
  origin (`backLabel t s x = Phi s t x`), and the amplitude by the propagator `Rhat`. The phase
  is the transported polynomial `Xt` (`IsTransportedPhase`, `Analysis.SolvesTrunc`), which agrees
  with the exactly transported phase to order M at the origin;
* the seed profile f of `Analysis.IsSeedProfile`: values in [0, 1], equal to 1 on the ball of radius
  1/2, supported in the unit ball. The envelope therefore lives in the ball of radius ell at
  tIn, and later in Phi(t, tIn) of that ball, inside the ball of radius gammaStar * ell (the
  field `supp_th` of `Layer.StageOutput`, with `gammaStar` bounding the flow map in `S4Hyp.deform`).

Every parameter here is illustrative, chosen so the picture is legible: N = 50, ell = 0.3,
Nprev = 5, a smooth ramp wb, and the odd background flow with stream function
x0 x1 + 0.12 x0^3 x1 in the coordinates (x0, x1) of the Lean source (a hyperbolic strain that
squeezes along the horizontal x0, with a cubic correction), so D = diag(-1, 1) and
Phi(0, t) = diag(e^t, e^-t). The phase starts as X = x0 (the seed direction
`Background.seedDir` = e1' - Xin e2' with frame 0 and Xin = 0, which is e 0 by `frameE1`) and is
transported exactly by integrating the characteristics of the full flow backwards with RK4.
The growth factor is the first entry of the propagator Rhat(t, 0) of (7.7)
(`Layer.RecipeKin.growth`, `Layer.ampGen`) with sigma = 2 and the coefficients `Layer.aCoef` = e^-2t and
`Layer.bCoef` = e^t of the wave vector xi = (e^t, 0) and the gradient G = (0, -e^-t) of the background
temperature -x1 carried by the flow, as in ch07_main_piece.py. The dashed circle has radius
ell and the dotted one radius e^1 * ell = ||Phi(1, 0)|| ell, the smallest gammaStar * ell that
contains the support at the last time.
"""

from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

N = 50.0
ELL = 0.3
NPREV = 5.0
RATE = 2.0
LAM, EPS = 1.0, 0.12
TIMES = [0.12, 0.5, 1.0]


def velocity(x1, x2):
    # coordinates (x0, x1) are passed as (x1, x2) here; stream function LAM x0 x1 + EPS x0^3 x1,
    # u = (-d1 psi, d0 psi), odd in x
    return -LAM * x1 - EPS * x1 ** 3, LAM * x2 + 3 * EPS * x1 ** 2 * x2


def back(x1, x2, t, steps=200):
    """The point at time 0 that the flow carries to (x1, x2) at time t."""
    h = -t / steps
    for _ in range(steps):
        k1 = velocity(x1, x2)
        k2 = velocity(x1 + h / 2 * k1[0], x2 + h / 2 * k1[1])
        k3 = velocity(x1 + h / 2 * k2[0], x2 + h / 2 * k2[1])
        k4 = velocity(x1 + h * k3[0], x2 + h * k3[1])
        x1 = x1 + h / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        x2 = x2 + h / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        x1, x2 = np.clip(x1, -10, 10), np.clip(x2, -10, 10)   # far outside the envelope anyway
    return x1, x2


def smooth_step(s):
    s = np.clip(s, 0.0, 1.0)
    a = np.where(s > 0, np.exp(-1 / np.maximum(s, 1e-300)), 0.0)
    b = np.where(s < 1, np.exp(-1 / np.maximum(1 - s, 1e-300)), 0.0)
    return a / (a + b)


def seed_profile(z1, z2):
    r = np.hypot(z1, z2)
    return 1.0 - smooth_step(2 * r - 1)          # 1 for r <= 1/2, 0 for r >= 1


def ramp(t):
    return float(smooth_step(np.array(NPREV * t)))


# growth(t): the first entry of Rhat(t, 0), where d/dt Rhat = sigma [[0, a], [b, 0]] Rhat.
_amp = solve_ivp(lambda t, y: [RATE * np.exp(-2 * t) * y[1], RATE * np.exp(t) * y[0]], (0, max(TIMES)),
                 [1.0, 0.0], method="DOP853", rtol=1e-12, atol=1e-14, dense_output=True)


def growth(t):
    return float(_amp.sol(t)[0])


n = 601
g = np.linspace(-1.0, 1.0, n)
X1, X2 = np.meshgrid(g, g)
assert abs(seed_profile(np.array(0.49), np.array(0.0)) - 1) < 1e-12
assert seed_profile(np.array(1.0), np.array(0.0)) == 0

fields, stretch = [], float(np.exp(LAM * max(TIMES)))
for t in TIMES:
    y1, _ = back(X1, X2, t)                                      # the phase, transported exactly
    env = seed_profile(np.exp(LAM * t) * X1 / ELL, np.exp(-LAM * t) * X2 / ELL)   # envelope, by Phi

    theta = -ramp(t) * growth(t) * env * np.sin(N * y1)     # in units of thetaSeed
    fields.append(theta)
    inside = env > 0
    assert float(np.max(np.hypot(X1[inside], X2[inside]))) <= stretch * ELL + 1e-9
    # the layer is odd, as layer_parity requires
    assert np.allclose(theta, -theta[::-1, ::-1], atol=1e-9)
    print(f"t={t}: ramp={ramp(t):.3f} growth={growth(t):.3f} max|theta|={np.max(np.abs(theta)):.4f}"
          f" local frequency at 0 = {N * np.exp(LAM * t):.1f}")
print(f"||Phi(1, 0)|| = {stretch:.3f}, radius of the dotted circle {stretch * ELL:.3f}")

fs.setup()
fig, axes = fs.figure(3.5, ncols=3)
for ax, t, theta in zip(axes, TIMES, fields):
    vmax = float(np.max(np.abs(theta)))
    ax.pcolormesh(X1, X2, theta, cmap="RdBu_r", vmin=-vmax, vmax=vmax, shading="auto", rasterized=True)
    th = np.linspace(0, 2 * np.pi, 400)
    ax.plot(ELL * np.cos(th), ELL * np.sin(th), color=fs.INK, lw=1.0, ls="--")
    ax.plot(stretch * ELL * np.cos(th), stretch * ELL * np.sin(th), color=fs.INK, lw=1.0, ls=":")
    ax.set_aspect("equal")
    ax.set_xlim(-1, 1)
    ax.set_ylim(-1, 1)
    ax.grid(False)
    ax.set_xticks([-1, 0, 1])
    ax.set_yticks([-1, 0, 1])
    ax.set_title(rf"$t = {t}$, largest $|\theta| = {vmax:.2f}\,\theta_{{\mathrm{{seed}}}}$", fontsize=10)
    ax.set_xlabel(r"$x_0$")
axes[0].set_ylabel(r"$x_1$")
axes[0].annotate(r"radius $\ell$", (ELL * 0.71, -ELL * 0.71), xytext=(0.25, -0.88), fontsize=9,
                 arrowprops=dict(arrowstyle="->", color=fs.INK, lw=0.7))
axes[2].annotate(r"radius $\gamma_*\ell$", (-stretch * ELL * 0.6, stretch * ELL * 0.8), xytext=(-0.98, 0.9),
                 fontsize=9, arrowprops=dict(arrowstyle="->", color=fs.INK, lw=0.7))
fig.tight_layout()
print(fs.save(fig, "ch07-layer-snapshot.png"))
