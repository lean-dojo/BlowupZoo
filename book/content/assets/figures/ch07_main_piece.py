"""The main piece of one layer through a run of its background: ramp, propagator, envelope and phase.

Data: the recipe of `BoussinesqBlowup.Layer`, on the illustrative background of ch07_layer_snapshot.py
(the odd velocity with stream function x0 x1 + 0.12 x0^3 x1, so D = DU(t, 0) = diag(-1, 1), and
the linear flow `BoussinesqBlowup.Layer.RecipeKin.backLabel` gives Phi(0, t) x = (e^t x0, e^-t x1)).
The realized main piece `BoussinesqBlowup.Layer.mainPiece` is the seed `BoussinesqBlowup.Layer.seedMode`
(coefficient -thetaSeed f(x / ell), harmonic 1, slot 0) evolved by `BoussinesqBlowup.Layer.solOpPair`
and multiplied by `BoussinesqBlowup.Layer.ramp` = wb(Nprev t). So the temperature is
    theta(t, x) = -w(t) thetaSeed growth(t) f(Phi(0, t) x / ell) sin(N X(t, x)).
* The phase X(t) is a polynomial of degree M = 7 in `Analysis.Poly`, the solution of
  `Analysis.SolvesTrunc` M M U with the right side `Analysis.truncField` written out by its Leibniz formula
  in the jets `Analysis.vjet` of U (the jet convention of `Analysis.Poly.eval`), started from the datum
  <seedDir, x> = x0 (`BoussinesqBlowup.Layer.Background.seedDir` with frame angle 0 and Xin = 0), as
  `BoussinesqBlowup.Layer.IsTransportedPhase` asks. The degrees 1, 3 and 5 are solved the same way.
  The exact phase, for comparison, is the label carried back by the full flow, which here has the
  closed form x0 / sqrt((1 + 0.12 x0^2) e^(-2t) - 0.12 x0^2); the script checks that the solved
  coefficients are its jets.
* growth and whatD are the first column of the propagator Rhat(t, 0) of sigma ampGen(a, b)
  (`BoussinesqBlowup.Layer.RecipeKin.growth`, `BoussinesqBlowup.Layer.RecipeKin.whatD`,
  `BoussinesqBlowup.Layer.ampGen`), with a and b from `BoussinesqBlowup.Layer.aCoef` and
  `BoussinesqBlowup.Layer.bCoef`, the wave vector xi = linVec X(t) (`BoussinesqBlowup.Layer.xiN`), and the
  gradient G(t) = (0, -A e^-t) of the background temperature -A x1 carried by the flow
  (`BoussinesqBlowup.Layer.Background.G`, Aflat = A, `BoussinesqBlowup.Layer.Background.sigma` = 2).
* f is the seed profile of ch07_layer_snapshot.py (`Analysis.IsSeedProfile`) and wb its smooth step,
  which has slope at most 2 as `BoussinesqBlowup.Layer.IsRampProfile` asks.
Every parameter is illustrative and the same as in ch07-layer-snapshot where they overlap: N = 50,
ell = 0.3, Nprev = 5, sigma = 2, t from 0 to 1. The dashed circle has radius ell and the dotted one
e ell, the ball of `BoussinesqBlowup.Layer.StageOutput` field supp_th with gammaStar = ||Phi(1, 0)|| = e.
The phase and the 2 by 2 system are integrated with scipy's DOP853.
Writes ch07-main-piece.gif and a still ch07-main-piece.png of the last frame.
"""

from __future__ import annotations

import io
import sys
from math import factorial
from pathlib import Path

import numpy as np
from matplotlib.transforms import blended_transform_factory
from PIL import Image
from scipy.integrate import solve_ivp

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

N, ELL, NPREV, SIGMA, EPS = 50.0, 0.3, 5.0, 2.0, 0.12
T_END = 1.0
DEGREES = [1, 3, 5, 7]
M_LAYER = 7
TOL = 0.1                      # radians of N X

# Jets vjet U m (p, q) of the background velocity U = (-x0 - EPS x0^3, x1 + 3 EPS x0^2 x1).
VJET = {0: {(1, 0): -1.0, (3, 0): -6.0 * EPS}, 1: {(0, 1): 1.0, (2, 1): 6.0 * EPS}}


def indices(M):
    return [(i, n - i) for n in range(M + 1) for i in range(n, -1, -1)]


def trunc_field(M, G):
    """Analysis.truncField M M U t G, the coefficients of degree at most M of -(T_M U) . grad(eval G)."""
    def coeff(i, j):
        return G.get((i, j), 0.0) if i + j <= M else 0.0
    out = {}
    for i, j in indices(M):
        s = 0.0
        for m in (0, 1):
            for (a, b), v in VJET[m].items():
                if a > i or b > j or a + b > M:
                    continue
                c = factorial(i) * factorial(j) / (factorial(a) * factorial(b))
                g = coeff(i - a + 1, j - b) if m == 0 else coeff(i - a, j - b + 1)
                s += v * c * g / (factorial(i - a) * factorial(j - b))
        out[(i, j)] = -s
    return out


def solve_phase(M):
    idx = indices(M)

    def rhs(t, y):
        F = trunc_field(M, dict(zip(idx, y)))
        return [F[ij] for ij in idx]
    y0 = [1.0 if ij == (1, 0) else 0.0 for ij in idx]
    sol = solve_ivp(rhs, (0, T_END), y0, method="DOP853", rtol=1e-13, atol=1e-15, dense_output=True)
    return idx, sol


def eval_poly(idx, coeffs, x0, x1):
    """Analysis.Poly.eval: the sum of G(i, j) x0^i x1^j / (i! j!)."""
    out = np.zeros_like(x0, dtype=float)
    for (i, j), c in zip(idx, coeffs):
        if c != 0.0:
            out = out + c * x0 ** i * x1 ** j / (factorial(i) * factorial(j))
    return out


def exact_phase(t, x0):
    den = (1 + EPS * x0 ** 2) * np.exp(-2 * t) - EPS * x0 ** 2
    return np.where(den > 0, x0 / np.sqrt(np.maximum(den, 1e-300)), np.nan)


phases = {M: solve_phase(M) for M in DEGREES}

# The solved coefficients are the jets of the exact phase: (2n + 1)! e^t binom(2n, n) (q / 4)^n with
# q = EPS (e^(2t) - 1), and every other coefficient is zero.
for M, (idx, sol) in phases.items():
    c = dict(zip(idx, sol.sol(T_END)))
    q = EPS * (np.exp(2 * T_END) - 1)
    for (i, j), v in c.items():
        want = 0.0
        if j == 0 and i % 2 == 1:
            n = (i - 1) // 2
            want = factorial(i) * np.exp(T_END) * factorial(2 * n) / factorial(n) ** 2 * (q / 4) ** n
        assert abs(v - want) <= 1e-11 * max(1.0, abs(want)), (M, i, j, v, want)


def smooth_step(s):
    s = np.clip(s, 0.0, 1.0)
    a = np.where(s > 0, np.exp(-1 / np.maximum(s, 1e-300)), 0.0)
    b = np.where(s < 1, np.exp(-1 / np.maximum(1 - s, 1e-300)), 0.0)
    return a / (a + b)


def seed_profile(z1, z2):
    return 1.0 - smooth_step(2 * np.hypot(z1, z2) - 1)


def ramp(t):
    return float(smooth_step(np.array(NPREV * t)))


_s = np.linspace(0, 1, 200001)
assert np.gradient(smooth_step(_s), _s).max() <= 2 + 1e-6      # the slope bound of IsRampProfile


# The amplitude propagator, first column, with a and b read from the degree M_LAYER phase.
idx7, sol7 = phases[M_LAYER]
i10, i01 = idx7.index((1, 0)), idx7.index((0, 1))


def coefs(t):
    c = sol7.sol(t)
    xi = np.array([c[i10], c[i01]])
    G = np.array([0.0, -np.exp(-t)])          # in units of A = Aflat
    perp = np.array([-xi[1], xi[0]])
    return -(perp @ G) / (xi @ xi), xi[0]


def amp_rhs(t, y):
    a, b = coefs(t)
    return [SIGMA * a * y[1], SIGMA * b * y[0]]


amp = solve_ivp(amp_rhs, (0, T_END), [1.0, 0.0], method="DOP853", rtol=1e-12, atol=1e-14,
                dense_output=True)
ts = np.linspace(0, T_END, 401)
growth, whatD = amp.sol(ts)
w = np.array([ramp(t) for t in ts])
Theta = w * growth
a1, b1 = coefs(T_END)
print(f"growth(1) = {growth[-1]:.3f}, whatD(1) = {whatD[-1]:.3f}, Theta(1)/thetaSeed = {Theta[-1]:.3f}")
print(f"a(1) = {a1:.4f} = e^-2, b(1) = {b1:.4f} = e")
assert ramp(1 / NPREV) == 1.0 and ramp(0.0) == 0.0
print(f"ramp: w(0) = 0 and w(t) = 1 from t = 1/Nprev = {1 / NPREV}")

# The field grid and the x0 axis.
R = 1.0
g = np.linspace(-R, R, 321)
X0, X1 = np.meshgrid(g, g)
xs = np.linspace(0.004, 1.0, 500)
VMAX = float(Theta.max())


def layer(t):
    c = sol7.sol(t)
    X = eval_poly(idx7, c, X0, X1)
    env = seed_profile(np.exp(t) * X0 / ELL, np.exp(-t) * X1 / ELL)
    return -ramp(t) * float(amp.sol(t)[0]) * env * np.sin(N * X)


def phase_error(M, t):
    idx, sol = phases[M]
    XM = eval_poly(idx, sol.sol(t), xs, np.zeros_like(xs))
    return N * np.abs(XM - exact_phase(t, xs))


def tol_radius(M, t):
    """The smallest x0 > 0 at which N |X_M - X| reaches TOL, or None inside the frame."""
    err = phase_error(M, t)
    above = np.where(err >= TOL)[0]
    if above.size == 0:
        return None
    k = above[0]
    if k == 0:
        return float(xs[0])
    return float(np.interp(np.log(TOL), np.log(err[k - 1:k + 1]), xs[k - 1:k + 1]))


for t in (0.5, 1.0):
    th = layer(t)
    assert np.allclose(th, -th[::-1, ::-1], atol=1e-9)          # odd, as layer_parity says
    print(f"t = {t}: support half widths {ELL * np.exp(-t):.3f} by {ELL * np.exp(t):.3f}; "
          + ", ".join(f"M = {M}: 0.1 rad at x0 = " + ("beyond 1" if tol_radius(M, t) is None
                                                         else f"{tol_radius(M, t):.3f}") for M in DEGREES))
    print("   phase error at the support edge:",
          ", ".join(f"M = {M}: {np.interp(ELL * np.exp(-t), xs, phase_error(M, t)):.2e}" for M in DEGREES))

CMAP = fs.plt.get_cmap("RdBu_r")
COLS = {1: fs.VERMILION, 3: fs.ORANGE, 5: fs.GREEN, 7: fs.BLUE}
STYLES = {1: ":", 3: "-.", 5: "--", 7: "-"}
TH = np.linspace(0, 2 * np.pi, 300)


def draw(fig, t):
    ax = fig.add_axes([0.065, 0.1, 0.34, 0.78])
    ax.imshow(layer(t), extent=(-R, R, -R, R), origin="lower", cmap=CMAP, vmin=-VMAX, vmax=VMAX,
              interpolation="bilinear")
    ax.plot(ELL * np.cos(TH), ELL * np.sin(TH), color=fs.INK, lw=0.9, ls=(0, (4, 3)))
    ax.plot(np.e * ELL * np.cos(TH), np.e * ELL * np.sin(TH), color=fs.INK, lw=0.9, ls=":")
    r7 = tol_radius(M_LAYER, t)
    if r7 is not None and r7 < 0.97 * R:
        for sgn in (-1, 1):
            ax.axvline(sgn * r7, color=fs.BLUE, lw=1.3)
        ax.text(r7 - 0.03, 0.97, "M = 7: 0.1 rad", fontsize=9, color=fs.BLUE, ha="right", va="top")
    ax.set_xlim(-R, R)
    ax.set_ylim(-R, R)
    ax.set_xticks([-1, 0, 1])
    ax.set_yticks([-1, 0, 1])
    ax.grid(False)
    ax.set_xlabel(r"$x_0$", labelpad=1)
    ax.set_ylabel(r"$x_1$", labelpad=1)
    ax.set_title(rf"$t = {t:.2f}$:  $\theta/\theta_{{\rm seed}}$ of the main piece", fontsize=10)

    a2 = fig.add_axes([0.52, 0.61, 0.33, 0.3])
    k = int(round(t / T_END * (len(ts) - 1)))
    theta_label = r"$\Theta/\theta_{\rm seed}$" + "\n" + r"$= w\cdot$growth"
    for y, col, ls, lab in [(growth, fs.BLUE, "-", "growth"), (whatD, fs.ORANGE, "-", "whatD"),
                            (Theta, fs.INK, (0, (3, 2)), theta_label)]:
        a2.plot(ts, y, color=col, lw=0.8, alpha=0.3)
        a2.plot(ts[:k + 1], y[:k + 1], color=col, lw=1.8, ls=ls, label=lab)
        a2.plot([ts[k]], [y[k]], "o", color=col, ms=4.5)
    a2.set_xlim(0, T_END)
    a2.set_ylim(0, 1.08 * max(growth.max(), whatD.max()))
    a2.set_xlabel("time t", fontsize=9, labelpad=1)
    a2.set_title(r"first column of $\hat R(t, 0)$", fontsize=10)
    a2.legend(loc="center left", bbox_to_anchor=(1.01, 0.5), fontsize=9, handlelength=1.6)

    a3 = fig.add_axes([0.52, 0.1, 0.33, 0.33])
    edge = ELL * np.exp(-t)
    a3.axvspan(0, edge, color=fs.LINE, alpha=0.45, lw=0, zorder=0, label="envelope")
    a3.axhline(np.log10(TOL), color=fs.INK, lw=0.8)
    a3.text(1.02, np.log10(TOL), "0.1 rad", fontsize=9, ha="left", va="center",
            transform=blended_transform_factory(a3.transAxes, a3.transData), clip_on=False)
    for M in DEGREES:
        e = phase_error(M, t)
        with np.errstate(divide="ignore", invalid="ignore"):
            le = np.log10(e)
        le[~np.isfinite(le) | (le < -10.5)] = np.nan
        a3.plot(xs, le, color=COLS[M], ls=STYLES[M], lw=1.6, label=f"M = {M}")
    if r7 is not None:
        a3.plot([r7], [np.log10(TOL)], "o", color=COLS[M_LAYER], ms=5)
    a3.set_xlim(0, 1)
    a3.set_ylim(-10, 2)
    a3.set_xlabel(r"$x_0$ on the axis $x_1 = 0$", fontsize=9, labelpad=1)
    a3.set_ylabel(r"$\log_{10} N|X_M - X|$", fontsize=9)
    a3.set_title("error of the degree M phase", fontsize=10)
    h, lab = a3.get_legend_handles_labels()
    a3.legend(h[1:] + h[:1], lab[1:] + lab[:1], loc="lower left", bbox_to_anchor=(1.01, -0.04),
              fontsize=9, handlelength=1.8)


def render(t, dpi=80):
    fig = fs.plt.figure(figsize=(fs.WIDTH, 4.3))
    draw(fig, t)
    fs.check_no_dashes(fig)
    return fig


def main():
    fs.setup()
    frames = []
    for t in np.linspace(0, T_END, 50):
        fig = render(t)
        buf = io.BytesIO()
        fig.savefig(buf, format="png", dpi=80, facecolor="white")
        fs.plt.close(fig)
        buf.seek(0)
        frames.append(Image.open(buf).convert("RGB").quantize(colors=56, method=Image.MEDIANCUT))
    durations = [100] * (len(frames) - 1) + [1800]
    out = fs.ASSETS / "ch07-main-piece.gif"
    frames[0].save(out, save_all=True, append_images=frames[1:], duration=durations, loop=0,
                   optimize=True)
    print("gif bytes", out.stat().st_size)
    fs.save(render(T_END), "ch07-main-piece.png")


if __name__ == "__main__":
    main()
