"""Figure 17.2: the first stage of the AffineCore protocol, integrated from the Lean definitions.

The stage state of the first stage is one layer (M, Theta, Omega) and the rotation angle psi
(StageState, Layer). Its vector field is StageField.fieldWith: psi' is the control, M' is
Dbelow(1) composed with M, Theta' = acoef * Omega and Omega' = bcoef * Theta (Readings.acoef,
Readings.bcoef, Readings.Gbelow, Readings.Dbelow). For the first layer the sums in Gbelow and
Dbelow are empty, so Gbelow(1) = -A0 baseDir and Dbelow(1) = psi' rotGen. With zeta = cotrans(M) p
and p = unitAt(sStar) this gives, exactly,
    acoef = A0 sin(sStar) / N,   bcoef = N zeta_0,   zeta_0 = Zsteer(t) during the steer,
because the control of the first stage is -Zdot / zeta_1 (StageField.control, feedback 0 = 0).
With the clock tau = Gam (t - t_in), Gam = sqrt(A0) sin(sStar) (Schedule.stageRate) and
y = sqrt(A0) Omega / N the stage is the planar system
    dTheta/dtau = y,   dy/dtau = r(tau) Theta,   r = zeta_0 / sin(sStar),
and the planted state Theta = seed, Omega = ustar seed (Protocol.plantState, Readings.ustar) is
y = Theta = seed, the growing mode. The system does not depend on N, A0 or the seed. The phase
boundaries come from Protocol.StageSetup: t_a is the hit time of the target (growth length
logGain), t_1 = t_a + blendLen / Gam with blendLen = 1, t_b = t_1 + steerLen / Gam with
steerLen = 1 + 1 / Lam (Protocol.scheduleOf). During the steer
    r = (1 - eta(tau - tau_1)) - mu eta2(Lam (tau - tau_1 - 1)),   mu = lam / sin(sStar)
(StageField.Zsteer with z1 = sin(sStar), chi1 = 1). The profiles and constants are the witness
designW of AffineCore.Design.Proofs.DesignParams.AdmissibleInhabited: eta = smoothTransition, eta2 = eta2Raw /
eta2Mass with eta2Raw(y) = smoothTransition(4y - 1) smoothTransition(3 - 4y), H2 = 1/eta2Mass + 2,
Lambda1 = 6 H2, cLam = 3, so Lam = Lambda1 and lam ranges over [0, cLam Lambda1 sin(sStar)]
(Schedule.steerRate, Schedule.steerRange). eta2Mass is computed by quadrature here (it is 1/4).
The landing function is Omega(t_b) (Protocol.StageSetup.landing), drawn as Omega(t_b)/|Omega(t_a)|,
and lam is its least root (Protocol.StageSetup.lam). The bracket drawn in the right panel is the
first stage clause of LemmaS.LemSPlus: (Lambda1/2 - 1/4) sin(sStar) <= lam <= Lambda1 sin(sStar),
and 1 + log 2 <= log(Pamp(t_b)/Pamp(t_a)) <= 2 + 1/Lambda1.

Data sources: AffineCore/Design/Statement/Protocol/StageField.lean,
AffineCore/Design/Statement/Protocol/Readings.lean, AffineCore/Design/Statement/Protocol/Protocol.lean,
AffineCore/Design/Statement/Protocol/Instance.lean,
AffineCore/Design/Statement/Schedule.lean, AffineCore/Design/Statement/LemmaS.lean, AffineCore/Design/Proofs/DesignParams/AdmissibleInhabited.lean.
"""

from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402


def glue(x):
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    pos = x > 0
    out[pos] = np.exp(-1.0 / x[pos])
    return out


def smooth_transition(x):
    x = np.asarray(x, dtype=float)
    a = glue(x)
    b = glue(1.0 - x)
    return a / (a + b)


def eta2_raw(y):
    return smooth_transition(4 * y - 1) * smooth_transition(3 - 4 * y)


ETA2_MASS = quad(lambda y: float(eta2_raw(np.array([y]))[0]), 0.25, 0.75, epsabs=1e-13)[0]
H2 = 1 / ETA2_MASS + 2
LAMBDA1 = 6 * H2
CLAM = 3.0
LAM = LAMBDA1
MU_MAX = CLAM * LAMBDA1          # lamMax / sin(sStar)
BLEND = 1.0
STEER = 1.0 + 1.0 / LAM


def r_parts(s):
    """The two pieces of r at s = tau - tau_a: r = a(s) - mu b(s)."""
    s = np.asarray(s, dtype=float)
    u = s - BLEND
    a = np.where(s <= BLEND, 1.0, 1.0 - smooth_transition(u))
    b = np.where(s <= BLEND, 0.0, eta2_raw(LAM * (u - 1)) / ETA2_MASS)
    return a, b


H = 1e-4
GRID = np.arange(0.0, BLEND + STEER + H / 2, H)


def run(mus):
    """RK4 from t_a (X = Y = 1, the normalised growing mode) to t_b, for all mu at once.

    Returns X and Y on GRID, shape (len(GRID), len(mus)).
    """
    mus = np.atleast_1d(np.asarray(mus, dtype=float))
    a0, b0 = r_parts(GRID)
    am, bm = r_parts(GRID + H / 2)
    X = np.empty((len(GRID), len(mus)))
    Y = np.empty_like(X)
    x = np.ones_like(mus)
    y = np.ones_like(mus)
    X[0], Y[0] = x, y
    for n in range(len(GRID) - 1):
        r0 = a0[n] - mus * b0[n]
        rm = am[n] - mus * bm[n]
        r1 = a0[n + 1] - mus * b0[n + 1]
        k1x, k1y = y, r0 * x
        k2x, k2y = y + H / 2 * k1y, rm * (x + H / 2 * k1x)
        k3x, k3y = y + H / 2 * k2y, rm * (x + H / 2 * k2x)
        k4x, k4y = y + H * k3y, r1 * (x + H * k3x)
        x = x + H / 6 * (k1x + 2 * k2x + 2 * k3x + k4x)
        y = y + H / 6 * (k1y + 2 * k2y + 2 * k3y + k4y)
        X[n + 1], Y[n + 1] = x, y
    return X, Y


def landing(mus):
    # Omega(t_b)/|Omega(t_a)| = -Y(t_b) because the seed is negative (Schedule.thetaSeed).
    return -run(mus)[1][-1]


def main():
    mus = np.linspace(0, MU_MAX, 217)
    L = landing(mus)
    i = int(np.argmax(L >= 0))
    lo, hi = mus[i - 1], mus[i]
    for _ in range(4):
        fine = np.linspace(lo, hi, 33)
        Lf = landing(fine)
        j = int(np.argmax(Lf >= 0))
        lo, hi = fine[j - 1], fine[j]
    mu_root = brentq(lambda m: float(landing(m)[0]), lo, hi, xtol=1e-10)
    Xr, Yr = run(mu_root)
    s_growth = np.linspace(-2.0, 0.0, 200)
    s_stage = GRID
    Z = np.vstack([Xr[:, 0], Yr[:, 0]])
    X = np.concatenate([np.exp(s_growth), Z[0]])
    Y = np.concatenate([np.exp(s_growth), Z[1]])
    s_all = np.concatenate([s_growth, s_stage])
    a_all, b_all = r_parts(np.maximum(s_all, 0.0))
    r_all = a_all - mu_root * b_all
    gain = np.log(Z[0, -1])
    print(f"eta2Mass={ETA2_MASS:.12f} H2={H2:.6f} Lambda1={LAMBDA1:.6f} muMax={MU_MAX:.3f}")
    print(f"least root mu={mu_root:.6f}  bracket=[{LAMBDA1/2-0.25:.3f}, {LAMBDA1:.3f}]")
    print(f"log gain t_a..t_b = {gain:.6f}  bracket=[{1+np.log(2):.4f}, {2+1/LAMBDA1:.4f}]")
    print(f"landing(0)={L[0]:.4f} landing(muMax)={L[-1]:.4f}")

    fig = plt.figure(figsize=(fs.WIDTH, 6.6))
    gs = fig.add_gridspec(2, 2, width_ratios=[1.55, 1], hspace=0.42, wspace=0.28)
    axr = fig.add_subplot(gs[0, 0])
    axk = fig.add_subplot(gs[0, 1])
    axx = fig.add_subplot(gs[1, 0])
    axl = fig.add_subplot(gs[1, 1])

    t1 = BLEND
    tb = BLEND + STEER
    marks = [(0.0, "$t_a$"), (t1, "$t_1$"), (tb, "$t_b$")]
    for ax in (axr, axx):
        ax.axvspan(-2.0, 0.0, color=fs.SKY, alpha=0.12, lw=0)
        ax.axvspan(0.0, t1, color=fs.YELLOW, alpha=0.18, lw=0)
        ax.axvspan(t1, tb, color=fs.ORANGE, alpha=0.12, lw=0)
        for x, lab in marks:
            ax.axvline(x, color=fs.MUTED, lw=0.8, ls="--")
        ax.set_xlim(-2.0, tb + 0.05)
    for x, lab in marks:
        axr.text(x + 0.03, 0.62, lab, ha="left", va="center", fontsize=9.5, color=fs.MUTED)
    axr.text(-1.0, 1.12, "growth", ha="center", fontsize=9, color=fs.BLUE)
    axr.text(0.5, 1.12, "blend", ha="center", fontsize=9, color=fs.INK)
    axr.text(1.5, 1.12, "steer", ha="center", fontsize=9, color=fs.VERMILION)
    axr.plot(s_all, np.clip(r_all, -0.6, 2), color=fs.BLUE)
    axr.set_ylim(-0.6, 1.3)
    axr.set_ylabel(r"$r = \zeta_0 / \sin s_\ast$")
    axr.set_xlabel(r"$\Gamma\,(t - t_a)$")
    axr.annotate(f"kick to r = {r_all.min():.0f}", xy=(t1 + 1 + 0.5 / LAM, -0.6),
                 xytext=(0.15, -0.35), fontsize=8.5, color=fs.MUTED,
                 arrowprops=dict(arrowstyle="-|>", color=fs.MUTED, lw=0.8))
    axr.text(-1.95, 0.83, "starts at $t_{in}$,\nlogGain before $t_a$", ha="left", va="top",
             fontsize=8, color=fs.MUTED)
    axr.set_title("tilt of the layer's wave vector", fontsize=10.5, pad=8)

    zoom = (s_stage >= t1 + 1 - 0.1 / LAM) & (s_stage <= tb)
    sz = (s_stage[zoom] - (t1 + 1)) * LAM
    az, bz = r_parts(s_stage[zoom])
    axk.plot(sz, az - mu_root * bz, color=fs.BLUE, label="r")
    axk.set_xlabel(r"$\Lambda\,(\Gamma(t - t_1) - 1)$")
    axk.set_ylabel("r", color=fs.BLUE)
    axk2 = axk.twinx()
    axk2.plot(sz, Z[1][zoom], color=fs.VERMILION)
    axk2.axhline(0, color=fs.MUTED, lw=0.7)
    axk2.set_ylabel(r"$Y \propto \Omega$", color=fs.VERMILION)
    axk2.grid(False)
    axk2.spines["right"].set_visible(True)
    axk.set_title("the kick, last 1/Lambda of the steer", fontsize=10.5)

    axx.plot(s_all, X, color=fs.GREEN, label=r"$X = \Theta / \Theta(t_a)$")
    axx.plot(s_all, Y, color=fs.VERMILION, label=r"$Y = \Omega / \Omega(t_a)$")
    axx.axhline(0, color=fs.MUTED, lw=0.7)
    axx.set_xlabel(r"$\Gamma\,(t - t_a)$")
    axx.set_ylabel("normalised amplitude")
    axx.legend(loc="center left", bbox_to_anchor=(0.0, 0.55))
    axx.annotate(f"log gain from $t_a$ to $t_b$: {gain:.3f}", xy=(tb, X[-1]), xytext=(1.2, 6.3),
                 ha="right", fontsize=8.5, arrowprops=dict(arrowstyle="-|>", color=fs.MUTED, lw=0.8))
    axx.set_title("temperature and vorticity amplitude of the layer", fontsize=10.5)

    axl.plot(mus, L, color=fs.BLUE)
    axl.axhline(0, color=fs.MUTED, lw=0.7)
    axl.axvspan(LAMBDA1 / 2 - 0.25, LAMBDA1, color=fs.GREEN, alpha=0.15, lw=0)
    axl.text((LAMBDA1 / 2 - 0.25 + LAMBDA1) / 2, 13.5, "range\nof lemS", ha="center", fontsize=8,
             color=fs.GREEN)
    axl.plot([mu_root], [0], "o", color=fs.VERMILION)
    axl.annotate(f"least root {mu_root:.2f}", xy=(mu_root, 0), xytext=(mu_root + 12, -2.2),
                 fontsize=8.5, arrowprops=dict(arrowstyle="-|>", color=fs.MUTED, lw=0.8))
    axl.set_xlabel(r"$\lambda / \sin s_\ast$")
    axl.set_ylabel(r"$\Omega(t_b) / |\Omega(t_a)|$")
    axl.set_xlim(0, MU_MAX)
    axl.set_title("landing function", fontsize=10.5)

    fs.save(fig, "ch17-stage-timeline.png")


if __name__ == "__main__":
    main()
