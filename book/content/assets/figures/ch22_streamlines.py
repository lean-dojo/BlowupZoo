"""Streamlines of an axisymmetric field built from a Stokes stream potential, NS paper Lemma 5.4.

The stage fields of Section 5 are written through a stream potential, so that each cut stage is
exactly divergence free (Lean: NavierStokes.SlowBorelBase.baseVelocity_divergence_zero). For an
axial velocity u_z = q^(-A) U(X, eta) with X = s/q, s = r^2/2, the potential

    psi = q^(1-A) F(X, eta),   F(X, eta) = int_0^X U(X', eta) dX',

gives u_z = d_s psi = (1/r) d_r psi and u_r = -(1/r) d_z psi, so div u = 0 and the streamlines
are the level sets of psi. The coordinates are those of Section 4.1: q solves
q - z^2 q^(2h) = tau and eta = z q^(-D), A = 1/2 + h, D = 1/2 - h.

Model profile, not the paper's reference profile: U = k(X) eta with
k(X) = 4 (1 - sigma(log(1 + X)/3)) and sigma the flat step of NavierStokes.OutgoingSchedule.sigma,
so U = 4 eta near the axis as in the first transition of Appendix A. h = 1/200.
The colour is u_z tau^A, the axial speed in units of the core scale.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from scipy.integrate import cumulative_trapezoid
from scipy.interpolate import CubicSpline

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

h = 1 / 200
A, D = 0.5 + h, 0.5 - h


def sigma(x):
    x = np.asarray(x, float)
    with np.errstate(divide="ignore", over="ignore", invalid="ignore"):
        e0 = np.where(x > 0, np.exp(-1 / np.where(x > 0, x, 1)), 0.0)
        e1 = np.where(x < 1, np.exp(-1 / np.where(x < 1, 1 - x, 1)), 0.0)
    return e0 / (e0 + e1)


def k(X):
    return 4 * (1 - sigma(np.log1p(X) / 3))


XG = np.linspace(0, 400, 40001)
KG = cumulative_trapezoid(k(XG), XG, initial=0.0)
KS = CubicSpline(XG, KG)


def Kint(X):
    return KS(np.minimum(X, XG[-1])) + k(XG[-1]) * np.maximum(X - XG[-1], 0)


def solve_q(z, tau):
    lo = np.full_like(z, tau)
    hi = tau + z**2 + 1.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        f = mid - z**2 * mid ** (2 * h) - tau
        lo = np.where(f < 0, mid, lo)
        hi = np.where(f < 0, hi, mid)
    return 0.5 * (lo + hi)


def fields(r, z, tau):
    q = solve_q(z, tau)
    eta = z * q ** (-D)
    X = r**2 / 2 / q
    psi = q ** (1 - A) * eta * Kint(X)
    uz = q ** (-A) * k(X) * eta
    return q, eta, psi, uz


def main() -> None:
    fs.setup()
    zz = np.array([0.0, 0.3, 1.0])
    for tau in (1.0, 0.02):
        q = solve_q(zz, tau)
        print(f"tau={tau}: q={q}, eta={zz * q ** (-D)}, residual={q - zz**2 * q**(2*h) - tau}")
    # divergence check by finite differences at one point
    tau, r0, z0, d = 0.02, 0.4, 0.05, 1e-4
    ur = lambda r, z: -(fields(np.array(r), np.array(z + d), tau)[2] - fields(np.array(r), np.array(z - d), tau)[2]) / (2 * d) / r
    uz = lambda r, z: fields(np.array(r), np.array(z), tau)[3]
    div = (r0 + d) * ur(r0 + d, z0) - (r0 - d) * ur(r0 - d, z0)
    div = div / (2 * d) / r0 + (uz(r0, z0 + d) - uz(r0, z0 - d)) / (2 * d)
    print("relative divergence:", float(div / abs(uz(r0, z0) / z0)))

    fig, axes = fs.figure(3.9, ncols=2)
    r = np.linspace(1e-3, 6, 360)
    z = np.linspace(-1.5, 1.5, 300)
    R, Z = np.meshgrid(r, z)
    for ax, tau in zip(axes, (1.0, 0.02)):
        q, eta, psi, uzf = fields(R, Z, tau)
        c = uzf * tau**A
        m = np.abs(c).max()
        pc = ax.pcolormesh(R, Z, c, cmap="RdBu_r", vmin=-m, vmax=m, shading="auto")
        levels = np.linspace(-np.abs(psi).max(), np.abs(psi).max(), 25)
        ax.contour(R, Z, psi, levels=levels[levels != 0], colors=fs.INK, linewidths=0.6, linestyles="solid")
        ax.set_xlabel("distance from the axis $r$")
        ax.set_title(rf"$\tau = {tau:g}$")
        cb = fig.colorbar(pc, ax=ax, fraction=0.05, pad=0.02)
        cb.set_label(r"$u_z\,\tau^{A}$")
    axes[0].set_ylabel("height $z$")
    fig.tight_layout()
    fs.check_no_dashes(fig)
    fs.save(fig, "ch22-streamlines.png")


if __name__ == "__main__":
    main()
