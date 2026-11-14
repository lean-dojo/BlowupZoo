"""The collapsing core in the (r, z) plane: NS paper (3.2), (4.3) and the scalings of section 2.1.

The similarity coordinates are exact: q solves q - z^2 q^(2h) = tau (from tau = q (1 - eta^2),
z = q^D eta), eta = z / q^D and X = r^2 / (2 q), as in NavierStokes.SimilarityCoordinates.coordinateQ.
The leading field has the form of (4.3), u_theta = q^(-A) E(X), u_z = q^(-A) U(X, eta), but the
profiles are illustrative stand-ins, since the paper's E and U come from an ODE with no closed form:
E = sqrt(2X) (1 + X)^(-1/2 - A) has the axis behaviour E ~ sqrt(2X) and the tail E ~ X^(-A), and
U = a (eta + eta0) exp(-X) carries a small upward bias eta0 > 0. The radial velocity comes from
exact incompressibility, r u_r = -int_0^r s d_z u_z ds.
The exponent is exaggerated to h = 0.15 so the anisotropy tau^(-h) is visible over one decade;
the proof needs 0 < h < 1/100 (LocalAngularGrowth.selected_exponent_small).
Left: log10 u_theta in colour, streamlines of (u_r, u_z), the core X <= 2, |eta| <= 1/2 outlined.
Right: the length and speed scales tau^(1/2), tau^(1/2 - h), tau^(-1/2 - h) with the current time.
Writes ch19-collapsing-core.gif (48 frames) and the key frame ch19-collapsing-core.png.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from matplotlib.animation import FuncAnimation, PillowWriter

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

H = 0.15
A, D = 0.5 + H, 0.5 - H
AMP, ETA0 = 0.6, 0.15
XC, ETAC = 2.0, 0.5
NR, NZ = 90, 150
r = np.linspace(1e-3, 1.4, NR)
z = np.linspace(-1.4, 1.4, NZ)
RR, ZZ = np.meshgrid(r, z)            # shape (NZ, NR)
TAUS = np.geomspace(0.6, 0.02, 48)


def solve_q(zv, tau):
    """Newton on g(q) = q - z^2 q^(2h) - tau, started at q = tau + |z|^(1/D)."""
    q = tau + np.abs(zv) ** (1 / D)
    for _ in range(60):
        g = q - zv**2 * q ** (2 * H) - tau
        dg = 1 - 2 * H * zv**2 * q ** (2 * H - 1)
        q = np.maximum(q - g / dg, 0.5 * q)
    return q


def fields(tau):
    q = solve_q(ZZ, tau)
    eta = ZZ / q**D
    X = RR**2 / (2 * q)
    E = np.sqrt(2 * X) * (1 + X) ** (-0.5 - A)
    uth = q ** (-A) * E
    uz = q ** (-A) * AMP * (eta + ETA0) * np.exp(-X)
    duz = np.gradient(uz, z, axis=0)
    integrand = RR * duz
    cum = np.concatenate([np.zeros((NZ, 1)),
                          np.cumsum(0.5 * (integrand[:, 1:] + integrand[:, :-1]) * np.diff(r), axis=1)], axis=1)
    ur = -cum / RR
    return q, eta, X, uth, ur, uz


def main() -> None:
    fs.setup()
    fig = fs.plt.figure(figsize=(fs.WIDTH, 4.3))
    ax = fig.add_axes([0.065, 0.14, 0.34, 0.74])
    cax = fig.add_axes([0.415, 0.14, 0.014, 0.74])
    bx = fig.add_axes([0.60, 0.14, 0.38, 0.74])
    ts = np.geomspace(0.6, 0.02, 200)
    bx.loglog(ts, ts**0.5, color=fs.BLUE, label=r"radial length $\tau^{1/2}$")
    bx.loglog(ts, ts**D, color=fs.ORANGE, ls="--", label=r"axial length $\tau^{1/2-h}$")
    bx.loglog(ts, ts ** (-A), color=fs.VERMILION, ls="-.", label=r"swirl speed $\tau^{-1/2-h}$")
    bx.invert_xaxis()
    from matplotlib.ticker import FixedLocator, NullFormatter, NullLocator
    bx.xaxis.set_minor_locator(NullLocator())
    bx.xaxis.set_minor_formatter(NullFormatter())
    bx.set_xticks([0.5, 0.2, 0.1, 0.05, 0.02])
    bx.set_xticklabels(["0.5", "0.2", "0.1", "0.05", "0.02"])
    bx.yaxis.set_minor_locator(NullLocator())
    bx.yaxis.set_minor_formatter(NullFormatter())
    bx.yaxis.set_major_locator(FixedLocator([0.2, 0.5, 1, 2, 5, 10]))
    bx.set_yticklabels(["0.2", "0.5", "1", "2", "5", "10"])
    bx.set_xlabel(r"time to blowup $\tau = 1 - t$")
    bx.set_title(f"Core scales (h = {H}, exaggerated)")
    bx.legend(loc="upper left", fontsize=9)
    import matplotlib as mpl
    norm = mpl.colors.Normalize(-1.0, 1.2)
    cb = fig.colorbar(mpl.cm.ScalarMappable(norm=norm, cmap="viridis"), cax=cax,
                      ticks=[-1.0, -0.5, 0.0, 0.5, 1.0])
    cb.ax.set_title(r"$\log_{10} u_\theta$", fontsize=9, pad=6)
    bx.set_ylabel("length or speed (log scale)")
    marks = [bx.plot([], [], "o", color=c, ms=6)[0] for c in (fs.BLUE, fs.ORANGE, fs.VERMILION)]
    state = {}

    def draw(i):
        tau = TAUS[i]
        ax.clear()
        q, eta, X, uth, ur, uz = fields(tau)
        ax.contourf(RR, ZZ, np.clip(np.log10(uth + 1e-12), -1.0, 1.2), levels=np.linspace(-1.0, 1.2, 12),
                    cmap="viridis")
        ax.streamplot(r, z, ur, uz, color="white", density=0.6, linewidth=0.7, arrowsize=0.7)
        # Core boundary drawn exactly: |eta| = ETAC is z = +-ETAC (tau / (1 - ETAC^2))^D,
        # and X = XC is r = sqrt(2 XC q(z)).
        zc = ETAC * (tau / (1 - ETAC**2)) ** D
        zs = np.linspace(-zc, zc, 101)
        rc = np.sqrt(2 * XC * solve_q(zs, tau))
        ax.plot(np.r_[0, rc, 0], np.r_[-zc, zs, zc], color=fs.ORANGE, lw=1.8)
        ax.set_xlim(0, 1.4); ax.set_ylim(-1.4, 1.4)
        ax.set_xlabel("$r$"); ax.set_ylabel("$z$")
        ax.set_title(rf"$\tau = {tau:.3f}$, streamlines of $(u_r, u_z)$", fontsize=10)
        ax.grid(False)
        for m, v in zip(marks, (tau**0.5, tau**D, tau ** (-A))):
            m.set_data([tau], [v])
        return []

    if "--png" not in sys.argv:
        anim = FuncAnimation(fig, draw, frames=len(TAUS), blit=False)
        out = fs.ASSETS / "ch19-collapsing-core.gif"
        anim.save(out, writer=PillowWriter(fps=12), dpi=92)
        print(out, out.stat().st_size)
    draw(30)
    print("key frame tau =", TAUS[30])
    print(fs.save(fig, "ch19-collapsing-core.png"))


if __name__ == "__main__":
    main()
