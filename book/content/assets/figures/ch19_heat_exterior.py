"""The heat exterior of the Navier-Stokes blowup, NS paper (4.29) and Theorem 3.1(iii), (3.5).

Beyond the annulus the leading flow is the purely azimuthal field K(r, tau) e_theta with

    K(r, tau) = c_inf (r^2/2)^(-A) H(4 tau / r^2),
    H(Z) = Gamma(1+h)^(-1) int_0^inf e^(-v) v^h (1 + Z v)^(-h) dv,     A = 1/2 + h,

an exact solution of the radial swirl heat equation -d_tau K = K_rr + K_r/r - K/r^2
(Lean: NavierStokes.RadialHeatProfile.forward_radial_heat_equation; the field
NavierStokes.LocalPaper.Properties.exterior says that on the exterior region A = 0 and D and p
are this heat velocity and its pressure). We take c_inf = 1 and
h = 1/200 (the proof only needs 0 < h < 1/100; its value is chosen by an existence argument).
Left: the ratio K(r, tau)/K(r, 0) = H(4 tau/r^2) for tau = 1e-1 to 1e-4; H(0) = 1, so the\nexterior tends to K(r, 0) = c_inf (r^2/2)^(-A) at every r > 0.
Right: K at three fixed radii against tau, next to the axis scale tau^(-A) of the core
(NavierStokes.AnnularSlowBase.origin gives u_z = j tau^(-A) on the axis; j = 1 here).
The script also checks the heat equation by finite differences and prints the numbers
used in the worked example of chapter 19.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.special import gamma

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

h = 1 / 200
A = 0.5 + h


def H(Z: float) -> float:
    val, _ = quad(lambda v: np.exp(-v) * v**h * (1 + Z * v) ** (-h), 0, np.inf, limit=200)
    return val / gamma(1 + h)


def K(r: float, tau: float) -> float:
    return (r * r / 2) ** (-A) * H(4 * tau / (r * r))


def heat_residual(r: float, tau: float) -> float:
    dr, dt = 1e-3 * r, 1e-4 * tau
    k0 = K(r, tau)
    kr = (K(r + dr, tau) - K(r - dr, tau)) / (2 * dr)
    krr = (K(r + dr, tau) - 2 * k0 + K(r - dr, tau)) / dr**2
    kt = (K(r, tau + dt) - K(r, tau - dt)) / (2 * dt)
    return (-kt - (krr + kr / r - k0 / r**2)) / abs(k0 / r**2)


def main() -> None:
    fs.setup()
    print("H(0) =", H(0.0))
    for r, tau in [(1.0, 0.01), (0.5, 0.01), (1.0, 0.1)]:
        print(f"r={r} tau={tau}: Z={4*tau/r**2:.3f} H={H(4*tau/r**2):.6f} K={K(r,tau):.6f} "
              f"K(r,0)={K(r,0):.6f} rel heat residual={heat_residual(r,tau):.2e}")
    for tau in [0.1, 0.01, 0.001]:
        print(f"tau={tau}: tau^-A={tau**-A:.3f}")

    fig, (ax1, ax2) = fs.figure(3.6, ncols=2)
    rs = np.geomspace(0.003, 4, 200)
    taus = [1e-1, 1e-2, 1e-3, 1e-4]
    colours = [fs.BLUE, fs.ORANGE, fs.GREEN, fs.VERMILION]
    for tau, c in zip(taus, colours):
        ax1.semilogx(rs, [H(4 * tau / r**2) for r in rs], color=c,
                     label=rf"$\tau = 10^{{{int(np.log10(tau))}}}$")
        ax1.axvline(np.sqrt(tau), color=c, lw=0.8, ls=":")
    ax1.set_xlabel("distance from the axis $r$ (dotted: $r = \\sqrt{\\tau}$)")
    ax1.set_ylabel(r"$K(r,\tau)\,/\,K(r,0) = H(4\tau/r^2)$")
    ax1.set_title("Departure from the terminal profile")
    ax1.legend(loc="lower right")

    tt = np.geomspace(1e-4, 0.3, 120)
    for r, c, mk in zip([0.5, 1.0, 2.0], [fs.BLUE, fs.ORANGE, fs.GREEN], ["o", "s", "^"]):
        ax2.loglog(tt, [K(r, t) for t in tt], color=c, label=f"$K$ at $r = {r}$")
        ax2.plot(tt[::20], [K(r, t) for t in tt[::20]], mk, color=c, ls="none")
    ax2.loglog(tt, tt ** (-A), color=fs.VERMILION, ls="--", label=r"core scale $\tau^{-A}$")
    ax2.invert_xaxis()
    ax2.set_xlabel(r"time remaining $\tau = 1 - t$")
    ax2.set_ylabel("speed")
    ax2.set_title("Fixed radii settle, the core scale diverges")
    ax2.legend(loc="upper left")
    fig.tight_layout()
    print(fs.save(fig, "ch19-heat-exterior.png"))


if __name__ == "__main__":
    main()
