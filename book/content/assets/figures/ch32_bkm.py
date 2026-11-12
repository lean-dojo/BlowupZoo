"""The vorticity continuation argument of Section 6.3, run on two model vorticity profiles.

With Z(t) = log(e + ||u(t)||_H3), the logarithmic estimate (6.7) and the energy estimate (5.2)
give Z' <= A + ||omega(t)||_inf Z.  We take A = 1, Z(0) = 1, lifespan T = 1, and solve the equality
  Z(t) = e^{Omega(t)} (1 + int_0^t e^{-Omega(s)} ds),   Omega(t) = int_0^t ||omega(s)||_inf ds,
for ||omega(t)||_inf = (1 - t)^(-1) (the integral diverges, as the Lean theorem
EulerOrdinarySobolev.FiniteLifespan.vorticity_lintegral_eq_top requires at a finite lifespan)
and ||omega(t)||_inf = (1 - t)^(-4/5) (integrable, so Z stays bounded and the solution continues).
The horizontal axis is s = -log10(1 - t), the number of decades to the endpoint.

Writes ch32-bkm.gif (60 frames) and the key frame ch32-bkm.png.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from scipy.integrate import cumulative_trapezoid

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.animation import FuncAnimation, PillowWriter  # noqa: E402

SMAX = 12.0


def profile(gamma, s):
    """Omega(t) and Z(t) on the grid t = 1 - 10^-s."""
    r = 10.0 ** (-s)                     # 1 - t
    t = 1 - r
    if gamma == 1:
        omega_int = np.log(1 / r)
    else:
        omega_int = (1 - r ** (1 - gamma)) / (1 - gamma)
    integrand = np.exp(-omega_int)
    inner = np.concatenate([[0.0], cumulative_trapezoid(integrand, t)])
    Z = np.exp(omega_int) * (1 + inner)
    return omega_int, Z


if __name__ == "__main__":
    fs.setup()
    s = np.linspace(0, SMAX, 4000)
    O1, Z1 = profile(1, s)
    O2, Z2 = profile(0.8, s)
    fig, (ax, bx) = fs.figure(4.0, ncols=2, layout="constrained")
    frames = np.linspace(0.2, SMAX, 60)
    xlab = r"$s = -\log_{10}(1 - t)$, decades to the endpoint"
    lab1 = r"$\|\omega\|_\infty = (1-t)^{-1}$"
    lab2 = r"$\|\omega\|_\infty = (1-t)^{-4/5}$"

    def draw(sf):
        for a in (ax, bx):
            a.clear()
        k = s <= sf
        ax.plot(s[k], O1[k], color=fs.VERMILION, label=lab1)
        ax.plot(s[k], O2[k], color=fs.BLUE, ls="--", label=lab2)
        ax.axhline(5, color=fs.BLUE, ls=":", lw=1)
        ax.text(SMAX - 0.2, 5.6, "limit 5", color=fs.BLUE, ha="right", va="bottom", fontsize=9)
        ax.set_xlim(0, SMAX)
        ax.set_ylim(0, 30)
        ax.set_xlabel(xlab)
        ax.set_ylabel(r"$\Omega(t) = \int_0^t \|\omega(\tau)\|_\infty\, d\tau$")
        ax.set_title("vorticity integral", fontsize=11)
        ax.legend(loc="upper left", fontsize=10)
        bx.semilogy(s[k], Z1[k], color=fs.VERMILION, label=lab1)
        bx.semilogy(s[k], Z2[k], color=fs.BLUE, ls="--", label=lab2)
        bx.set_xlim(0, SMAX)
        bx.set_ylim(0.8, 1e13)
        bx.set_xlabel(xlab)
        bx.set_ylabel(r"Gronwall bound for $Z = \log(e + \|u\|_{H^3})$")
        bx.set_title(rf"bound on $Z$ up to $t = 1 - 10^{{-{sf:.1f}}}$", fontsize=11)
        bx.legend(loc="upper left", fontsize=10)

    anim = FuncAnimation(fig, lambda i: draw(frames[i]), frames=len(frames))
    anim.save(fs.ASSETS / "ch32-bkm.gif", writer=PillowWriter(fps=12), dpi=110)
    draw(SMAX)
    fs.save(fig, "ch32-bkm.png")
    print("final Omega", O1[-1], O2[-1], "Z", Z1[-1], Z2[-1])
