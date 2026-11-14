"""Growth then viscous decay of one pulse: NS paper (7.2), (7.10), (7.11), (7.12), (7.16).

Along a pulse of length L_s in the pulse time v, the tilt of the phase normal (radial over
tangential wavenumber) is s(v) = u*/2 + u* v / L_s (the sign sigma = +1 in (7.2)).
The growing eigenvalue of the projected pulse operator is lambda(v) = lambda0 / sqrt(1 + s^2)
(7.10) and the reference viscous damping is d_ref = lambda0 (1 + s^2) / (1 + u*^2)^(3/2)
(7.11 with the choice of B_s in (7.2)). The envelope is
P(v) = exp( int_{L_s/2}^v (lambda - d_ref) dw )   (7.12),
so log P and its derivative vanish at v = L_s/2 and P <= 1 (7.16).
Illustrative constants: lambda0 = 1, u* = 1, L_s = 40 (the proof fixes them per label).
Top row: the wave pattern cos(2 pi (s(v) R + Y)) scaled by P(v) at five pulse times, in a
local (radial R, tangential Y) window; the wavefronts turn as s grows.
The pulse itself is built in Lean in NavierStokes.SelectedSignedDynamics (unitPulse_ode).
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from matplotlib.gridspec import GridSpec

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

LAM0, USTAR, LS = 1.0, 1.0, 40.0


def s(v):
    return USTAR / 2 + USTAR * v / LS


def lam(v):
    return LAM0 / np.sqrt(1 + s(v) ** 2)


def dref(v):
    return LAM0 * (1 + s(v) ** 2) / (1 + USTAR**2) ** 1.5


def logP(v):
    w = np.linspace(LS / 2, v, 2001)
    return np.trapezoid(lam(w) - dref(w), w)


def main() -> None:
    fs.setup()
    vs = np.linspace(0, LS, 401)
    lp = np.array([logP(v) for v in vs])
    P = np.exp(lp)
    print("P(0) =", P[0], " P(L_s) =", P[-1], " max at v/L_s =", vs[np.argmax(P)] / LS)
    print("lambda(0), d(0) =", lam(0.0), dref(0.0), "; lambda(L_s), d(L_s) =", lam(LS), dref(LS))

    fig = fs.plt.figure(figsize=(fs.WIDTH, 5.6))
    outer = GridSpec(2, 1, height_ratios=[1.0, 1.35], hspace=0.42, figure=fig,
                     left=0.08, right=0.98, top=0.9, bottom=0.09)
    gs = outer[0].subgridspec(1, 5, wspace=0.25)
    gb = outer[1].subgridspec(1, 2, wspace=0.3)
    R, Y = np.meshgrid(np.linspace(0, 2, 160), np.linspace(0, 2, 160))
    for i, frac in enumerate([0.1, 0.3, 0.5, 0.7, 0.9]):
        v = frac * LS
        ax = fig.add_subplot(gs[0, i])
        ax.imshow(np.exp(logP(v)) * np.cos(2 * np.pi * (s(v) * R + Y)), origin="lower",
                  extent=(0, 2, 0, 2), cmap="RdBu_r", vmin=-1, vmax=1)
        ax.set_title(f"$v/L_s = {frac}$\n$s = {s(v):.2f}$, $P = {np.exp(logP(v)):.2f}$", fontsize=9)
        ax.set_xticks([]); ax.set_yticks([]); ax.grid(False)
        if i == 0:
            ax.set_ylabel("tangential")
        ax.set_xlabel("radial")

    ax1 = fig.add_subplot(gb[0, 0])
    ax1.plot(vs / LS, lam(vs), color=fs.BLUE, label=r"growth $\lambda(v)$")
    ax1.plot(vs / LS, dref(vs), color=fs.VERMILION, ls="--", label=r"damping $d_{\mathrm{ref}}(v)$")
    ax1.set_xlabel(r"pulse time $v/L_s$")
    ax1.set_ylabel(r"rate (units of $\lambda_0$)")
    ax1.set_title("Growth falls, damping rises")
    ax1.legend(loc="upper left", bbox_to_anchor=(0.02, 1.0))
    ax2 = fig.add_subplot(gb[0, 1])
    ax2.plot(vs / LS, P, color=fs.GREEN)
    ax2.fill_between(vs / LS, 0, P, color=fs.GREEN, alpha=0.15)
    ax2.axvline(0.5, color=fs.MUTED, lw=0.8, ls=":")
    ax2.set_xlabel(r"pulse time $v/L_s$")
    ax2.set_ylabel(r"envelope $P(v)$")
    ax2.set_title(r"Envelope (7.12), peak $1$ at $v = L_s/2$")
    print(fs.save(fig, "ch19-pulse-envelope.png"))


if __name__ == "__main__":
    main()
