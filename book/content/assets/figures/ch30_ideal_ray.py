"""The ideal ray turning in the rotating frame, and the transverse velocity growing under it.

Left: the ideal ray of (4.17) in the Euler paper, P0 = x^2, Q0 = -2 beta tau, N0 = 1, projected
onto the moving (p, n) plane and normalized, (x^2 p + n)/sqrt(1 + x^4), as in the paper's Figure 2.
The marks are x = 0 (activation), x = 1 (end of the growth interval used for (4.22)) and the
target x = 2.

Right: the ideal velocity amplitude V_lambda, solving (4.21), (D V')' = 2 (1 - beta P0) V with
D = 1 + P0^2, V(0) = 1, V'(0) = lambda, for beta = 1/100 (so x_prev is about 10) and lambda = 0, 2.
The dotted curve is the lower bound cosh(tau/sqrt 2) of Section 4.4, valid while x <= 1.  The
horizontal axis is the scaled time x = sqrt(beta) tau.  This is the equation that the Lean lemmas
of Euler.PacketGrowth take as hypothesis, such as
Euler.PacketGrowth.scalarODE_slope_uniform_lower_rational, with epsilon^2 = beta.

Writes ch30-ideal-ray.gif (60 frames) and the key frame ch30-ideal-ray.png.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.animation import FuncAnimation, PillowWriter  # noqa: E402

BETA = 0.01
XMAX = 2.4
TAUMAX = XMAX / np.sqrt(BETA)


def solve_v(lam):
    def rhs(tau, y):
        V, flux = y                          # flux = D V'
        P0 = BETA * tau**2
        D = 1 + P0**2
        return [flux / D, 2 * (1 - BETA * P0) * V]
    s = solve_ivp(rhs, [0, TAUMAX], [1.0, lam], rtol=1e-10, atol=1e-12, dense_output=True)
    return s


taus = np.linspace(0, TAUMAX, 600)
xs = np.sqrt(BETA) * taus
SOLS = {lam: solve_v(lam) for lam in (0.0, 2.0)}
VALS = {lam: s.sol(taus)[0] for lam, s in SOLS.items()}


def ray(x):
    return np.array([x**2, 1.0]) / np.sqrt(1 + x**4)


def build():
    fig = plt.figure(figsize=(fs.WIDTH, 3.9))
    ax = fig.add_axes([0.03, 0.12, 0.36, 0.78])
    bx = fig.add_axes([0.52, 0.15, 0.45, 0.73])
    th = np.linspace(0, np.pi / 2, 200)
    ax.plot(np.cos(th), np.sin(th), color=fs.LINE, lw=1)
    xx = np.linspace(0, XMAX, 200)
    tr = np.array([ray(x) for x in xx])
    ax.plot(tr[:, 0], tr[:, 1], color=fs.MUTED, lw=1)
    for x, lab in [(0, "$x = 0$  activation"), (1, "$x = 1$"), (2, "$x = 2$  target")]:
        r = ray(x)
        ax.plot(*r, "o", color=fs.BLACK, ms=4, zorder=5)
        ax.text(r[0] + 0.05, r[1] + 0.03, lab, fontsize=10,
                bbox=dict(boxstyle="round,pad=0.1", fc="white", ec="none"))
    ax.annotate("", xy=(1.18, 0), xytext=(0, 0), arrowprops=dict(arrowstyle="-|>", color=fs.INK))
    ax.annotate("", xy=(0, 1.18), xytext=(0, 0), arrowprops=dict(arrowstyle="-|>", color=fs.INK))
    ax.text(1.21, 0.0, "$p$", fontsize=12, va="center")
    ax.text(0.0, 1.22, "$n$", fontsize=12, ha="center")
    arr = ax.annotate("", xy=tuple(ray(0)), xytext=(0, 0),
                      arrowprops=dict(arrowstyle="-|>", color=fs.VERMILION, lw=2.2))
    ax.set_xlim(-0.08, 1.45); ax.set_ylim(-0.08, 1.35)
    ax.set_aspect("equal"); ax.axis("off")
    title = ax.set_title("")

    bx.semilogy(xs, VALS[0.0], color=fs.BLUE, label=r"$V_\lambda$,  $\lambda = 0$")
    bx.semilogy(xs, VALS[2.0], color=fs.ORANGE, ls="--", label=r"$V_\lambda$,  $\lambda = 2$")
    low = xs <= 1
    bx.semilogy(xs[low], np.cosh(taus[low] / np.sqrt(2)), color=fs.GREEN, ls=":", lw=2.2,
                label=r"$\cosh(\tau/\sqrt{2})$, valid for $x \leq 1$")
    bx.axvline(1, color=fs.MUTED, lw=0.8)
    bx.axvline(2, color=fs.MUTED, lw=0.8)
    bx.set_xlabel(r"scaled time $x = \sqrt{\beta}\,\tau$,  $\beta = 1/100$")
    bx.set_ylabel(r"transverse amplitude $V$")
    bx.set_xlim(0, XMAX + 0.06)
    bx.set_ylim(0.4, 3e9)
    bx.legend(loc="upper left", frameon=True, facecolor="white", edgecolor="none", framealpha=1)
    dot, = bx.plot([0], [1], "o", color=fs.VERMILION, ms=7, clip_on=False, zorder=6)

    def draw(x):
        r = ray(x)
        arr.xy = tuple(r)
        i = min(np.searchsorted(xs, x), len(xs) - 1)
        dot.set_data([x], [VALS[0.0][i]])
        title.set_text(f"normalized ray at $x = {x:.2f}$")
        return arr, dot, title

    return fig, draw


if __name__ == "__main__":
    fs.setup()
    frames = np.linspace(0, XMAX, 60)
    fig, draw = build()
    anim = FuncAnimation(fig, lambda i: draw(frames[i]), frames=len(frames))
    anim.save(fs.ASSETS / "ch30-ideal-ray.gif", writer=PillowWriter(fps=12), dpi=110)
    plt.close(fig)
    fig, draw = build()
    draw(1.5)
    fs.save(fig, "ch30-ideal-ray.png")
    i1 = np.searchsorted(xs, 1.0)
    print("V0(x=1) =", VALS[0.0][i1], " cosh bound", np.cosh(taus[i1] / np.sqrt(2)))
    print("V0(x=2) =", VALS[0.0][np.searchsorted(xs, 2.0)])
