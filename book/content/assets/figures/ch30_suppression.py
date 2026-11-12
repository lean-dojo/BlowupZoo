"""Early smallness of the growing mode: the ratio in (4.12) and its Lean form.

For the ideal scalar equation ((1 + (sigma^2 s^2)^2) Z')' = 2 (1 - sigma^2 (sigma^2 s^2)) Z with
Z(0) = 1, Z'(0) = 0 (sigma plays sqrt(beta)), we compute the early-to-target ratio
max over s in [0, 1] of (|Z'(s)| + |Z(s)|)/Z(T) at the earliest allowed target T = 1/sigma, and plot
it against 1/sigma together with the bound 84 exp(9) Theta exp(-1/(4 sigma)), Theta = T, of
Euler.PacketStage.early_forward_exponential_suppression.  This is the factor exp(-b x_prev) of (4.12)
in the Euler paper, with x_prev comparable to 1/sigma.

Writes ch30-suppression.png.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402


def ratio(sigma):
    T = 1 / sigma

    def rhs(t, y):
        Z, flux = y
        D = 1 + (sigma**2 * t**2) ** 2
        return [flux / D, 2 * (1 - sigma**2 * (sigma**2 * t**2)) * Z]
    ts = np.linspace(0, 1, 200)
    s = solve_ivp(rhs, [0, T], [1.0, 0.0], rtol=1e-10, atol=1e-14, dense_output=True)
    Z, flux = s.sol(ts)
    D = 1 + (sigma**2 * ts**2) ** 2
    early = np.max(np.abs(flux / D) + np.abs(Z))
    return early / s.sol(T)[0], T


if __name__ == "__main__":
    fs.setup()
    inv = np.linspace(4, 200, 60)
    r = []
    b = []
    for iv in inv:
        rr, T = ratio(1 / iv)
        r.append(rr)
        b.append(84 * np.exp(9) * T * np.exp(-iv / 4))
    r, b = np.array(r), np.array(b)
    fig, ax = fs.figure(3.6)
    ax.semilogy(inv, r, color=fs.BLUE, label=r"ideal ratio  $\mathrm{max}_{s \leq 1}\,(|U| + |V|)\,/\,V(T)$")
    ax.semilogy(inv, b, color=fs.VERMILION, ls="--",
                label=r"Lean bound  $84\,e^{9}\,\Theta\,e^{-1/(4\sigma)}$")
    ax.axhline(1, color=fs.MUTED, lw=0.8)
    ax.text(200, 3.0, "ratio 1", color=fs.MUTED, ha="right", va="bottom", fontsize=9)
    ax.set_yticks([10.0**k for k in range(-120, 11, 20)])
    ax.set_ylim(1e-122, 1e14)
    ax.set_xlabel(r"$1/\sigma$  (comparable to $x_{\mathrm{prev}}$;  target $T = 1/\sigma$,  $\Theta = T$)")
    ax.set_ylabel("early size / target size")
    ax.legend(loc="lower left")
    fig.tight_layout()
    fs.save(fig, "ch30-suppression.png")
    k = np.argmax(b < 1)
    print("bound drops below 1 at 1/sigma =", inv[k])
    print("at 1/sigma = 200: ratio", r[-1], "bound", b[-1])
