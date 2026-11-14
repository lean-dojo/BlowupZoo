"""Why the packet estimates use order-two Gevrey bounds, and the splitting (3.40).

Left: the n-th derivative of the cutoff building block exp(-1/z), z > 0, from which Section 3.1 of
the Euler paper builds chi_1, chi_o and the bump g.  Writing w = 1/z, the derivative is
P_n(w) exp(-w) with P_0 = 1 and P_{n+1}(w) = w^2 (P_n(w) - P_n'(w)); we take the supremum over
w > 0 on a fine grid.  The supremum outgrows n! C^n for every fixed C (a compactly supported
function cannot be analytic) but stays below (n!)^2 2^n, which is the order-two bound
|f|_n <= C R^n (n!)^2 of Section 2.4.

Right: log2 of C(n + d, n) / 2^(n+d) over 0 <= n, d <= 80.  It is never positive, which is the
inequality (n + d)! <= 2^(n+d) n! d! of (3.40); it separates the derivative order n from the shift
d <= 110 (p + 1) accumulated at expansion order p.

Writes ch29-factorial-bounds.png.
"""
from __future__ import annotations

import sys
from math import lgamma, log
from pathlib import Path

import numpy as np
from numpy.polynomial import polynomial as Pl

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

NMAX = 30


def lfact(n):
    return lgamma(n + 1)


def derivative_sups():
    w = np.geomspace(1e-2, 400, 200000)
    P = np.array([1.0])
    out = []
    for n in range(NMAX + 1):
        # log sup |P_n(w)| exp(-w); evaluate in logs to keep the range
        vals = np.abs(Pl.polyval(w, P))
        with np.errstate(divide="ignore"):
            out.append(np.max(np.log10(vals + 1e-300) - w / np.log(10)))
        P = Pl.polymul([0, 0, 1], Pl.polysub(P, Pl.polyder(P)))
    return np.array(out)


if __name__ == "__main__":
    fs.setup()
    fig, (ax, bx) = fs.figure(3.9, ncols=2)
    ns = np.arange(NMAX + 1)
    s = derivative_sups()
    lf = np.array([lfact(n) for n in ns]) / log(10)
    ax.plot(ns, s, "o-", color=fs.BLUE, ms=3.5, label=r"$\sup_z\,|\partial_z^n e^{-1/z}|$")
    ax.plot(ns, lf + ns * np.log10(4), color=fs.VERMILION, ls="--", label=r"$n!\,4^n$")
    ax.plot(ns, 2 * lf + ns * np.log10(2), color=fs.GREEN, ls="-.", label=r"$(n!)^2\,2^n$")
    ax.set_xlabel(r"derivative order $n$")
    ax.set_ylabel(r"$\log_{10}$ of the size")
    ax.set_title("(a) the cutoff is order two Gevrey")
    ax.legend(loc="upper left", fontsize=9.5)
    N = 80
    grid = np.zeros((N + 1, N + 1))
    for n in range(N + 1):
        for d in range(N + 1):
            grid[d, n] = (lfact(n + d) - lfact(n) - lfact(d)) / log(2) - (n + d)
    im = bx.imshow(grid, origin="lower", cmap="viridis", extent=[0, N, 0, N], aspect="auto")
    bx.grid(False)
    cb = fig.colorbar(im, ax=bx)
    cb.set_label(r"$\log_2\,\binom{n+d}{n}\,2^{-(n+d)}$")
    bx.set_xlabel(r"derivative order $n$")
    bx.set_ylabel(r"shift $d$")
    bx.set_title("(b) splitting (3.40): never positive")
    fig.tight_layout()
    fs.save(fig, "ch29-factorial-bounds.png")
    print("max of grid", grid.max())
    print("sup/((n!)^2 2^n) at n=10,20,30:", [10 ** (s[n] - 2 * lf[n] - n * np.log10(2)) for n in (10, 20, 30)])
    print("sup/(n! 4^n):", [10 ** (s[n] - lf[n] - n * np.log10(4)) for n in (10, 20, 30)])
