"""The scale sequences (5.3) of the Euler paper, and why the first normal index J is large.

Left: log10 of log h_j, log k_j, log(1/delta_j), log(1/ell_j) for the stages j = J, ..., J+6, with
x_{J-1} = x0 and x_j = j^2 x_{j-1} (Euler.PacketSourceScaleChoice.scaleSequence), and
  log h_j = x_{j-1}/j^5,  log k_j = x_{j-1}/j^2,  log(1/delta_j) = x_{j-1}/j^3,
  log(1/ell_j) = x_{j-1}/j^(7/2)
(Euler.PacketSourceScaleSequence.shear, frequency, spike, supportScale).  The open markers are the
seed packet: h_{J-1} = x0^1000, k_{J-1} = x0^D with D = 1334 (the floor base_power in
Euler.PacketInductionScales.Scales), delta_{J-1} = x0^-(1010), ell_{J-1} = x0^-1000.
Sample constants J = 10^9, x0 = 10^52; the proof only needs them large.

Right: the two leading terms 1/j + C*/j^2 (C* = 80) of the bound (5.12) for log P_j / log k_j,
against the threshold theta/100 with theta = 10^-6 and Q = 1.  The first term comes from
log(1/delta_{j-1}) / log k_j = 1/j.

Writes ch31-scales.png.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

J = 1e9
LOGX0 = 52 * np.log(10)          # ln x0
X0 = 1e52


def scale_logs(nstages=7):
    """Return j values and natural logs of h, k, 1/delta, 1/ell at stages J .. J+nstages-1."""
    js, h, k, d, l = [], [], [], [], []
    xprev = X0
    for n in range(nstages):
        j = J + n
        js.append(n)
        h.append(xprev / j**5)
        k.append(xprev / j**2)
        d.append(xprev / j**3)
        l.append(xprev / j**3.5)
        xprev = j**2 * xprev
    return np.array(js), np.array(h), np.array(k), np.array(d), np.array(l)


if __name__ == "__main__":
    fs.setup()
    fig, (ax, bx) = fs.figure(3.9, ncols=2)
    n, h, k, d, l = scale_logs()
    seeds = []
    for off, (vals, seed, col, lab, mk) in zip((-0.27, -0.09, 0.09, 0.27), [
        (k, 1334 * LOGX0, fs.BLUE, r"frequency $k_j$", "o"),
        (l, 1000 * LOGX0, fs.GREEN, r"inverse support $1/\ell_j$", "s"),
        (d, 1010 * LOGX0, fs.ORANGE, r"inverse spike $1/\delta_j$", "^"),
        (h, 1000 * LOGX0, fs.VERMILION, r"shear $h_j$", "D"),
    ]):
        ax.plot(n, np.log10(vals), marker=mk, color=col, label=lab, ms=4)
        # the four seed values differ by less than 0.13 in this coordinate, so they are
        # spread sideways around J-1 to stay visible
        ax.plot([-1 + off], [np.log10(seed)], marker=mk, mfc="white", color=col, ms=5)
        seeds.append(np.log10(seed))
    ax.annotate("seed values,\nall near 5", xy=(-1, max(seeds) + 2), xytext=(-0.45, 42),
                ha="center", fontsize=9, color=fs.MUTED,
                arrowprops=dict(arrowstyle="-", color=fs.MUTED, lw=0.8))
    ax.set_xticks(range(-1, 7))
    ax.set_xticklabels(["J-1"] + ["J"] + [f"J+{i}" for i in range(1, 7)])
    ax.set_xlim(-1.6, 6.4)
    ax.set_xlabel("stage j")
    ax.set_ylabel(r"$\log_{10}$ of the natural log")
    ax.set_title(r"scales (5.3), $J = 10^9$, $x_0 = 10^{52}$")
    ax.legend(loc="upper left", fontsize=9)

    j = np.geomspace(3, 1e12, 300)
    lead = 1 / j + 80 / j**2
    bx.loglog(j, lead, color=fs.BLUE, label=r"$1/j + 80/j^2$")
    bx.axhline(1e-8, color=fs.VERMILION, ls="--", label=r"$\vartheta/100 = 10^{-8}$")
    jc = (1 + np.sqrt(1 + 320e-8)) / 2e-8  # the root of 1/j + 80/j^2 = 1e-8
    bx.axvline(jc, color=fs.MUTED, lw=0.8)
    bx.text(jc * 1.6, 1e-2, f"crossing near\nj = {jc/1e8:.1f}" + r" $\times 10^8$", fontsize=9)
    bx.set_xlabel("stage j")
    bx.set_ylabel(r"bound for $\log P_j / \log k_j$")
    bx.set_title("the packet condition (5.12) forces J large")
    bx.legend(loc="lower left", fontsize=8.5)
    fig.tight_layout()
    fs.save(fig, "ch31-scales.png")
    print("crossing", jc, "log10 log h:", np.log10(h[:3]), "seed", np.log10(1000 * LOGX0))
