"""Figure 17.3: the frequency tower of the AffineCore construction.

The layer frequencies are AffineCore.N (AffineCore/Design/Statement/Schedule.lean): N 0 = N0, N 1 = N1 and
N (m + 2) = N (m + 1) ^ Q (m + 2) with Q m = q0 + m. The witness design has q0 = 200
(AffineCore/Design/Proofs/DesignParams/AdmissibleInhabited.lean, designW), and the largeness hypothesis
AffineCore.Interface.LargenessN1 asks (Q 3)^3 <= log N1, so the smallest admissible log N1 is
203^3 = 8,365,427. The figure starts from that value, so log N_n = log N1 * prod_{j=2..n} (200 + j).
The gradient built by stage n is of order N_n^beta with beta = 1/8 (Schedule.beta): the growth phase
stops when the layer amplitude reaches the target N_n^(beta - 1) (Protocol.scheduleOf), and the
layer gradient is that amplitude times N_n |zeta_n|, with the gain of the rest of the stage and
|zeta_n| inside fixed windows (LemmaS.LemSPlus, Windows: Glo = 1/2, Ghi = 4). The figure draws log10 of the
number of decimal digits of N_n, of N_n^(1/8), and of 1/ell_(n+1) = N_n^3, the inverse radius of
the next core (Schedule.ell: ell (m + 2) = N (m + 1) ^ (-suppExp), suppExp = 3).

Data sources: AffineCore/Design/Statement/Schedule.lean (N, Q, beta, ell, suppExp),
AffineCore/Interface/Statement/Threshold.lean (LargenessN1), AffineCore/Design/Proofs/DesignParams/AdmissibleInhabited.lean
(q0 = 200),
AffineCore/Design/Statement/Protocol/Instance.lean (scheduleOf target), AffineCore/Design/Statement/Windows.lean and
AffineCore/Design/Proofs/DesignParams/CompatibleInhabited.lean (windowsW gain window).
"""

from __future__ import annotations

import sys
from pathlib import Path

import mpmath as mp
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402

mp.mp.dps = 40
Q0 = 200
BETA = mp.mpf(1) / 8
STAGES = 10


def Q(m):
    return Q0 + m


def main():
    logN = {1: mp.mpf(Q(3)) ** 3}
    for n in range(2, STAGES + 1):
        logN[n] = logN[n - 1] * Q(n)
    ns = list(range(1, STAGES + 1))
    digits = [logN[n] / mp.log(10) for n in ns]
    grad_digits = [BETA * d for d in digits]
    for n, d, g in zip(ns, digits, grad_digits):
        print(n, mp.nstr(d, 8), mp.nstr(g, 8))

    fig, ax = fs.figure(3.8)
    ax.plot(ns, [float(mp.log10(3 * d)) for d in digits], "^-", color=fs.GREEN,
            label="$1/\\ell_{n+1} = N_n^{3}$, inverse radius of the next core")
    ax.plot(ns, [float(mp.log10(d)) for d in digits], "o-", color=fs.BLUE,
            label="$N_n$, the layer frequency")
    ax.plot(ns, [float(mp.log10(g)) for g in grad_digits], "s-", color=fs.VERMILION,
            label="$N_n^{1/8}$, the gradient scale after stage n")
    ax.set_xlabel("stage n")
    ax.set_ylabel("log10 (number of decimal digits)")
    ax.set_xticks(ns)
    ax.legend(loc="upper left")
    ax.text(5.6, float(mp.log10(digits[0])) + 0.4,
            "log $N_1$ = 203$^3$ = 8,365,427, the least value the largeness condition allows\n"
            "so $N_1$ has %s digits and $N_2 = N_1^{202}$" % f"{int(mp.floor(digits[0])) + 1:,}",
            fontsize=8.5, color=fs.MUTED)
    ax.set_title("$N_{m+2} = N_{m+1}^{\\,q_0 + m + 2}$ with $q_0 = 200$", fontsize=10.5)

    fs.save(fig, "ch17-frequency-tower.png")


if __name__ == "__main__":
    main()
