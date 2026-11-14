"""The Picard series of NS paper Lemma 5.1 and its word estimate (5.8).

The axis system dW/dxi + xi^(-1) diag(0,0,2,0,3,1) W = A0 W + A1 d_eta W + f is solved by
W = sum_k K^k G f with K = G (A0 + A1 d_eta). Expanding K^k gives 2^k words in a multiplication
letter and a derivative letter. A1 is nilpotent in the sense that two adjacent derivative letters
compose to zero (Lean: NavierStokes.VolterraAnalyticBounds.adjacent_derivative_letters_zero), so
only words without two adjacent derivatives survive (GoodWord), and such a word of length k has at
most ceil(k/2) derivatives (NavierStokes.VolterraAnalyticBounds.losses_le_half). The number of
good words of length k is the Fibonacci number F(k+2). Each word is bounded by
wordMajorant a b k = a^k (b max(1, ceil(k/2)))^ceil(k/2) / k!
(NavierStokes.VolterraAnalyticBounds.wordMajorant, norm_word_le), which is summable
(NavierStokes.VolterraAnalyticBounds.summable_wordMajorant).
Left: counts of all words and of good words. Right: F(k+2) wordMajorant a a k for a = 1.5, 2, 3.
"""
from __future__ import annotations

import sys
from math import lgamma, log
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

K = 500
k = np.arange(K + 1)


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


good = [fib(j + 2) for j in k]


def good_bruteforce(n):
    count = 0
    for w in range(2 ** n):
        if w & (w >> 1) == 0:
            count += 1
    return count


def log10_majorant(a, b, j):
    half = (j + 1) // 2
    return (j * log(a) + half * log(b * max(1, half)) - lgamma(j + 1)) / log(10)


def main():
    assert all(good_bruteforce(n) == good[n] for n in range(0, 16))
    fs.setup()
    fig, (ax1, ax2) = fs.figure(3.8, ncols=2)
    ax1.plot(k[:41], k[:41] * np.log10(2), color=fs.MUTED, ls="--", label=r"all words, $2^k$")
    ax1.plot(k[:41], [log(g) / log(10) for g in good[:41]], color=fs.BLUE,
             label=r"good words, $F_{k+2}$")
    ax1.set_xlabel("word length k")
    ax1.set_ylabel(r"$\log_{10}$ count")
    ax1.set_title("Words that survive the nilpotent letter")
    ax1.legend(loc="upper left")
    for a, col, ls in [(1.5, fs.GREEN, "-"), (2, fs.ORANGE, "--"), (3, fs.VERMILION, "-.")]:
        vals = [log(good[j]) / log(10) + log10_majorant(a, a, j) for j in k]
        ax2.plot(k, vals, color=col, ls=ls, label=rf"$a = b = {a}$")
        jmax = int(np.argmax(vals))
        ax2.plot([jmax], [vals[jmax]], "o", color=col)
    ax2.axhline(0, color=fs.INK, lw=0.8)
    ax2.set_xlabel("word length k")
    ax2.set_ylabel(r"$\log_{10}\,F_{k+2}\cdot$ wordMajorant")
    ax2.set_title("Order k contribution to the Picard series")
    ax2.legend(loc="lower left")
    fig.tight_layout()
    fs.save(fig, "ch22-picard.png")
    for a in (1.5, 2, 3):
        vals = [10 ** (log(good[j]) / log(10) + log10_majorant(a, a, j)) for j in k]
        print(a, "sum", sum(vals), "peak at k =", int(np.argmax(vals)), "term k=500:", vals[-1])


if __name__ == "__main__":
    main()
