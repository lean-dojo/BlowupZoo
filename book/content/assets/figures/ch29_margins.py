"""The three smallness scales of the packet estimate, as functions of X = k^theta.

With theta = 10^-6 (the paper's (3.12); Euler.PacketSourceFrequency.theta in Lean), log k = 10^6 log X.
We plot minus the base-10 logarithm of
  the truncation residual R_k = exp(-0.7 X log k) of (3.45),
  the correction size Delta_k = exp(-sqrt X) of Lemma 3.3 (Euler.PacketCorrectionScalar.delta),
  the gradient error k^(-1/4) of (3.13),
and, for scale, the expansion length N_k = floor(X) of (3.34).  The Lean residual is
Euler.PacketCorrectionScalar.residual k X = 2 exp(-(7/10) X log k), whose absorption lemma
residual_small needs X >= 64 and log k >= 1; the grey band marks X < 64.

Writes ch29-margins.png.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

THETA = 1e-6
LN10 = np.log(10)

if __name__ == "__main__":
    fs.setup()
    X = np.geomspace(8, 1e18, 400)
    logk = np.log(X) / THETA
    resid = 0.7 * X * logk / LN10
    corr = np.sqrt(X) / LN10
    grad = 0.25 * logk / LN10
    fig, ax = fs.figure(3.9)
    ax.loglog(X, resid, color=fs.BLUE, label=r"residual $R_k = e^{-0.7\,X\log k}$")
    ax.loglog(X, grad, color=fs.ORANGE, ls="--", label=r"gradient error $k^{-1/4}$")
    ax.loglog(X, corr, color=fs.GREEN, ls="-.", label=r"correction $\Delta_k = e^{-\sqrt{X}}$")
    ax.loglog(X, np.floor(X), color=fs.MUTED, ls=":", label=r"expansion length $N_k = \lfloor X\rfloor$ (its own value, not a log)")
    ax.axvspan(X[0], 64, color=fs.PAPER_2, zorder=0)
    ax.text(22, 1e11, "$X < 64$", ha="center", fontsize=9, color=fs.MUTED)
    cross = X[np.argmax(corr > grad)]
    ax.axvline(cross, color=fs.MUTED, lw=0.8)
    e = int(np.floor(np.log10(cross)))
    ax.text(cross * 1.3, 1e2, r"$\Delta_k < k^{-1/4}$" + "\n" + rf"from $X\approx {cross / 10 ** e:.1f}\times 10^{{{e}}}$",
            fontsize=9.5)
    ax.set_xlabel(r"$X = k^\theta$,  $\theta = 10^{-6}$")
    ax.set_ylabel(r"$-\log_{10}$ of the quantity")
    ax.legend(loc="upper left", fontsize=9.5)
    fig.tight_layout()
    fs.save(fig, "ch29-margins.png")
    print("crossover X", cross, "log10 k there", np.log10(np.e) * np.log(cross) / THETA)
    i = np.argmin(abs(X - 64))
    print("at X=64: -log10 R", resid[i], " -log10 Delta", corr[i], " -log10 k^-1/4", grad[i])
