"""Figure 11.1: the gradient lower bound A(stage t)/2 as a step function of time.

The staircase of the final theorem is staircaseOf T h: its times are the parking times t_k and its
heights are the flat values A_k = Aflat k. The readout gives, for every t in [t_k, t_(k+1)), a point
where |grad theta(t)| >= A_k / 2. The figure evaluates the flat values with the gap law at equality,
starting from the smallest values it allows:
* frakA_0 = kappa A_0 = 1e5 (GapLaw.frakA0 and the base normalisation), with kappa = 1e5, the value
  at which gradientBlowupAt_of_windows builds the solution, so A_k = frakA_k / 1e5;
* rho_1 = 2.8e23 (GapLaw.rho1 with frakA_0 = 1e5);
* rho_(n+1) = exp(67) frakA_n^(2.5 + 3.17 (n - 1)) for n >= 1 (GapLaw.gap), frakA_n = frakA_(n-1) rho_n.
Stage lengths are drawn at their upper bound varsigma_k (TowerSpec.length:
t_(k+1) - t_k <= varsigma k), with varsigma k = 1.09 frakA_(k-1)^(-1/2) + 3.8 steer(k+1)^(-1)
frakA_k^(-1/6) and steer m = 0.45 / sqrt 2 for m <= 2, 55.2 frakA_(m-1)^(1/3) rho_(m-1)^(-1/2)
otherwise (TowerData.State varsigma, Tower.Schedule.steerR). For k >= 2 this is 1.1588 frakA_(k-1)^(-1/2).
Because the real stage lengths are only bounded above, the real distances to T* are no larger.
The horizontal axis is the number of decimal digits of T* - t, that is -log10(T* - t), on a log
scale, because the stages after the second are shorter than 1e-14. The vertical axis is
log10 log10 (A_k / 2). Everything is computed with mpmath, since frakA_4 already has about 8,757
digits.

Data sources: BoussinesqBlowup/TowerData/Schedule.lean (GapLaw, steerR, varsigmaR, tail_time_le),
TowerData/State.lean (Aflat, frakA, rho, varsigma, StateRed), Tower/TheoremK/Prefixes.lean
(TowerSpec.length), SolutionConstruction/Readout/Gradient.lean (staircaseOf, readout_grad),
Outline.lean (gradientBlowupAt_of_windows at kappa = 1e5).
"""

from __future__ import annotations

import sys
from pathlib import Path

import mpmath as mp

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402

mp.mp.dps = 30
KAPPA = mp.mpf("1e5")
STAGES = 7


def schedule():
    fA = [mp.mpf("1e5")]
    rho = [None, mp.mpf("2.8e23")]
    fA.append(fA[0] * rho[1])
    for n in range(1, STAGES):
        r = mp.e ** 67 * fA[n] ** (mp.mpf("2.5") + mp.mpf("3.17") * (n - 1))
        rho.append(r)
        fA.append(fA[n] * r)
    return fA, rho


def steer(m, fA, rho):
    if m <= 2:
        return mp.mpf("0.45") / mp.sqrt(2)
    return mp.mpf("55.2") * fA[m - 1] ** (mp.mpf(1) / 3) * rho[m - 1] ** (-mp.mpf(1) / 2)


def varsigma(k, fA, rho):
    return (mp.mpf("1.09") * fA[k - 1] ** (-mp.mpf(1) / 2)
            + mp.mpf("3.8") / steer(k + 1, fA, rho) * fA[k] ** (-mp.mpf(1) / 6))


def main() -> None:
    fA, rho = schedule()
    ks = list(range(1, STAGES))
    lengths = {k: varsigma(k, fA, rho) for k in range(1, STAGES)}
    # T* - t_k = sum of the lengths from stage k on; the terms after the first are negligible,
    # but they are added anyway (up to the last stage computed).
    dist = {k: mp.fsum(lengths[j] for j in range(k, STAGES)) for k in ks}
    digits = {k: float(-mp.log10(dist[k])) for k in ks}
    height = {k: float(mp.log10(mp.log10(fA[k] / KAPPA / 2))) for k in ks}
    for k in ks:
        print(f"k={k}: log10 A_k = {float(mp.log10(fA[k] / KAPPA)):.1f}, "
              f"T* - t_k = 10^{-digits[k]:.1f}, log10 log10 (A_k/2) = {height[k]:.2f}")
    print("varsigma_k * frakA_(k-1)^(1/2) for k >= 2:",
          [float(lengths[k] * fA[k - 1] ** 0.5) for k in range(2, STAGES)])

    fig, ax = fs.figure(3.8)
    last = ks[-1]
    xs_end = digits[last] * 3
    for k in ks:
        x0 = digits[k]
        x1 = digits[k + 1] if k + 1 in digits else xs_end
        ax.plot([x0, x1], [height[k], height[k]], color=fs.BLUE, lw=2.2)
        if k + 1 in digits:
            ax.plot([x1, x1], [height[k], height[k + 1]], color=fs.BLUE, lw=1.0, ls=":")
        ax.plot(x0, height[k], "o", color=fs.BLUE, ms=5)
        ax.annotate(f"t_{k}", (x0, height[k]), textcoords="offset points", xytext=(4, 7), fontsize=9)
        digits_A = float(mp.log10(fA[k] / KAPPA / 2))
        ax.annotate(f"A_{k}/2 about 10^{digits_A:,.0f}", (x0, height[k]), textcoords="offset points",
                    xytext=(4, -14), fontsize=8, color=fs.MUTED)
    ax.set_xscale("log")
    ax.set_xlim(1.5, xs_end)
    ax.set_ylim(0.8, height[last] + 0.6)
    ax.set_xlabel("decimal digits of T* - t, that is -log10(T* - t), with T* at the far right")
    ax.set_ylabel("log10 log10 of A(stage t) / 2")
    ax.set_title("The gradient lower bound A(stage t) / 2 of the readout")
    fig.tight_layout()
    print(fs.save(fig, "ch11-readout.png"))


if __name__ == "__main__":
    main()
