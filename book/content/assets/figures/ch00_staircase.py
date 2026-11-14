"""The staircase of eight stages: the step height A_k against the time left before T*.

Data sources, in the BoussinesqBlowup modules TowerData.Schedule, TowerData.State and
SolutionConstruction.Readout.Gradient:

* `Schedule.GapLaw`: frakA 0 >= 1e5, rho 1 >= 2.8e23 (frakA 0 / 1e5)^2, and
  rho (n+1) >= exp 67 * frakA n ^ (2.5 + 3.17 (n - 1)) for n >= 1, with frakA n = frakA (n-1) rho n.
  The script takes every inequality with equality, which is the slowest staircase the law allows.
* `Schedule.steerR` and `Schedule.varsigmaR` (the same formula as `TowerData.varsigma` in TowerData.State):
  varsigma k = 1.09 frakA (k-1)^(-1/2) + 3.8 / steer (k+1) * frakA k ^(-1/6), with
  steer m = 0.45 / sqrt 2 for m <= 2 and 55.2 frakA (m-1)^(1/3) rho (m-1)^(-1/2) otherwise.
  The tower field `length` bounds the stage length t (k+1) - t k by varsigma k. The script takes
  every stage length equal to that bound.
* The staircase record of the readout: A k = Aflat k = frakA k / kappa, at kappa = 1e5. At every
  time t in stage k some point has a temperature gradient of at least A k / 2.

All arithmetic is done on base 10 logarithms, since frakA 8 has tens of millions of digits.
"""

import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

LOG10E = math.log10(math.e)
KAPPA_DIGITS = 5.0          # kappa = 1e5
STAGES = 9                  # frakA 0 .. frakA 8

# Digits (base 10 logarithms) of frakA n and rho n under the minimal gap law.
lA = [5.0]
lrho = [None, math.log10(2.8e23) + 2 * (lA[0] - 5.0)]
lA.append(lA[0] + lrho[1])
for n in range(1, STAGES - 1):
    lrho.append(67 * LOG10E + (2.5 + 3.17 * (n - 1)) * lA[n])
    lA.append(lA[n] + lrho[n + 1])


def steer_digits(m):
    if m <= 2:
        return math.log10(0.45 / math.sqrt(2))
    return math.log10(55.2) + lA[m - 1] / 3 - lrho[m - 1] / 2


def varsigma_digits(k):
    """log10 of varsigma k, the upper bound on the length of stage k."""
    a = math.log10(1.09) - lA[max(k - 1, 0)] / 2
    b = math.log10(3.8) - steer_digits(k + 1) - lA[k] / 6
    hi = max(a, b)
    return hi + math.log10(10 ** (a - hi) + 10 ** (b - hi))


lsig = [varsigma_digits(k) for k in range(STAGES)]


def remaining_digits(k):
    """log10 of T* - t k = sum of varsigma j over j >= k (the terms fall off superexponentially)."""
    hi = lsig[k]
    return hi + math.log10(sum(10 ** (s - hi) for s in lsig[k:]))


# Stage k occupies [t k, t (k+1)). Its gradient digits are log10 A k = log10 frakA k - 5.
x_left = [-remaining_digits(k) for k in range(STAGES)]     # log10 of 1 / (T* - t k)
grad = [lA[k] - KAPPA_DIGITS for k in range(STAGES)]

if __name__ == "__main__":
    for k in range(STAGES):
        print(k, "log10 frakA", round(lA[k], 4), "log10 varsigma", round(lsig[k], 4),
              "log10 1/(T*-t_k)", round(x_left[k], 4))
    print("t_2 .. T* at most", sum(10 ** s for s in lsig[2:]))
    fs.setup()
    fig, (ax, bx) = fs.figure(4.2, ncols=2, gridspec_kw=dict(width_ratios=[1.35, 1]))
    # Left: the staircase. x is the number of digits of 1/(T* - t), y the digits of the gradient.
    ks = range(1, STAGES)
    for k in ks:
        x0 = x_left[k]
        x1 = x_left[k + 1] if k + 1 < STAGES else x_left[k] * 1.9
        ax.plot([x0, x1], [grad[k], grad[k]], color=fs.BLUE, lw=2.2)
        if k + 1 < STAGES:
            ax.plot([x1, x1], [grad[k], grad[k + 1]], color=fs.BLUE, lw=1.0, ls=":")
        ax.annotate(f"{k}", (math.sqrt(x0 * x1), grad[k]), textcoords="offset points",
                    xytext=(0, 5), fontsize=9, color=fs.MUTED, ha="center")
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(1, 1e8)
    ax.set_xlabel("digits of 1 / (T* minus t)")
    ax.set_ylabel("digits of the step height A_k")
    ax.set_title("Stages 1 to 8 before T*", loc="left")
    # Right: per stage, the digits of A k and the zeros in the bound on the stage length.
    kk = list(range(1, STAGES))
    width = 0.38
    bx.bar([k - width / 2 for k in kk], [grad[k] for k in kk], width, color=fs.BLUE,
           edgecolor=fs.INK, linewidth=0.6, label="digits of the step height A_k")
    bx.bar([k + width / 2 for k in kk], [-lsig[k] for k in kk], width, color=fs.ORANGE,
           edgecolor=fs.INK, linewidth=0.6, label="zeros after the point in the stage length")
    bx.set_yscale("log")
    bx.set_xticks(kk)
    bx.set_xlabel("stage k")
    bx.set_ylim(1, 1e11)
    bx.legend(loc="upper left", fontsize=8.5)
    bx.set_title("Step height and stage length", loc="left")
    fig.tight_layout()
    fs.save(fig, "ch00-staircase.png")
