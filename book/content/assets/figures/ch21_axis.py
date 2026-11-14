"""The axis comparison profile of NS paper Appendix B.3, bounds (B.11), and Proposition B.3.

f0(z) = sum_n (-z/2)^n / (n! (n+1)!) is, in the variable t = z/2, the series
bessel 1 t = sum (-t)^n / (n! (n+1)!) of Lean's NavierStokes.AxisSeries.bessel; in closed form
it is J1(2 sqrt t)/sqrt t. The combination f0 + z f0' is bessel 0 t = J0(2 sqrt t), by
NavierStokes.AxisSeries.bessel_contiguous at k = 0 and NavierStokes.AxisSeries.deriv_bessel.
Lean's certificates:
  cubicLower t = 1 - t/2 + t^2/12 - t^3/144 <= bessel 1 t on [0, 41/20], and cubicLower > 1/4
      there (NavierStokes.AxisProfile.cubicLower_gt_quarter); together they give bessel 1 t > 1/4
      (NavierStokes.AxisSeries.bessel_one_gt_quarter, whose proof contains the cubic bound);
  bessel 1 t <= 1 on [0, 4] (NavierStokes.AxisSeries.bessel_le_odd_partial_sum with one term);
  bessel 0 t < -0.18 on [99/50, 2] (NavierStokes.AxisSeries.bessel_zero_lt_neg_eighteen_hundredths),
      through quarticUpper t = 1 - t + t^2/4 - t^3/36 + t^4/576.
The axis variable is Y = Lambda X in [0, 4.1] with t = chi Y / 2 (NavierStokes.AxisSeries.profile).
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from scipy.special import j0, j1

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

t = np.linspace(1e-9, 2.3, 800)
b1 = j1(2 * np.sqrt(t)) / np.sqrt(t)
b0 = j0(2 * np.sqrt(t))
cubic = 1 - t / 2 + t ** 2 / 12 - t ** 3 / 144
quartic = 1 - t + t ** 2 / 4 - t ** 3 / 36 + t ** 4 / 576


def main():
    fs.setup()
    fig, ax = fs.figure(4.2)
    ax.plot(t, b1, color=fs.BLUE, label=r"$f_0 = \mathrm{bessel}\ 1\ (t)$")
    ax.plot(t, cubic, color=fs.BLUE, ls="--", lw=1.3, label="cubicLower, (B.11)")
    ax.plot(t, b0, color=fs.VERMILION, label=r"$f_0 + z f_0' = \mathrm{bessel}\ 0\ (t)$")
    ax.plot(t, quartic, color=fs.VERMILION, ls="--", lw=1.3, label="quarticUpper")
    ax.axhline(0.25, color=fs.GREEN, lw=1.0, ls=":")
    ax.text(0.03, 0.27, "1/4", color=fs.GREEN, fontsize=9)
    ax.axhline(-0.18, color=fs.PURPLE, lw=1.0, ls=":")
    ax.text(0.03, -0.16, "-0.18", color=fs.PURPLE, fontsize=9)
    ax.axvspan(0, 2.05, color=fs.PAPER_2, zorder=0)
    ax.axvspan(1.98, 2.0, color=fs.YELLOW, alpha=0.6, zorder=0)
    ax.axvline(2.05, color=fs.MUTED, lw=1.0)
    ax.text(2.07, 0.62, "t = 41/20\n(Y = 4.1, chi = 1)", fontsize=9, color=fs.MUTED)
    tt = 2.05
    ax.plot([tt], [1 - tt / 2 + tt ** 2 / 12 - tt ** 3 / 144], "o", color=fs.BLUE)
    ax.annotate("305719/1152000 = 0.26538", (tt, 0.2654), (1.35, 0.48), fontsize=9,
                arrowprops=dict(arrowstyle="-", color=fs.MUTED, lw=0.8))
    ax.text(1.97, 0.97, "shaded: [99/50, 2], where\nbessel 0 < -0.18 is certified", fontsize=9,
            ha="right", va="top", color=fs.MUTED)
    ax.annotate("t = 1.98: quarticUpper = -0.18884", (1.98, -0.1888), (1.2, -0.45), fontsize=9,
                arrowprops=dict(arrowstyle="-", color=fs.MUTED, lw=0.8))
    ax.set_xlim(0, 2.3)
    ax.set_ylim(-0.82, 1.05)
    ax.set_xlabel(r"$t = \chi Y/2$")
    ax.legend(loc="lower left", ncol=2, columnspacing=1.5)
    ax.set_title("Axis comparison profile and its two certified bounds")
    fs.save(fig, "ch21-axis-profile.png")
    q = lambda s: 1 - s + s ** 2 / 4 - s ** 3 / 36 + s ** 4 / 576
    print("cubic(2.05) =", 1 - 2.05 / 2 + 2.05 ** 2 / 12 - 2.05 ** 3 / 144, 305719 / 1152000)
    print("quartic(1.98) =", q(1.98), -75535511 / 400000000, " J0 there:", j0(2 * np.sqrt(1.98)))
    s4 = 2.0
    f = j1(2 * np.sqrt(s4)) / np.sqrt(s4)
    # profile chi Y = bessel1(chi Y/2); -8 f'(4)/f(4) with chi = 1, d/dY = (1/2) d/dt
    h = 1e-6
    fp = (j1(2 * np.sqrt(s4 + h)) / np.sqrt(s4 + h) - j1(2 * np.sqrt(s4 - h)) / np.sqrt(s4 - h)) / (2 * h)
    print("f0 at Y=4:", f, " -8 f'(4)/f(4) =", -8 * 0.5 * fp / f)


if __name__ == "__main__":
    main()
