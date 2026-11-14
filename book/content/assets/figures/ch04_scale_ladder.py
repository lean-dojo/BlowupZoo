"""The ladder of scales in one stage, and the steering angle of the first stages.

Data sources:

* BoussinesqBlowup.Layer.Objects, namespace `LayerParams`: m0 = floor(1/(8 beta)) - 10,
  N = exp(Lambda / (m0 + beta)), ell = N^(-2 beta), thetaSeed = N^(-1 - m0),
  thetaPark = N^(-1 + beta), eps C = N^(-3 beta / 2) (log N)^C, psi0 = steer aPrev^(-1/3).
  The first stage runs at beta = 1/80 (`Tower.TowerData.BaseOK` field `beta1`), where m0 = 0. Later stages keep
  beta or halve it (`SolutionConstruction.Escalation.HalvingRule`, the `halving` field of `Tower.TowerSpec`).
* BoussinesqBlowup.Tower.BaseRun.Exists, `base_child_records_aux_thetaPark`: thetaSeed * exp Lambda =
  thetaPark, so the amplitude gains the factor exp Lambda = N^(m0 + beta) over the stage.
* BoussinesqBlowup.TowerData.State: the layer wave vector is xi = N xiN and the gradient at the origin is
  Agrad = |Theta| * |xi|, so the seed gradient is N^(-m0) |xiN| and the parked one N^beta |xiN|.
* Right panel: `Schedule.steerR` and `Schedule.psi0R` (psi0 m = steer m * frakA (m-1)^(-1/3), with
  steer m = 0.45 / sqrt 2 for m <= 2 and 55.2 frakA (m-1)^(1/3) rho (m-1)^(-1/2) after), along the
  smallest staircase `Schedule.GapLaw` allows (every inequality taken with equality, as in
  ch00_staircase.py), and Aflat = frakA / kappa at kappa = 1e5. Stage k is [t_k, t_(k+1)], in which
  layer k + 1 grows on the background of layer k, so the bar for stage k uses psi0 (k + 1) and
  Aflat k.
"""

import math
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

BETA = 1 / 80
M0 = math.floor(1 / (8 * BETA)) - 10
assert M0 == 0

# Exponents of N, straight from the LayerParams definitions.
seed_amp = -1 - M0
park_amp = -1 + BETA
ell = -2 * BETA
eps = -3 * BETA / 2
seed_grad = seed_amp + 1          # |Theta| * N, times |xiN|
park_grad = park_amp + 1

# Smallest staircase the gap law allows (base 10 logarithms), as in ch00_staircase.py.
LOG10E = math.log10(math.e)
lA = [5.0]
lrho = [None, math.log10(2.8e23)]
lA.append(lA[0] + lrho[1])
for n in range(1, 4):
    lrho.append(67 * LOG10E + (2.5 + 3.17 * (n - 1)) * lA[n])
    lA.append(lA[n] + lrho[n + 1])


def psi0_digits(m):
    steer = (math.log10(0.45 / math.sqrt(2)) if m <= 2
             else math.log10(55.2) + lA[m - 1] / 3 - lrho[m - 1] / 2)
    return steer - lA[m - 1] / 3


stages = [1, 2, 3, 4]
psi = [psi0_digits(m) for m in stages]
background = [lA[m - 1] - 5.0 for m in stages]   # log10 Aflat (m-1) at kappa = 1e5

if __name__ == "__main__":
    print("m0", M0, "exponents", seed_amp, park_amp, ell, eps, seed_grad, park_grad)
    for m, p, b in zip(stages, psi, background):
        print("stage", m - 1, "log10 psi0", round(p, 3), "log10 Aflat(m-1)", round(b, 3))

    fs.setup()
    fig = fs.plt.figure(figsize=(fs.WIDTH, 4.4))
    grid = fig.add_gridspec(2, 2, width_ratios=[1.25, 1], height_ratios=[1.35, 1],
                            hspace=0.12, wspace=0.34)
    top = fig.add_subplot(grid[0, 0])
    bot = fig.add_subplot(grid[1, 0])
    right = fig.add_subplot(grid[:, 1])

    def rung(ax, y, label, colour, x0=0.0, x1=0.34):
        ax.plot([x0, x1], [y, y], color=colour, lw=2.4, solid_capstyle="butt")
        ax.text(x1 + 0.03, y, label, va="center", fontsize=8.2, color=fs.INK)

    # Top: gradients and lengths, near N^0.
    rung(top, park_grad, r"parked gradient  $N^{\beta}\,|\xi_N|$", fs.VERMILION)
    rung(top, seed_grad, r"seed gradient  $N^{-m_0}\,|\xi_N|$", fs.BLUE)
    rung(top, eps, r"error scale  $\varepsilon = N^{-3\beta/2}(\log N)^C$", fs.PURPLE)
    rung(top, ell, r"envelope radius  $\ell = N^{-2\beta}$", fs.GREEN)
    fs.arrow(top, (0.17, seed_grad + 0.0006), (0.17, park_grad - 0.0006), color=fs.MUTED)
    top.set_ylim(-0.031, 0.019)
    top.set_yticks([park_grad, 0.0, eps, ell])
    top.set_yticklabels(["β", "0", "−3β/2", "−2β"])
    top.set_title("one stage in powers of N, at β = 1/80 (m₀ = 0)", fontsize=9, loc="left")

    # Bottom: amplitudes, near N^(-1).
    rung(bot, park_amp, r"parked amplitude  $N^{-1+\beta}$", fs.VERMILION)
    rung(bot, seed_amp, r"seed amplitude  $N^{-1-m_0}$", fs.BLUE)
    fs.arrow(bot, (0.17, seed_amp + 0.0006), (0.17, park_amp - 0.0006), color=fs.MUTED)
    bot.text(0.2, (seed_amp + park_amp) / 2, r"$\times\, e^{\Lambda} = N^{m_0+\beta}$", fontsize=8, color=fs.MUTED,
             va="center")
    bot.set_ylim(-1.0045, -0.9835)
    bot.set_yticks([park_amp, seed_amp])
    bot.set_yticklabels(["−1+β", "−1"])
    bot.set_ylabel("exponent of N", fontsize=8.5)
    bot.yaxis.set_label_coords(-0.2, 1.2)
    for ax in (top, bot):
        ax.set_xlim(0, 1.25)
        ax.set_xticks([])
        ax.grid(False)
        for side in ("top", "right", "bottom"):
            ax.spines[side].set_visible(False)
    # Break marks between the two parts of the axis.
    for ax, y in ((top, 0.0), (bot, 1.0)):
        ax.plot([-0.015, 0.015], [y - 0.02, y + 0.02], transform=ax.transAxes, color=fs.INK,
                lw=0.9, clip_on=False)

    # Right: the steering angle of the first stages and the background it steers on.
    xs = np.arange(len(stages))
    width = 0.38
    right.bar(xs - width / 2, background, width, color=fs.SKY, label="log₁₀ A of the background")
    right.bar(xs + width / 2, psi, width, color=fs.ORANGE, label="log₁₀ ψ₀ of the stage")
    right.set_yscale("symlog", linthresh=10)
    right.axhline(0, color=fs.INK, lw=0.8)
    right.set_xticks(xs)
    right.set_xticklabels([f"stage {m - 1}" for m in stages], fontsize=8)
    right.set_ylim(-1500, 3000)
    right.set_yticks([-1000, -100, -10, 0, 10, 100, 1000])
    right.set_yticklabels(["−1000", "−100", "−10", "0", "10", "100", "1000"], fontsize=8)
    for x, b, p in zip(xs, background, psi):
        right.text(x - width / 2, b * 1.25 if b > 10 else b + 1.5, f"{b:.0f}", ha="center",
                   va="bottom", fontsize=7.2)
        right.text(x + width / 2, p * 1.25 if p < -10 else p - 1.5, f"{p:.1f}".replace("-", "\u2212"), ha="center",
                   va="top", fontsize=7.2)
    right.legend(fontsize=7.6, loc="upper left", frameon=False)
    right.set_title("the smallest staircase the gap law allows", fontsize=9, loc="left")
    right.grid(axis="x", visible=False)
    fs.save(fig, "ch04-scale-ladder.png")
