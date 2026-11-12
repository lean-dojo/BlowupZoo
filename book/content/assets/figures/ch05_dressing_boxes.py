"""Figure 5.6: the dressing boxes in the (epsilon, eta) plane and the PDE estimates inside them.

Data, all read from the Lean source:

* `BoussinesqBlowup.ReducedSystem.LandingWindows`: the certified boxes. `FlatWindowsDressedBig` works in
  `InAdditiveBox 0.0015 0.002` and `FlatWindowsDressedSmall` in `InAdditiveBox 0.0008 0.0002`
  (|eps_i| <= epsbar, Lambda = 0, |eta_add| <= etabar). `InRealizedBigBox` is |eps_i| <= 0.0015,
  |Lambda| <= 0.00032, |eta_add| <= 1e-10, and `InRealizedSmallBox` is |eps_i| <= 0.0008,
  |Lambda| <= 4e-12, |eta_add| <= 1e-10. `Dressing.fold` moves Lambda into eta_add as
  Lambda * C + eta_add, and `fold_mem_box` is applied with |C| <= 6, so a realized box lands in
  the additive box with eta bound 6 * Lambda bound + eta_add bound.
* `BoussinesqBlowup.StageStep.Landing.Prefix`: the estimates the PDE delivers at stage k, est1 = 0.0014
  for k = 1 and 7.36e-4 for k >= 2 (all three eps_i), estLambda = 3.0e-4 or 3.5e-12, esteta = 5e-11
  or 6e-12. They are drawn after the same fold, at eta = 6 * estLambda + esteta.

The boxes are symmetric in each coordinate, so only the quadrant eps >= 0, eta >= 0 is drawn.
"""

from __future__ import annotations

import figstyle as fsy

CB = 6.0
BIG = (0.0015, 0.002)
SMALL = (0.0008, 0.0002)
REAL_BIG = (0.0015, 0.00032 * CB + 1e-10)
REAL_SMALL = (0.0008, 4e-12 * CB + 1e-10)
EST1 = (0.0014, 3.0e-4 * CB + 5e-11)
EST2 = (7.36e-4, 3.5e-12 * CB + 6e-12)


def boxes(ax, floor):
    ax.add_patch(fsy.Rectangle((0, floor), BIG[0], BIG[1] - floor, facecolor=fsy.SKY, alpha=0.25,
                               edgecolor=fsy.BLUE, lw=1.4))
    ax.add_patch(fsy.Rectangle((0, floor), REAL_BIG[0], REAL_BIG[1] - floor, facecolor="none",
                               edgecolor=fsy.BLUE, lw=1.2, ls="--"))
    ax.add_patch(fsy.Rectangle((0, floor), SMALL[0], SMALL[1] - floor, facecolor=fsy.ORANGE, alpha=0.25,
                               edgecolor=fsy.VERMILION, lw=1.4))
    ax.add_patch(fsy.Rectangle((0, floor), REAL_SMALL[0], REAL_SMALL[1] - floor, facecolor="none",
                               edgecolor=fsy.VERMILION, lw=1.2, ls="--"))
    ax.plot(*EST1, "D", color=fsy.BLUE, ms=6)
    ax.plot(*EST2, "D", color=fsy.VERMILION, ms=6)


def main():
    fsy.setup()
    fig, (a, b) = fsy.figure(4.0, ncols=2)
    boxes(a, 0.0)
    a.set_xlim(0, 0.0017)
    a.set_ylim(0, 0.0022)
    a.set_xlabel("ε (each of ε₁, ε₂, ε₃)")
    a.set_ylabel("η after folding Λ·C into it")
    a.set_title("linear scale")
    a.text(0.00005, 0.00205, "Dressed Big: 0.0015 × 0.002", fontsize=9, color=fsy.BLUE)
    a.text(0.00005, 0.00176, "Realized Big folded: η ≤ 6(0.00032) + 1e-10", fontsize=8.5, color=fsy.BLUE)
    a.text(0.00005, 0.00025, "Dressed Small: 0.0008 × 0.0002", fontsize=9, color=fsy.VERMILION)
    a.annotate("PDE estimate, k = 1", EST1, xytext=(0.00085, 0.00125), fontsize=9,
               arrowprops=dict(arrowstyle="->", color=fsy.MUTED, lw=0.8))
    a.ticklabel_format(style="sci", scilimits=(-3, -3), axis="both")

    floor = 1e-12
    boxes(b, floor)
    b.set_yscale("log")
    b.set_xlim(0, 0.0017)
    b.set_ylim(floor, 5e-3)
    b.set_xlabel("ε (each of ε₁, ε₂, ε₃)")
    b.set_title("logarithmic η")
    b.text(0.00005, 1.4e-10, "Realized Small folded:\nη ≤ 6(4e-12) + 1e-10", fontsize=8.5, color=fsy.VERMILION)
    b.annotate("PDE estimate, k ≥ 2", EST2, xytext=(0.00095, 3e-12), fontsize=9,
               arrowprops=dict(arrowstyle="->", color=fsy.MUTED, lw=0.8))
    b.annotate("PDE estimate, k = 1", EST1, xytext=(0.00085, 2e-5), fontsize=9,
               arrowprops=dict(arrowstyle="->", color=fsy.MUTED, lw=0.8))
    b.ticklabel_format(style="sci", scilimits=(-3, -3), axis="x")
    fig.tight_layout()
    fsy.save(fig, "ch05-dressing-boxes.png")


if __name__ == "__main__":
    main()
