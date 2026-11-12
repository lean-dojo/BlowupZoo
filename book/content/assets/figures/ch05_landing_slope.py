"""Figure 5.4: the landing slope and its first root.

Data: the reduced ODE integrated in ch05_common.py from the Lean definitions (`rsField`,
`flatControl`, `flatOverTiltField` with the trivial dressing, `FlatLandingSlope`) at the 27 box
points psi0 in {0.002, 0.006, 0.01}, c0 in {0, 1/2, 1}, w in {0, 3/4, 3/2}.

Left: r = V/Theta along the over-tilt window, against u = s - sv, at the base point psi0 = 1/100,
c0 = 0, w = 0, for several hump lengths D. The curve with D = D_land ends at r = 0.
Right: the landing slope FlatLandingSlope as a function of the hump length D for all 27 points,
with an inset around the root that separates them.
The shaded bands
are the certified sign clauses of `FlatWindowsDressedSmall.signs`, which hold for every box point and
every dressing in its box, the trivial one included (r > 0 for D in [0.0005, 1.48], r < 0 for D in
[1.59, 1.75]), and the window `FlatWindowsUndressedODE.W7` (D_land in [1.47, 1.60]), both read from
`BoussinesqBlowup.ReducedSystem.LandingWindows.Basic`.
"""

from __future__ import annotations

import numpy as np

import figstyle as fsy
from ch05_common import box_grid, landing_slope, stage

POS = (0.0005, 1.48)
NEG = (1.59, 1.75)
W7 = (1.47, 1.60)


def main():
    fsy.setup()
    pts = box_grid()
    runs = [stage(*pt, need_w5=False, need_w8=False) for pt in pts]
    Ds = np.linspace(0.02, 1.75, 30)

    fig, (a, b) = fsy.figure(4.2, ncols=2)
    colours = {0.002: fsy.BLUE, 0.006: fsy.ORANGE, 0.01: fsy.GREEN}
    base = runs[-9]                           # psi0 = 0.01, c0 = 0, w = 0
    assert base["psi"] == 0.01 and base["c0"] == 0.0 and base["w"] == 0.0
    from ch05_common import over_tilt_run
    for D, ls in [(1.2, ":"), (1.4, "--"), (base["D_land"], "-"), (1.65, "--"), (1.75, ":")]:
        sol = over_tilt_run(base["psi"], base["sigma"], D, base["xv"], dense=True)
        u = np.linspace(0, D, 300)
        lab = f"D = D_land = {D:.4f}" if ls == "-" else f"D = {D}"
        a.plot(u, sol.sol(u)[2], color=fsy.INK if ls == "-" else fsy.MUTED, ls=ls,
               lw=1.8 if ls == "-" else 1.1, label=lab)
    a.legend(loc="lower left")
    ins = b.inset_axes([0.08, 0.1, 0.42, 0.38])
    for st in runs:
        col = colours[round(st["psi"], 3)]
        rr = [landing_slope(st["psi"], st["sigma"], D, st["xv"]) for D in Ds]
        b.plot(Ds, rr, color=col, lw=0.9, alpha=0.7)
        b.plot([st["D_land"]], [0.0], "o", color=col, ms=3.2)
        e = [st["D_land"] - 0.006, st["D_land"] + 0.006]
        ins.plot(e, [landing_slope(st["psi"], st["sigma"], D, st["xv"]) for D in e], color=col, lw=0.8)
        ins.plot([st["D_land"]], [0.0], "o", color=col, ms=2.6)
    ins.axhline(0, color=fsy.MUTED, lw=0.8, ls=":")
    ins.set_xlim(1.524, 1.538)
    ins.set_ylim(-0.0025, 0.0025)
    ins.tick_params(labelsize=7.5)
    ins.set_title("near the root, 27 points", fontsize=8.5)
    a.axhline(0, color=fsy.MUTED, lw=0.9, ls=":")
    a.set_xlabel("u = s − sv (slow time since the crossing)".replace("−", "-"))
    a.set_ylabel("r = V/Θ")
    a.set_title("r along the over-tilt window at ψ₀ = 0.01, c₀ = w = 0")

    b.axvspan(*POS, color=fsy.SKY, alpha=0.18, lw=0)
    b.axvspan(*NEG, color=fsy.VERMILION, alpha=0.14, lw=0)
    b.axvspan(*W7, ymin=0.44, ymax=0.56, color=fsy.INK, alpha=0.18, lw=0)
    b.axhline(0, color=fsy.MUTED, lw=0.9, ls=":")
    b.text(0.05, 0.045, "certified r > 0 on [0.0005, 1.48]", fontsize=9, ha="left")
    b.text(1.67, 0.2, "r < 0 on\n[1.59, 1.75]", fontsize=9, ha="center")
    b.annotate("W7: D_land in [1.47, 1.60]", (1.535, 0.02), xytext=(0.05, 0.11), fontsize=9,
               arrowprops=dict(arrowstyle="->", color=fsy.MUTED, lw=0.8))
    b.set_xlabel("hump length D")
    b.set_ylabel("landing slope r at sv + D")
    b.set_title("the landing slope as a function of D")
    lo, hi = b.get_ylim()
    m = max(abs(lo), abs(hi))
    b.set_ylim(-m, m)
    b.set_xlim(0, 1.78)
    handles = [fsy.plt.Line2D([], [], color=c, lw=1.6, label=f"ψ₀ = {k}") for k, c in colours.items()]
    b.legend(handles=handles, loc="lower right", bbox_to_anchor=(0.9, 0.0))
    fig.tight_layout()
    fsy.save(fig, "ch05-landing-slope.png")
    d = [st["D_land"] for st in runs]
    print("D_land range", min(d), max(d))


if __name__ == "__main__":
    main()
