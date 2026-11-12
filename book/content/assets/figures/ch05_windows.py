"""Figure 5.5: the certified windows of the base stage and the simulated values inside them.

Data. The intervals are the clauses of `FlatWindowsUndressedODE` in
`BoussinesqBlowup.ReducedSystem.LandingWindows.Basic` (`FlatWindowsUndressed` extends it): crossing, W6, W7,
W4, W1, W3, W3_hull, W2, W9, W8, W11, W5.
The dots are the same quantities computed from the reduced ODE integrated in ch05_common.py from
the Lean definitions, at the 27 box points psi0 in {0.002, 0.006, 0.01}, c0 in {0, 1/2, 1},
w in {0, 3/4, 3/2}. W8 is a central difference of `FlatLandingSlope` in D, W11 is the
sensitivity J of `IsFlatT3Sensitivity` carried along the ODE, and W5 is the largest second
derivative of the control, from the exact `flatStep''` on the ramp and a finite difference of
`flatOverTiltControl` in the over-tilt window.

A marker on the right means the base stage of the staircase reads the clause (the reads are in
the modules of `BoussinesqBlowup.Tower.BaseRun`).
"""

from __future__ import annotations

import numpy as np

import figstyle as fsy
from ch05_common import box_grid, stage

INF = np.inf
ROWS = [
    ("crossing: sv", 1.90026, 1.90748, lambda s: s["sv"], True),
    ("crossing: σ", 1.40024, 1.40752, lambda s: s["sigma"], True),
    ("crossing: r = V/Θ", 0.29240, 0.29652, lambda s: s["r_cross"], True),
    ("W6: r before crossing", -INF, 0.32, lambda s: s["sup_r_pre"], True),
    ("W7: landing root D", 1.47, 1.60, lambda s: s["D_land"], True),
    ("W4: sv + D", -INF, 3.8, lambda s: s["SD"], True),
    ("W1: Φ at landing", 2.12, 2.42, lambda s: s["Phi_land"], True),
    ("W3: C at landing", 3.2, 5.7, lambda s: s["C_land"], False),
    ("W3 hull: C at landing", 3.94, 4.06, lambda s: s["C_land"], True),
    ("W2: hold control", 0.175, 0.311, lambda s: s["hold_land"], True),
    ("W9: β − 1", -INF, 0.35, lambda s: s["excess"], False),
    ("W8: dr/dD at the root", -INF, -0.29, lambda s: s["dr_dD"], False),
    ("W11: |J|", -INF, 2.5, lambda s: abs(s["J"]), False),
    ("W5: |p''|", -INF, 15.5, lambda s: s["sup_p2"], False),
]


def main():
    fsy.setup()
    runs = [stage(*pt) for pt in box_grid()]
    n = len(ROWS)
    fig, axes = fsy.plt.subplots(n, 1, figsize=(fsy.WIDTH, 0.5 * n + 0.8))
    colours = {0.002: fsy.BLUE, 0.006: fsy.ORANGE, 0.01: fsy.GREEN}
    yoff = {0.002: -0.18, 0.006: 0.0, 0.01: 0.18}
    for ax, (name, lo, hi, get, read) in zip(axes, ROWS):
        vals = np.array([get(s) for s in runs])
        if np.isfinite(lo):
            w = hi - lo
            x0, x1 = lo - 0.08 * w, hi + 0.08 * w
            ax.add_patch(fsy.Rectangle((lo, -0.35), w, 0.7, facecolor=fsy.SKY, alpha=0.35, lw=0))
            ax.plot([lo, lo], [-0.4, 0.4], color=fsy.INK, lw=1.4)
            ax.plot([hi, hi], [-0.4, 0.4], color=fsy.INK, lw=1.4)
            label = f"[{lo:g}, {hi:g}]"
        else:
            span = hi - vals.min()
            x0, x1 = vals.min() - 0.6 * span, hi + 0.12 * span
            ax.add_patch(fsy.Rectangle((x0, -0.35), hi - x0, 0.7, facecolor=fsy.SKY, alpha=0.35, lw=0))
            ax.plot([hi, hi], [-0.4, 0.4], color=fsy.INK, lw=1.4)
            label = f"≤ {hi:g}"
        for s, v in zip(runs, vals):
            k = round(s["psi"], 3)
            ax.plot([v], [yoff[k]], "o", color=colours[k], ms=3.0, alpha=0.8)
        ax.set_xlim(x0, x1)
        ax.set_ylim(-0.5, 0.5)
        ax.set_yticks([])
        ax.grid(False)
        for side in ("left", "right", "top"):
            ax.spines[side].set_visible(False)
        ax.tick_params(axis="x", labelsize=7.5, pad=1)
        ax.text(-0.01, 0.0, name.replace("−", "-"), transform=ax.transAxes, ha="right", va="center", fontsize=9.5)
        ax.text(1.01, 0.0, label, transform=ax.transAxes, ha="left", va="center", fontsize=9)
        if read:
            ax.plot([1.33], [0.0], transform=ax.transAxes, marker="o", ms=6, clip_on=False, color=fsy.INK)
    handles = [fsy.plt.Line2D([], [], color=c, ls="", marker="o", ms=4, label=f"ψ₀ = {k}")
               for k, c in colours.items()]
    handles += [fsy.plt.Line2D([], [], color=fsy.INK, ls="", marker="o", ms=6, label="read by the base stage")]
    fig.legend(handles=handles, loc="upper center", ncol=5, bbox_to_anchor=(0.55, 1.0), fontsize=8.5)
    fig.subplots_adjust(left=0.24, right=0.75, top=0.95, bottom=0.03, hspace=1.1)
    fsy.save(fig, "ch05-windows.png")
    for name, lo, hi, get, _ in ROWS:
        vals = [get(s) for s in runs]
        print(f"{name:28s} [{lo}, {hi}]  sim {min(vals):.6f} .. {max(vals):.6f}")


if __name__ == "__main__":
    main()
