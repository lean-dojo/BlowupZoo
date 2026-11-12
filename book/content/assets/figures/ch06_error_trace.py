"""Figure 6.5: one error term followed from the PDE to the landing root.

The term is eps_1, the relative drift of the old layer's gradient amplitude during a manoeuvre. Every
number in the boxes is read from BoussinesqBlowup:

* StageStep/Landing/Prefix.lean, `ManoeuvreFan`: the rate of change of the old gradient times the
  manoeuvre length is at most 0.0013 at stage k = 1 and 0.0007 at k >= 2.
* StageStep/Landing/Prefix.lean, `reduced_dressed_prefix_aux_eps1`: |A_k(u)/A_k(ms) - 1| <= 0.0014
  or 7.36e-4, from exp(B) <= 1/(1 - B).
* StageStep/Landing/Prefix.lean, `reduced_dressed_prefix`: eps_1 is that ratio minus one in slow
  time, extended to the whole line by `contDiff_one_extend_Icc` with margin box - est, so the
  dressing lies in `InRealizedBigBox` (|eps_i| <= 0.0015) or `InRealizedSmallBox`
  (|eps_i| <= 0.0008).
* ReducedSystem/LandingWindows.lean, `fold_mem_box` with |C| <= 6 and `Dressing.fold`: the realized
  box sits in `InAdditiveBox 0.0015 0.002` or `InAdditiveBox 0.0008 0.0002`.
* Num/PreCrossingP.lean, `preRhsAP`: eps_1 is variable 7 and multiplies S in the Phi row.
  Num/Cert/SubBox0/DPreBig_Om.lean, `dpreB_OmA`: its interval is +-1729382256910272 / 2^60, and
  `dpreB_OmA_ok` checks that this contains [-0.0015, 0.0015].
* ReducedSystem/LandingWindows.lean, `FlatWindowsDressedBig.signs` with `rbZlo`, `rbZhi`.
* StageStep/Landing/PreCrossing.lean, `hii_of_W`: at k = 1 the landing function changes sign between
  D = 6468109919 / 2^32 and 6674268347 / 2^32, both in [1.47, 1.60].
"""

from __future__ import annotations

import figstyle as fsy

TREES = {
    "PDE tower": fsy.SKY,
    "dressed ODE": fsy.YELLOW,
    "certificates": fsy.GREEN,
}

STEPS = [
    ("PDE tower", "ManoeuvreFan",
     "rate of change of the old gradient × manoeuvre length ≤ 0.0013 (k = 1), 0.0007 (k ≥ 2)"),
    ("PDE tower", "reduced_dressed_prefix_aux_eps1",
     "|A_k(u) / A_k(start) - 1| ≤ 0.0014 or 7.36e-4, since exp(B) ≤ 1/(1 - B)"),
    ("PDE tower", "reduced_dressed_prefix",
     "ε₁ := that ratio - 1 in slow time, extended C¹ with the spare margin: |ε₁| ≤ 0.0015 or 0.0008"),
    ("dressed ODE", "fold_mem_box",
     "Λ·C folded into η with |C| ≤ 6: the additive box 0.0015 × 0.002 (Big) or 0.0008 × 0.0002 (Small)"),
    ("certificates", "preRhsAP and dpreB_OmA",
     "Φ' = S + ε₁·S, ε₁ is variable 7 with interval ±1729382256910272 / 2^60 ⊇ [-0.0015, 0.0015]"),
    ("certificates", "tube certificates, decided by the kernel",
     "every piece checked for all ε₁ in that interval at once (SB0 to SB7 and HB01234, HB567)"),
    ("dressed ODE", "FlatWindowsDressedBig.signs",
     "r > 0 for D up to rbZlo, r < 0 at D = rbZhi, for every dressing in the box"),
    ("PDE tower", "hii_of_W",
     "landing function ≤ 0 at D = 1.55397 and ≥ 0 at D = 1.50597 (k = 1), both in [1.47, 1.60]"),
    ("PDE tower", "Theorem H",
     "the intermediate value theorem picks the first root D* ∈ [1.47, 1.60]"),
]


def main():
    fsy.setup()
    n = len(STEPS)
    step = 1.02
    height = n * step + 0.5
    fig = fsy.plt.figure(figsize=(fsy.WIDTH, height * 0.62))
    ax = fsy.diagram_axes(fig, (0, 14.5), (0, height))
    ax.set_aspect("auto")
    for i, (tree, name, detail) in enumerate(STEPS):
        y = height - 0.35 - (i + 1) * step + 0.12
        fsy.box(ax, 0.2, y, 2.4, 0.78, tree, facecolor=TREES[tree], fontsize=9.5)
        fsy.box(ax, 2.9, y, 11.4, 0.78, "", facecolor=fsy.PAPER_2, fontsize=9.5)
        ax.text(3.1, y + 0.55, name, ha="left", va="center", fontsize=10, fontweight="bold", color=fsy.INK)
        ax.text(3.1, y + 0.22, detail, ha="left", va="center", fontsize=9, color=fsy.INK)
        if i + 1 < n:
            fsy.arrow(ax, (8.6, y), (8.6, y - step + 0.78), linewidth=1.1)
    fsy.save(fig, "ch06-error-trace.png")


if __name__ == "__main__":
    main()
