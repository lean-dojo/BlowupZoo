/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.GExpansionRec
import AffineCore.Skeleton.Framework.StageAux.GExpansionHit

/-!
# The hit time from the rate window

We prove `GexpHitTauOfGammaRec`: if the growth rate of the top layer stays within `1 ± K_γ εs` of
`Γ` over the whole growth phase, then the rate `a Ω/Θ` of `log(-Θ)` stays within `1 ± K εs` of `Γ`,
the hit time `τ` of the target lies within `1 ± 2K εs` of `L/Γ`, `τ ≥ 1/Γ`, and the whole stage
`τ + (2 + 1/L)/Γ` fits in `(1 + (4K + 8) εs) / σ_{j-1}`.
-/

public section

namespace AffineCore.Leaves

open AffineCore.Skeleton.StageAux

namespace GexpHitTauOfGammaRec

/-- The parameter inequalities of the hit time argument, for `K_γ εs ≤ 1`: with
`q = kLogCoef εs / L`, `0 < q < 1`, `q ≤ kLogCoef εs^2`, `kLogCoef εs^2 ≤ 1` and
`K_γ εs · kLogCoef εs^2 ≤ εs`. -/
private theorem hog_params (d : LeafData) (hst : GenStanding d) {Kgam : ℝ}
    (hg1 : Kgam * d.epsS ≤ 1) :
    0 < d.L.kLogCoef * d.epsS / RecoverGTop.LTopG d ∧
      d.L.kLogCoef * d.epsS / RecoverGTop.LTopG d < 1 ∧
      d.L.kLogCoef * d.epsS / RecoverGTop.LTopG d ≤ d.L.kLogCoef * d.epsS * d.epsS ∧
      d.L.kLogCoef * d.epsS * d.epsS ≤ 1 ∧
      Kgam * d.epsS * (d.L.kLogCoef * d.epsS * d.epsS) ≤ 1 * d.epsS := by
  have hεs : 0 < d.epsS := hst.hεs
  obtain ⟨-, -, hεs4⟩ := RecoverGTop.sAngG_window d hst
  have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hkpos : 0 < d.L.kLogCoef := hst.hL.kLogCoef_pos
  have hk8 : d.L.kLogCoef * d.epsS ≤ 1 / 8 := by
    have := hst.hsmall.logCoef_eps; nlinarith
  have hL4 := GExpansionHit.gd2s_four_le_L d hst
  have hL0 : 0 < RecoverGTop.LTopG d := by linarith
  have hLinv := GExpansionHit.gd2s_L_inv_le_epss d hst
  have hkε : 0 < d.L.kLogCoef * d.epsS := mul_pos hkpos hεs
  refine ⟨div_pos hkε hL0, ?_, ?_, by nlinarith, ?_⟩
  · have : d.L.kLogCoef * d.epsS / RecoverGTop.LTopG d ≤ d.L.kLogCoef * d.epsS := by
      rw [div_le_iff₀ hL0]; nlinarith
    linarith
  · rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hLinv hkε.le
  · have h1 : Kgam * d.epsS * (d.L.kLogCoef * d.epsS) ≤ 1 := by nlinarith
    nlinarith

end GexpHitTauOfGammaRec

/-- Along a generic growth run over the whole horizon with the rate window `K_γ`, the rate of
`log(-Θ)`, the hit time and the stage length satisfy `HitTauClaim` for every `K ≥ K_γ + kLogCoef εs
+ 1` that meets the smallness conditions. -/
theorem GexpHitTauOfGammaRec.proof : GexpHitTauOfGammaRec :=
  fun d _ _ _ hst hA hγ hKgam hg1 hK hs1 hs2 hCS ↦
    have hp := Leaves.GexpHitTauOfGammaRec.hog_params d hst hg1
    GExpansionHit.hitTau_of_gamma d hst hA hp.1 hp.2.1
      (RecoverGTop.raG_rbG_le_of_standing d hst (RecoverGTop.growthValues_ofLetters d hst.hcGeq)) hγ
      hKgam hp.2.2.1 hg1 hp.2.2.2.1 hp.2.2.2.2 hK
      (by nlinarith [mul_pos hst.hL.kLogCoef_pos hst.hεs]) hs1 hs2 hCS

end AffineCore.Leaves
