/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Estimates.HigherOrder

/-!
# Regularity of the singular stability weights

The weights are continuous inside the support when their profile denominators
do not vanish. Measurability also holds at the totalized singular points.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2, the weight `φ` of (4.6), and Section 4.4, the weight `ψ` of (4.37).
-/

@[expose] public section

noncomputable section

open Set

namespace DeGregorio.LinearStability

/-- The explicit singular kernel is continuous away from its two endpoints. -/
private theorem continuousOn_singularKernel {L e f : ℝ} :
    ContinuousOn (singularKernel L e f) (Ioo 0 L) := by
  intro x hx
  have hxne : x ≠ 0 := hx.1.ne'
  have hxpow : x ^ 3 ≠ 0 := pow_ne_zero _ hxne
  have hL : 0 < L := hx.1.trans hx.2
  have hden : L ^ 2 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  apply ContinuousAt.continuousWithinAt
  unfold singularKernel
  simp only [zpow_neg, zpow_ofNat, pow_one]
  fun_prop

/-- Continuity of the profile factors needs only continuity of the given first
derivative on the open interval. -/
private theorem continuousOn_profileCombination {L : ℝ}
    {chiOrigin chiRight omegaBar omegaBarX : ℝ → ℝ}
    (hchiOrigin : ContinuousOn chiOrigin (Ioo 0 L))
    (hchiRight : ContinuousOn chiRight (Ioo 0 L))
    (homegaBar : ContinuousOn omegaBar (Ioo 0 L))
    (homegaBarX : ContinuousOn omegaBarX (Ioo 0 L)) :
    ContinuousOn (profileCombination L chiOrigin chiRight omegaBar omegaBarX) (Ioo 0 L) := by
  unfold profileCombination originProfileFactor rightProfileFactor
  fun_prop

/-- Nonvanishing of the denominator gives interior continuity of (4.6). -/
theorem continuousOn_energyWeight {L e f : ℝ}
    {chiOrigin chiRight omegaBar omegaBarX : ℝ → ℝ}
    (hchiOrigin : ContinuousOn chiOrigin (Ioo 0 L))
    (hchiRight : ContinuousOn chiRight (Ioo 0 L))
    (homegaBar : ContinuousOn omegaBar (Ioo 0 L))
    (homegaBarX : ContinuousOn omegaBarX (Ioo 0 L))
    (hden : ∀ x ∈ Ioo 0 L,
      profileCombination L chiOrigin chiRight omegaBar omegaBarX x ≠ 0) :
    ContinuousOn (energyWeight L e f chiOrigin chiRight omegaBar omegaBarX) (Ioo 0 L) :=
  continuousOn_singularKernel.mul
    ((continuousOn_profileCombination hchiOrigin hchiRight homegaBar homegaBarX).inv₀ hden)

/-- Totalized division makes the derivative weight globally measurable, including endpoints. -/
theorem measurable_derivativeEnergyWeight {L : ℝ} {omegaBar : ℝ → ℝ}
    (homegaBar : Measurable omegaBar) : Measurable (derivativeEnergyWeight L omegaBar) := by
  unfold derivativeEnergyWeight
  fun_prop

/-- Nonvanishing of the profile supplies interior continuity of (4.37). -/
theorem continuousOn_derivativeEnergyWeight {L : ℝ} {omegaBar : ℝ → ℝ}
    (homegaBar : ContinuousOn omegaBar (Ioo 0 L))
    (hprofile : ∀ x ∈ Ioo 0 L, omegaBar x ≠ 0) :
    ContinuousOn (derivativeEnergyWeight L omegaBar) (Ioo 0 L) := by
  unfold derivativeEnergyWeight
  apply ((homegaBar.inv₀ hprofile).neg).mul
  exact (continuousOn_const.div continuousOn_id (fun x (hx : x ∈ Ioo 0 L) ↦ hx.1.ne')).sub
    (continuousOn_id.div_const _)

end DeGregorio.LinearStability
