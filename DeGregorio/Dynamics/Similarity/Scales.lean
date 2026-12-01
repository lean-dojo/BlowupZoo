/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Physical.Reconstruction

/-!
# Expanding scales and their remaining-time asymptotics

Equal spatial and vorticity rates conserve `Cω Cl`. Unit initial scales then
identify the expanding spatial scale with the reciprocal vorticity multiplier.
A uniformly negative rate makes that spatial scale tend to infinity.

If the logarithmic rate converges to `c∞`, then
`Cω(τ) / (T - t(τ)) → -c∞`. The general amplitude-clock library proves the
l’Hôpital limit; no integrability of the rate error is required.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 3.1, the scaling factors `C_ω`, `C_l` and the time `t(τ)` of (3.3), and the finite-time
  argument after them.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace DeGregorio.DynamicRescalingData

section Expansion

variable {data : DynamicRescalingData}

/-- Equal rates make the product of the spatial and vorticity scales stationary. -/
private theorem hasDerivAt_scale_product_eq_zero {τ : ℝ}
    (hlaws : SatisfiesDynamicScaleODEsAt data τ)
    (hrates : data.spatialRate τ = data.vorticityRate τ) :
    HasDerivAt (fun s ↦ data.vorticityScale s * data.spatialScale s) 0 τ := by
  convert hlaws.vorticityScale_hasDerivAt.mul hlaws.spatialScale_hasDerivAt using 1
  rw [hrates]
  ring

/-- Conservation of the scale product on the entire forward rescaled-time interval. -/
private theorem scale_product_eq_initial
    (hlaws : ∀ τ ∈ Ici (0 : ℝ), SatisfiesDynamicScaleODEsAt data τ)
    (hrates : ∀ τ ∈ Ici (0 : ℝ), data.spatialRate τ = data.vorticityRate τ)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    data.vorticityScale τ * data.spatialScale τ =
      data.vorticityScale 0 * data.spatialScale 0 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (hs : s ∈ uIcc (0 : ℝ) τ) ↦
      hasDerivAt_scale_product_eq_zero (hlaws s ((uIcc_of_le hτ ▸ hs).1))
        (hrates s ((uIcc_of_le hτ ▸ hs).1)))
    (intervalIntegrable_const (c := (0 : ℝ)))
  exact sub_eq_zero.mp (by simpa using hftc.symm)

/-- Unit initial scales identify the spatial scale with reciprocal vorticity scale. -/
theorem spatialScale_eq_inv_vorticityScale
    (hlaws : ∀ τ ∈ Ici (0 : ℝ), SatisfiesDynamicScaleODEsAt data τ)
    (hrates : ∀ τ ∈ Ici (0 : ℝ), data.spatialRate τ = data.vorticityRate τ)
    (hinitial : data.vorticityScale 0 * data.spatialScale 0 = 1)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    data.spatialScale τ = (data.vorticityScale τ)⁻¹ := by
  have hproduct : data.vorticityScale τ * data.spatialScale τ = 1 :=
    (scale_product_eq_initial hlaws hrates hτ).trans hinitial
  exact eq_inv_of_mul_eq_one_right hproduct

/-- The physical support scale tends to infinity when the common rate is uniformly
negative. This is the expanding geometry of the target De Gregorio singularity. -/
theorem spatialScale_tendsto_atTop
    (hlaws : ∀ τ ∈ Ici (0 : ℝ), SatisfiesDynamicScaleODEsAt data τ)
    (hpositive : ∀ τ ∈ Ici (0 : ℝ), 0 < data.vorticityScale τ)
    (hrates : ∀ τ ∈ Ici (0 : ℝ), data.spatialRate τ = data.vorticityRate τ)
    (hinitial : data.vorticityScale 0 * data.spatialScale 0 = 1)
    {γ : ℝ} (hγ : 0 < γ)
    (hrate : ∀ τ ∈ Ici (0 : ℝ), data.vorticityRate τ ≤ -γ) :
    Tendsto data.spatialScale atTop atTop := by
  apply (inverseScale_tendsto_atTop hlaws hpositive hrate hγ).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  exact (spatialScale_eq_inv_vorticityScale hlaws hrates hinitial hτ).symm

end Expansion

/-- A limiting negative logarithmic rate fixes the amplitude relative to the
remaining physical time. The finite clock and vanishing amplitude are derived
from the scale laws and uniform negative rate bound. -/
theorem vorticityScale_div_remainingTime_tendsto
    {data : DynamicRescalingData}
    (hlaws : ∀ τ ∈ Ici (0 : ℝ), SatisfiesDynamicScaleODEsAt data τ)
    (hpositive : ∀ τ ∈ Ici (0 : ℝ), 0 < data.vorticityScale τ)
    (hinitial : data.physicalTime 0 = 0)
    {γ c : ℝ} (hγ : 0 < γ)
    (hrate : ∀ τ ∈ Ici (0 : ℝ), data.vorticityRate τ ≤ -γ)
    (hlimit : Tendsto data.vorticityRate atTop (𝓝 c)) :
    Tendsto (fun τ ↦ data.vorticityScale τ / (data.lifetime - data.physicalTime τ))
      atTop (𝓝 (-c)) := by
  apply PDE.Analysis.Evolution.ODE.scale_div_remainingTime_tendsto
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    exact (hlaws τ hτ).vorticityScale_hasDerivAt
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    exact (hlaws τ hτ).physicalTime_hasDerivAt
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    exact (hpositive τ hτ).ne'
  · exact vorticityScale_tendsto_zero hlaws hpositive hrate hγ
  · exact (physicalTime_tendsto hlaws hpositive hrate hγ hinitial).mono_right
      nhdsWithin_le_nhds
  · exact hlimit

/-- The same amplitude ratio in physical time, through the inverse clock.
Continuity of the two rates gives the scale derivatives. -/
theorem vorticityScale_div_remainingTime_rescaledTime_tendsto
    {cl cw : ℝ → ℝ} (hcl : Continuous cl) (hcw : Continuous cw)
    {γ c : ℝ} (hγ : 0 < γ) (hrate : ∀ τ ∈ Ici (0 : ℝ), cw τ ≤ -γ)
    (hlimit : Tendsto cw atTop (𝓝 c)) :
    Tendsto (fun t ↦ (ofRates cl cw).vorticityScale ((ofRates cl cw).rescaledTime t) /
      ((ofRates cl cw).lifetime - t)) (𝓝[<] (ofRates cl cw).lifetime) (𝓝 (-c)) := by
  have hlaws := fun τ (_ : τ ∈ Ici (0 : ℝ)) ↦
    satisfiesDynamicScaleODEsAt_ofRates hcl hcw τ
  have hpositive := fun τ (_ : τ ∈ Ici (0 : ℝ)) ↦ vorticityScale_ofRates_pos cl cw τ
  have h := (vorticityScale_div_remainingTime_tendsto hlaws hpositive
    (physicalTime_ofRates_zero cl cw) hγ hrate hlimit).comp
      (rescaledTime_ofRates_tendsto_atTop hcl hcw hγ hrate)
  apply h.congr'
  have hT := lifetime_pos hlaws hpositive hrate hγ
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)] with t ht htpos
  have himage : t ∈ (ofRates cl cw).physicalTime '' Ici 0 := by
    rw [physicalTime_image hlaws hpositive hrate hγ (physicalTime_ofRates_zero cl cw)]
    exact ⟨htpos.le, ht⟩
  obtain ⟨τ, _, rfl⟩ := himage
  simp only [Function.comp_def, rescaledTime_ofRates_physicalTime cl hcw]

end DeGregorio.DynamicRescalingData
