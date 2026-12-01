/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Initialization.DerivativeTime
public import DeGregorio.Stability.EvolvedSpatial.EnergyDerivative
public import PDE.Fluid.DeGregorio.DynamicRescaling.PrincipalValue

/-!
# Differentiating the constructed local paper energy

The normalized classical velocity agrees with the Hilbert primitive, so its
transport value is the residual used by the spatial energy estimates. The
propagated spatial regularity and derived weighted majorants justify
differentiation of both energy integrals.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis PDE.Common
open _root_.DeGregorio _root_.DeGregorio.LinearStability
open scoped Topology

namespace DeGregorio.Dynamics

open Profiles Stability EvolvedSpatial

local notation "f" => interpolatedProfile exactSlopes
local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f (deriv f)
local notation "ψ" => derivativeEnergyWeight 10 f
local notation "ν" => volume.restrict (Ioo (0 : ℝ) 10)

/-- Every closed local slice has the fixed compact support used by the
principal-value identification. -/
theorem LocalInitialization.hasCompactSupport_vorticity
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Icc 0 p.duration) :
    HasCompactSupport (fun x ↦ p.fields.vorticity x τ) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (p.trajectory.support τ hτ)

/-- The normalized local velocity is the principal-value primitive
appearing in the canonical energy estimates. -/
theorem LocalInitialization.velocity_eq_hilbertPVVelocity
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) :
    (fun x ↦ p.fields.velocity x τ) = hilbertPVVelocity (fun x ↦ p.fields.vorticity x τ) :=
  p.trajectory.solution.velocity_eq_hilbertPVVelocity hτ
    (p.trajectory.spatial_vorticity τ (Ioo_subset_Icc_self hτ))
    (p.hasCompactSupport_vorticity (Ioo_subset_Icc_self hτ))
    (p.trajectory.origin τ (Ioo_subset_Icc_self hτ))

/-- Endpoint normalization gives the same rate as the spatial
energy calculation. -/
theorem LocalInitialization.rate_eq_actualRate
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) :
    p.rate τ = actualRate p.fields.vorticity τ := by
  rw [p.trajectory.endpoint τ (Ioo_subset_Icc_self hτ)]
  exact congrArg (fun u : ℝ → ℝ ↦ -u 10 / 10) (p.velocity_eq_hilbertPVVelocity hτ)

/-- The residual in the paper energy pairing is the time derivative
of the same constructed solution. -/
private theorem LocalInitialization.actualResidual_eq_time_deriv
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) :
    actualResidual p.fields.vorticity τ = fun x ↦ deriv (p.fields.vorticity x) τ := by
  have hu := p.velocity_eq_hilbertPVVelocity hτ
  funext x
  unfold actualResidual stationaryResidual actualFields
  dsimp only
  rw [← p.rate_eq_actualRate hτ, ← hu]
  simpa only [one_mul] using
    (eq_sub_iff_add_eq.mpr (p.trajectory.solution.transport (x := x) hτ)).symm

/-- The canonical paper energy of the constructed local solution has the
residual pairing as derivative. All four weighted majorants and the
mixed derivative are derived from this solution. -/
theorem LocalInitialization.hasDerivAt_weightedEnergySquared
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) :
    HasDerivAt (fun t ↦ weightedEnergySquared originCutoff rightCutoff f
      (fun x ↦ p.fields.vorticity x t - f x))
      (2 * actualResidualPairing p.fields.vorticity τ) τ := by
  obtain ⟨A₀, A₁, hA₀, hA₁, hA⟩ := p.exists_spatial_energy_majorants
  obtain ⟨B₀, hB₀, hB⟩ := p.exists_time_vorticity_majorant
  obtain ⟨B₁, hB₁, hD⟩ := p.exists_mixed_derivative_majorant
  have htimes : Ioo 0 p.duration ∈ 𝓝 τ := Ioo_mem_nhds hτ.1 hτ.2
  have hfm :=
    (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.measurable
  have hψm := measurable_derivativeEnergyWeight (L := (10 : ℝ)) hfm
  have hφm : Measurable φ := measurable_energyWeight
    (@contDiff_originCutoff 0).continuous.measurable
    (@contDiff_rightCutoff 0).continuous.measurable hfm (measurable_deriv f)
  have hφ : ∀ᵐ x ∂ν, 0 ≤ φ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (EvolvedSpatial.energyWeight_pos hx).le
  have hψ : ∀ᵐ x ∂ν, 0 ≤ ψ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)).le
  have hq₀ : ∀ᵐ x ∂ν, ∀ t ∈ Ioo 0 p.duration,
      HasDerivAt (fun s ↦ p.fields.vorticity x s - f x)
        (deriv (p.fields.vorticity x) t) t :=
    Eventually.of_forall fun x t ht ↦
      (p.trajectory.solution.regularity.vorticity_time_differentiableAt
        (x := x) ht).hasDerivAt.sub_const (f x)
  have hq₁ : ∀ᵐ x ∂ν, ∀ t ∈ Ioo 0 p.duration,
      HasDerivAt (fun s ↦ deriv (fun y ↦ p.fields.vorticity y s - f y) x)
        (deriv (fun y ↦ deriv (p.fields.vorticity y) t) x) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    intro t ht
    have hd := (p.hasDerivAt_time_spatial_deriv x ht).congr_deriv
      (p.hasDerivAt_spatial_deriv_time x ht).deriv.symm
    apply (hd.sub_const (deriv f x)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact deriv_sub
      ((p.spatial_vorticity_two s (Ioo_subset_Icc_self hs)).differentiable two_ne_zero x)
      ((contDiffOn_two_interpolatedProfile_exactSlopes.contDiffAt
        (Ioo_mem_nhds (by linarith [hx.1]) hx.2)).differentiableAt two_ne_zero)
  have h₀ := hasDerivAt_integral_weighted_sq_of_memLp_bounds htimes hφ
    (q := fun t x ↦ p.fields.vorticity x t - f x)
    (r := fun t x ↦ deriv (p.fields.vorticity x) t) (by
      filter_upwards [htimes] with t ht
      exact (((p.trajectory.spatial_vorticity t (Ioo_subset_Icc_self ht)).continuous.measurable.sub
        hfm).mul hφm.sqrt).aestronglyMeasurable)
    hA₀ hB₀ (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact fun t ht ↦ ⟨(hA x hx t (Ioo_subset_Icc_self ht)).1, hB x hx t ht⟩) hq₀
  have h₁ := hasDerivAt_integral_weighted_sq_of_memLp_bounds htimes hψ
    (q := fun t x ↦ deriv (fun y ↦ p.fields.vorticity y t - f y) x)
    (r := fun t x ↦ deriv (fun y ↦ deriv (p.fields.vorticity y) t) x) (by
      exact Eventually.of_forall fun _ ↦
        ((measurable_deriv _).mul hψm.sqrt).aestronglyMeasurable)
    hA₁ hB₁ (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact fun t ht ↦ ⟨(hA x hx t (Ioo_subset_Icc_self ht)).2, (hD x hx t ht).2⟩) hq₁
  convert h₀.add (h₁.const_mul Certificates.energyMix) using 1
  · rfl
  · unfold actualResidualPairing
    rw [p.actualResidual_eq_time_deriv hτ]
    ring

end DeGregorio.Dynamics
