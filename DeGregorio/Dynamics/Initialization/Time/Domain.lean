/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Initialization.DerivativeTime

/-!
# Spatial and weighted domains of the time vorticity

The differentiated transport equation gives C¹ spatial regularity of the time
derivative `∂_τ ω`. Oddness and the fixed support differentiate in time. The
two weighted majorants put this derivative in the full paper energy domain.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis PDE.Common
open _root_.DeGregorio _root_.DeGregorio.LinearStability
open scoped Topology

namespace DeGregorio.Dynamics

open Profiles Stability

local notation "f" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f
local notation "ν" => volume.restrict (Ioo (0 : ℝ) 10)

/-- The time vorticity is C¹ in space at each interior local time. -/
theorem LocalInitialization.contDiff_one_time_vorticity
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) :
    ContDiff ℝ 1 (fun x ↦ deriv (p.fields.vorticity x) τ) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x ↦ (p.hasDerivAt_spatial_deriv_time x hτ).differentiableAt, ?_⟩
  have hc := p.continuous_derivative_transport_rhs.comp
    (continuous_id.prodMk (continuous_const
      (y := (⟨τ, Ioo_subset_Icc_self hτ⟩ : Icc (0 : ℝ) p.duration))))
  exact hc.congr fun x ↦ (p.hasDerivAt_spatial_deriv_time x hτ).deriv.symm

/-- Oddness is preserved by the temporal derivative. -/
theorem LocalInitialization.odd_time_vorticity
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) :
    Function.Odd (fun x ↦ deriv (p.fields.vorticity x) τ) := by
  intro x
  have hd := (p.trajectory.solution.regularity.vorticity_time_differentiableAt
    (x := x) hτ).hasDerivAt.neg
  have heq : p.fields.vorticity (-x) =ᶠ[𝓝 τ] fun s ↦ -p.fields.vorticity x s := by
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with s hs
    exact (p.trajectory.odd s (Ioo_subset_Icc_self hs)).1 x
  exact (hd.congr_of_eventuallyEq heq).deriv

/-- Fixed support also holds for the temporal derivative. -/
theorem LocalInitialization.time_vorticity_eq_zero_of_ten_le
    {ε : ℝ} (p : LocalInitialization ε) {τ x : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) (hx : 10 ≤ x) :
    deriv (p.fields.vorticity x) τ = 0 := by
  have heq : p.fields.vorticity x =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with s hs
    exact p.eq_zero_of_ten_le (Ioo_subset_Icc_self hs) hx
  exact ((hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq heq).deriv

/-- Oddness extends the fixed support bound to both normalized endpoints. -/
theorem LocalInitialization.time_vorticity_eq_zero_of_le_abs
    {ε : ℝ} (p : LocalInitialization ε) {τ x : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) (hx : 10 ≤ |x|) :
    deriv (p.fields.vorticity x) τ = 0 := by
  rcases le_total 0 x with hp | hn
  · exact p.time_vorticity_eq_zero_of_ten_le hτ (by
      simpa only [abs_of_nonneg hp] using hx)
  · have hz := p.time_vorticity_eq_zero_of_ten_le hτ (x := -x) (by
      simpa only [abs_of_nonpos hn] using hx)
    have ho : deriv (p.fields.vorticity (-x)) τ =
        -deriv (p.fields.vorticity x) τ := p.odd_time_vorticity hτ x
    rw [ho] at hz
    exact neg_eq_zero.mp hz

/-- The spatial derivative of the time vorticity belongs to the
canonical derivative-weighted L² space. -/
private theorem LocalInitialization.memLp_spatial_deriv_time_vorticity
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) :
    MemLp (fun x ↦ deriv (fun y ↦ deriv (p.fields.vorticity y) τ) x * √(ψ x)) 2 ν := by
  obtain ⟨A, hA, hb⟩ := p.exists_mixed_derivative_majorant
  have hfm :=
    (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.measurable
  apply hA.of_le
    (((measurable_deriv _).mul (measurable_derivativeEnergyWeight hfm).sqrt).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (hb x hx τ hτ).2.trans (le_abs_self _)

/-- Both paper energy integrals of the time vorticity are finite.
This is a domain conclusion, without a decay or smallness assertion. -/
theorem LocalInitialization.weightedEnergyIntegrable_time_vorticity
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) :
    WeightedEnergyIntegrable originCutoff rightCutoff f
      (fun x ↦ deriv (p.fields.vorticity x) τ) := by
  constructor
  · refine (p.memLp_time_vorticity hτ).integrable_sq.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [mul_pow, Real.sq_sqrt (EvolvedSpatial.energyWeight_pos hx).le]
  · refine (p.memLp_spatial_deriv_time_vorticity hτ).integrable_sq.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [mul_pow, Real.sq_sqrt
      (derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)).le]

end DeGregorio.Dynamics
