/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Initialization.WeightedBounds

/-!
# Common spatial energy majorants for the constructed trajectory

The initial weighted perturbation and the uniform endpoint bounds on slice
differences give common L² majorants for both spatial energy factors. These
are the spatial inputs of the weighted differentiation theorems, derived for
the constructed trajectory on its closed local interval.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis PDE.Common
open _root_.DeGregorio _root_.DeGregorio.LinearStability
open scoped Topology

namespace DeGregorio.Dynamics

open Profiles Stability

local notation "f" => interpolatedProfile exactSlopes
local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f (deriv f)
local notation "ψ" => derivativeEnergyWeight 10 f
local notation "ν" => volume.restrict (Ioo (0 : ℝ) 10)

/-- The canonical endpoint envelope is square integrable after weighting. -/
theorem memLp_endpoint_envelope_energyWeight :
    MemLp (fun x ↦ x ^ 2 * (10 - x) * √(φ x)) 2 ν := by
  apply memLp_mul_sqrt_of_integrable_weighted_sq_ae
    (((measurable_id.pow_const 2).mul (measurable_const.sub measurable_id)).aestronglyMeasurable)
    ((measurable_energyWeight (@contDiff_originCutoff 0).continuous.measurable
      (@contDiff_rightCutoff 0).continuous.measurable
      (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.measurable
      (measurable_deriv f)).aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (EvolvedSpatial.energyWeight_pos hx).le
  · change IntegrableOn (fun x ↦ (x ^ 2 * (10 - x)) ^ 2 * φ x) (Ioo 0 10)
    apply integrable_rescaled_energyWeight.congr_fun _ measurableSet_Ioo
    intro x _
    ring

/-- The derivative endpoint envelope is square integrable after weighting. -/
theorem memLp_endpoint_envelope_derivativeEnergyWeight :
    MemLp (fun x ↦ x * √(ψ x)) 2 ν := by
  have hf :=
    (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.measurable
  apply memLp_mul_sqrt_of_integrable_weighted_sq_ae measurable_id.aestronglyMeasurable
    (measurable_derivativeEnergyWeight hf).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)).le
  · exact integrable_rescaled_derivativeEnergyWeight

private theorem abs_mul_sqrt_le_of_norm_sub_le {a b M w : ℝ} (h : ‖a - b‖ ≤ M) :
    |a * √w| ≤ ‖b * √w‖ + M * √w := by
  rw [← Real.norm_eq_abs]
  calc
    _ = ‖b * √w + (a - b) * √w‖ := by congr 1; ring
    _ ≤ ‖b * √w‖ + ‖(a - b) * √w‖ := norm_add_le _ _
    _ = ‖b * √w‖ + ‖a - b‖ * √w := by
      simp only [norm_mul, Real.norm_eq_abs (√w), abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)) _

/-- Both weighted perturbation factors, `(ω - f)√φ` and `∂ₓ(ω - f)√ψ`, have
common L² majorants on the whole closed local interval. -/
theorem LocalInitialization.exists_spatial_energy_majorants
    {ε : ℝ} (p : LocalInitialization ε) :
    ∃ A₀ A₁ : ℝ → ℝ, MemLp A₀ 2 ν ∧ MemLp A₁ 2 ν ∧
      ∀ x ∈ Ioo (0 : ℝ) 10, ∀ τ ∈ Icc 0 p.duration,
        |(p.fields.vorticity x τ - f x) * √(φ x)| ≤ A₀ x ∧
        |deriv (fun y ↦ p.fields.vorticity y τ - f y) x * √(ψ x)| ≤ A₁ x := by
  obtain ⟨K, _, hb⟩ := p.exists_slice_difference_bounds
  let a : Icc (0 : ℝ) p.duration := ⟨0, le_rfl, p.trajectory.duration_pos.le⟩
  let q : ℝ → ℝ := fun x ↦ p.fields.vorticity x 0 - f x
  have hq : Measurable q :=
    ((p.trajectory.spatial_vorticity 0 a.property).continuous.sub
      (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous).measurable
  have h₀ := p.initial_domain.memLp_vorticity
    (@contDiff_originCutoff 0).continuous.measurable
    (@contDiff_rightCutoff 0).continuous.measurable
    (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.measurable hq
    (fun _ hx ↦ profileCombination_exactSlopes_neg hx)
  have h₁ := p.initial_domain.memLp_derivative
    (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.measurable
    (fun _ hx ↦ interpolatedProfile_exactSlopes_neg hx)
  refine ⟨fun x ↦ ‖q x * √(φ x)‖ + K * (x ^ 2 * (10 - x) * √(φ x)),
    fun x ↦ ‖deriv q x * √(ψ x)‖ + K * (x * √(ψ x)),
    h₀.norm.add (memLp_endpoint_envelope_energyWeight.const_mul K),
    h₁.norm.add (memLp_endpoint_envelope_derivativeEnergyWeight.const_mul K),
    fun x hx τ hτ ↦ ?_⟩
  have hfd : DifferentiableAt ℝ f x :=
    (contDiffOn_two_interpolatedProfile_exactSlopes.contDiffAt
      (Ioo_mem_nhds (by linarith [hx.1]) hx.2)).differentiableAt two_ne_zero
  have hder (σ : Icc (0 : ℝ) p.duration) :
      deriv (fun y ↦ p.fields.vorticity y σ - f y) x =
        deriv (fun y ↦ p.fields.vorticity y σ) x - deriv f x :=
    deriv_sub (((p.trajectory.spatial_vorticity σ σ.property).differentiable one_ne_zero) x) hfd
  constructor
  · have hdiff : ‖(p.fields.vorticity x τ - f x) - q x‖ ≤ K * x ^ 2 * (10 - x) := by
      simpa only [q, sub_sub_sub_cancel_right] using
        (hb ⟨τ, hτ⟩ a x (Ioo_subset_Icc_self hx)).1
    simpa only [mul_assoc] using abs_mul_sqrt_le_of_norm_sub_le (w := φ x) hdiff
  · have hdiff : ‖deriv (fun y ↦ p.fields.vorticity y τ - f y) x - deriv q x‖ ≤ K * x := by
      change ‖deriv (fun y ↦ p.fields.vorticity y (⟨τ, hτ⟩ : Icc (0 : ℝ) p.duration) - f y) x -
        deriv (fun y ↦ p.fields.vorticity y a - f y) x‖ ≤ _
      rw [hder, hder, sub_sub_sub_cancel_right]
      exact (hb ⟨τ, hτ⟩ a x (Ioo_subset_Icc_self hx)).2
    simpa only [mul_assoc] using abs_mul_sqrt_le_of_norm_sub_le (w := ψ x) hdiff

end DeGregorio.Dynamics
