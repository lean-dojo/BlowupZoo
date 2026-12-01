/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Initialization.Time.Bounds
public import PDE.Analysis.Calculus.MixedDerivative
public import DeGregorio.Dynamics.LocalTrajectory.DerivativeBounds

/-!
# Differentiated time domains of the constructed local trajectory

The propagated C² spatial slices differentiate the transport value.
Its derivative is jointly continuous through the time endpoints, so the
integrated transport equation gives the mixed derivative. Equal rates
cancel the terms containing the first spatial derivative. The remaining terms
vanish linearly at the origin and give one canonical weighted L² majorant.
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

/-- The spatial derivative of the transport value is continuous
on the entire closed local slab. -/
theorem LocalInitialization.continuous_derivative_transport_rhs
    {ε : ℝ} (p : LocalInitialization ε) :
    Continuous (fun z : ℝ × Icc (0 : ℝ) p.duration ↦
      p.fields.vorticity z.1 z.2 *
          deriv (deriv (fun y ↦ p.fields.velocity y z.2)) z.1 -
        (p.rate z.2 * z.1 + p.fields.velocity z.1 z.2) *
          deriv (deriv (fun y ↦ p.fields.vorticity y z.2)) z.1) := by
  have hr : Continuous (fun z : ℝ × Icc (0 : ℝ) p.duration ↦ p.rate z.2) :=
    (continuousOn_iff_continuous_domRestrict.mp p.trajectory.continuous_rate).comp continuous_snd
  exact (p.trajectory.continuous_vorticity.mul p.continuous_velocity_second_deriv).sub
    (((hr.mul continuous_fst).add p.trajectory.continuous_velocity).mul
      p.continuous_spatial_second_deriv)

/-- The first spatial derivative satisfies its time equation on the closed
interval, with one-sided time derivatives at both endpoints. -/
private theorem LocalInitialization.hasDerivWithinAt_time_spatial_deriv
    {ε : ℝ} (p : LocalInitialization ε) (x : ℝ) {τ : ℝ}
    (hτ : τ ∈ Icc 0 p.duration) :
    HasDerivWithinAt (fun s ↦ deriv (fun y ↦ p.fields.vorticity y s) x)
      (p.fields.vorticity x τ * deriv (deriv (fun y ↦ p.fields.velocity y τ)) x -
        (p.rate τ * x + p.fields.velocity x τ) *
          deriv (deriv (fun y ↦ p.fields.vorticity y τ)) x) (Icc 0 p.duration) τ := by
  apply PDE.Analysis.hasDerivWithinAt_spatial_deriv_of_continuous_transport
    p.trajectory.duration_pos
    p.trajectory.continuous_vorticity
    (p.trajectory.continuous_transport_rhs
      p.continuous_spatial_deriv p.continuous_velocity_deriv)
    p.continuous_derivative_transport_rhs
    (fun t ht ↦ (p.spatial_vorticity_two t ht).differentiable two_ne_zero)
    (fun x t ht ↦ PDE.Analysis.hasDerivAt_transport_rhs
      (p.spatial_vorticity_two t ht) (p.spatial_velocity t ht) (p.rate t) x) _ x hτ
  intro y t ht
  have heq := eq_sub_iff_add_eq.mpr (p.trajectory.solution.transport (x := y) ht)
  have hd := (p.trajectory.solution.regularity.vorticity_time_differentiableAt
    (x := y) ht).hasDerivAt
  simpa only [one_mul, heq] using hd

/-- The interior mixed derivative is an ordinary derivative of the same
constructed field; no strong time regularity is an input. -/
theorem LocalInitialization.hasDerivAt_time_spatial_deriv
    {ε : ℝ} (p : LocalInitialization ε) (x : ℝ) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) :
    HasDerivAt (fun s ↦ deriv (fun y ↦ p.fields.vorticity y s) x)
      (p.fields.vorticity x τ * deriv (deriv (fun y ↦ p.fields.velocity y τ)) x -
        (p.rate τ * x + p.fields.velocity x τ) *
          deriv (deriv (fun y ↦ p.fields.vorticity y τ)) x) τ :=
  (p.hasDerivWithinAt_time_spatial_deriv x (Ioo_subset_Icc_self hτ)).hasDerivAt
    (Icc_mem_nhds hτ.1 hτ.2)

/-- Spatial differentiation of the time derivative gives the same
transport value as temporal differentiation of the first spatial derivative. -/
theorem LocalInitialization.hasDerivAt_spatial_deriv_time
    {ε : ℝ} (p : LocalInitialization ε) (x : ℝ) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) :
    HasDerivAt (fun y ↦ deriv (p.fields.vorticity y) τ)
      (p.fields.vorticity x τ * deriv (deriv (fun y ↦ p.fields.velocity y τ)) x -
        (p.rate τ * x + p.fields.velocity x τ) *
          deriv (deriv (fun y ↦ p.fields.vorticity y τ)) x) x := by
  have heq : (fun y ↦ deriv (p.fields.vorticity y) τ) = fun y ↦
      (p.rate τ + deriv (fun z ↦ p.fields.velocity z τ) y) * p.fields.vorticity y τ -
        (p.rate τ * y + p.fields.velocity y τ) *
          deriv (fun z ↦ p.fields.vorticity z τ) y := by
    funext y
    simpa only [one_mul] using eq_sub_iff_add_eq.mpr
      (p.trajectory.solution.transport (x := y) hτ)
  rw [heq]
  exact PDE.Analysis.hasDerivAt_transport_rhs (p.spatial_vorticity_two τ (Ioo_subset_Icc_self hτ))
    (p.spatial_velocity τ (Ioo_subset_Icc_self hτ)) (p.rate τ) x

/-- One constant bounds the differentiated transport value by `K x` at
every closed local time. It is derived from the continuous C² traces. -/
theorem LocalInitialization.exists_derivative_transport_rhs_bound
    {ε : ℝ} (p : LocalInitialization ε) :
    ∃ K ≥ 0, ∀ τ ∈ Icc 0 p.duration, ∀ x ∈ Icc (0 : ℝ) 10,
      ‖p.fields.vorticity x τ * deriv (deriv (fun y ↦ p.fields.velocity y τ)) x -
        (p.rate τ * x + p.fields.velocity x τ) *
          deriv (deriv (fun y ↦ p.fields.vorticity y τ)) x‖ ≤ K * x := by
  obtain ⟨K, hK, hb⟩ := exists_uniform_derivative_transport_bound
    (g := fun x (t : Icc (0 : ℝ) p.duration) ↦ p.fields.vorticity x t)
    (u := fun x (t : Icc (0 : ℝ) p.duration) ↦ p.fields.velocity x t)
    (c := fun t : Icc (0 : ℝ) p.duration ↦ p.rate t) 10
    (fun t ↦ (p.spatial_vorticity_two t t.property).differentiable two_ne_zero)
    (fun t ↦ (p.spatial_velocity t t.property).differentiable two_ne_zero)
    (fun t ↦ (p.trajectory.odd t t.property).1.map_zero)
    (fun t ↦ p.trajectory.origin t t.property)
    (continuousOn_iff_continuous_domRestrict.mp p.trajectory.continuous_rate)
    p.continuous_spatial_deriv p.continuous_spatial_second_deriv
    p.continuous_velocity_deriv p.continuous_velocity_second_deriv
  exact ⟨K, hK, fun τ hτ x hx ↦ hb ⟨τ, hτ⟩ x hx⟩

/-- Both mixed derivatives have a common canonical weighted L² majorant
throughout the open local interval. -/
theorem LocalInitialization.exists_mixed_derivative_majorant
    {ε : ℝ} (p : LocalInitialization ε) :
    ∃ A : ℝ → ℝ, MemLp A 2 ν ∧ ∀ x ∈ Ioo (0 : ℝ) 10, ∀ τ ∈ Ioo 0 p.duration,
      |deriv (fun s ↦ deriv (fun y ↦ p.fields.vorticity y s) x) τ * √(ψ x)| ≤ A x ∧
        |deriv (fun y ↦ deriv (p.fields.vorticity y) τ) x * √(ψ x)| ≤ A x := by
  obtain ⟨K, _, hK⟩ := p.exists_derivative_transport_rhs_bound
  refine ⟨fun x ↦ K * (x * √(ψ x)),
    memLp_endpoint_envelope_derivativeEnergyWeight.const_mul K, fun x hx τ hτ ↦ ?_⟩
  have hb := mul_le_mul_of_nonneg_right
    (hK τ (Ioo_subset_Icc_self hτ) x (Ioo_subset_Icc_self hx)) (Real.sqrt_nonneg (ψ x))
  rw [(p.hasDerivAt_time_spatial_deriv x hτ).deriv,
    (p.hasDerivAt_spatial_deriv_time x hτ).deriv]
  have hbound : |(p.fields.vorticity x τ *
        deriv (deriv (fun y ↦ p.fields.velocity y τ)) x -
      (p.rate τ * x + p.fields.velocity x τ) *
        deriv (deriv (fun y ↦ p.fields.vorticity y τ)) x) * √(ψ x)| ≤ K * (x * √(ψ x)) := by
    simpa only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg (ψ x)), Real.norm_eq_abs,
      mul_assoc] using hb
  exact ⟨hbound, hbound⟩

end DeGregorio.Dynamics
