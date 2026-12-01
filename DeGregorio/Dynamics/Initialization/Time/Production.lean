/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Initialization.Time.Velocity
public import PDE.Analysis.Fourier.HilbertTransform.Parametric.Derivative
public import DeGregorio.LinearStability.Evolution.TimeEnergy

/-!
# Differentiated time production of the initializer

Continuous mixed derivative traces give a common Lipschitz bound for the time
vorticity. The regularized Hilbert kernel then differentiates the velocity
gradient in time. Differentiating the transport equation with these
derivatives yields its second time production.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open _root_.DeGregorio
open scoped NNReal Topology

namespace DeGregorio.Dynamics

/-- The time vorticities share one spatial Lipschitz constant.
The constant is obtained from the continuous mixed derivative on the
fixed compact slab, rather than supplied as an assumption. -/
theorem LocalInitialization.exists_lipschitzWith_time_vorticity
    {ε : ℝ} (p : LocalInitialization ε) :
    ∃ K : ℝ≥0, ∀ τ ∈ Ioo 0 p.duration,
      LipschitzWith K (fun x ↦ deriv (p.fields.vorticity x) τ) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Icc (-10 : ℝ) 10 ×ˢ univ) p.continuous_derivative_transport_rhs.continuousOn
  refine ⟨⟨|B|, abs_nonneg _⟩, fun τ hτ ↦ ?_⟩
  apply lipschitzWith_of_nnNorm_deriv_le
    (p.contDiff_one_time_vorticity hτ).differentiable_one
  intro x
  change ‖deriv (fun y ↦ deriv (p.fields.vorticity y) τ) x‖ ≤ |B|
  by_cases hx : x ∈ Icc (-10 : ℝ) 10
  · rw [(p.hasDerivAt_spatial_deriv_time x hτ).deriv]
    exact (hB (x, (⟨τ, Ioo_subset_Icc_self hτ⟩ : Icc (0 : ℝ) p.duration))
      ⟨hx, mem_univ _⟩).trans (le_abs_self B)
  · have hs : tsupport (fun y ↦ deriv (p.fields.vorticity y) τ) ⊆ Icc (-10 : ℝ) 10 := by
      apply closure_minimal _ isClosed_Icc
      intro y hy
      by_contra hn
      exact hy (p.time_vorticity_eq_zero_of_not_mem_Icc hτ hn)
    rw [deriv_of_notMem_tsupport (fun h ↦ hx (hs h)), norm_zero]
    exact abs_nonneg _

/-- Time differentiation of the velocity gradient gives the
spatial derivative of the time velocity. -/
theorem LocalInitialization.hasDerivAt_time_velocity_deriv
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) (x : ℝ) :
    HasDerivAt (fun t ↦ deriv (fun y ↦ p.fields.velocity y t) x)
      (deriv (fun y ↦ deriv (p.fields.velocity y) τ) x) τ := by
  obtain ⟨K, hK⟩ := p.exists_lipschitzWith_time_vorticity
  obtain ⟨B, _, hB⟩ := p.exists_time_vorticity_bound
  have hd := hasDerivAt_hilbertPV_of_uniform_time_bounds
    (f := fun t y ↦ p.fields.vorticity y t)
    (q := fun t y ↦ deriv (p.fields.vorticity y) t)
    (K := K) (B := B) (L := 10)
    (Ioo_mem_nhds hτ.1 hτ.2) (by norm_num)
    (fun t ht ↦ p.trajectory.spatial_vorticity t (Ioo_subset_Icc_self ht))
    (fun _ ht ↦ p.hasCompactSupport_vorticity (Ioo_subset_Icc_self ht))
    hK hB (fun _ ht _ hy ↦ p.time_vorticity_eq_zero_of_le_abs ht hy)
    (fun y t ht ↦ (p.trajectory.solution.regularity.vorticity_time_differentiableAt
      (x := y) ht).hasDerivAt) x
  rw [p.deriv_time_velocity_eq_hilbertPV hτ x]
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with t ht
  rw [p.velocity_eq_hilbertPVVelocity ht]
  exact (hasDerivAt_hilbertPVVelocity_of_contDiff_one_compactSupport
    (p.trajectory.spatial_vorticity t (Ioo_subset_Icc_self ht))
    (p.hasCompactSupport_vorticity (Ioo_subset_Icc_self ht)) x).deriv

/-- The endpoint normalization has its time derivative. -/
theorem LocalInitialization.hasDerivAt_rate
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) :
    HasDerivAt p.rate (-deriv (p.fields.velocity 10) τ / 10) τ := by
  apply hasDerivAt_boundary_normalization (p.hasDerivAt_time_velocity hτ 10).differentiableAt
  filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with t ht
  exact p.trajectory.endpoint t (Ioo_subset_Icc_self ht)

/-- The time vorticity differentiates to the linearized production
of the same fields and rates. All mixed and temporal derivatives used
here have been derived from the constructed local trajectory. -/
theorem LocalInitialization.hasDerivAt_time_vorticity
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) (x : ℝ) :
    HasDerivAt (fun t ↦ deriv (p.fields.vorticity x) t)
      (timeTransportProduction 1 p.fields p.rate p.rate x τ) τ := by
  have hg := (p.trajectory.solution.regularity.vorticity_time_differentiableAt
    (x := x) hτ).hasDerivAt
  have hu := (p.hasDerivAt_time_velocity hτ x).differentiableAt.hasDerivAt
  have hr := (p.hasDerivAt_rate hτ).differentiableAt.hasDerivAt
  have hgx := (p.hasDerivAt_time_spatial_deriv x hτ).congr_deriv
    (p.hasDerivAt_spatial_deriv_time x hτ).deriv.symm
  have hux := p.hasDerivAt_time_velocity_deriv hτ x
  have hp := ((hr.fun_add hux).fun_mul hg).fun_sub
    (((hr.mul_const x).fun_add hu).fun_mul hgx)
  have he := hp.congr_of_eventuallyEq (show
      (fun t ↦ deriv (p.fields.vorticity x) t) =ᶠ[𝓝 τ] fun t ↦
        (p.rate t + deriv (fun y ↦ p.fields.velocity y t) x) * p.fields.vorticity x t -
          (p.rate t * x + p.fields.velocity x t) *
            deriv (fun y ↦ p.fields.vorticity y t) x from by
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with t ht
    simpa only [one_mul] using eq_sub_of_add_eq
      (p.trajectory.solution.transport (x := x) ht))
  apply he.congr_deriv
  simp only [timeTransportProduction, linearizedTransport, timeDifferentiatedFields, one_mul]
  ring

end DeGregorio.Dynamics
