/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Initialization.Time.Production
public import PDE.Analysis.Fourier.HilbertTransform.OriginRemainder

/-!
# Origin cancellation for the time velocity

The mixed transport derivative vanishes linearly at the origin. Oddness and
fixed support extend that bound to the real line. The coordinate quotient is
therefore Lipschitz, and its Hilbert transform bounds the origin remainder of
the gradient of the time velocity.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open _root_.DeGregorio
open scoped NNReal Topology

namespace DeGregorio.Dynamics

/-- The mixed derivative has a linear origin bound on the whole real line,
with one constant throughout the open local slab. -/
theorem LocalInitialization.exists_spatial_deriv_time_origin_bound
    {ε : ℝ} (p : LocalInitialization ε) :
    ∃ K : ℝ≥0, ∀ τ ∈ Ioo 0 p.duration, ∀ x,
      ‖deriv (fun y ↦ deriv (p.fields.vorticity y) τ) x‖ ≤ K * |x| := by
  obtain ⟨K, hK, hb⟩ := p.exists_derivative_transport_rhs_bound
  refine ⟨⟨K, hK⟩, fun τ hτ x ↦ ?_⟩
  change ‖deriv (fun y ↦ deriv (p.fields.vorticity y) τ) x‖ ≤ K * |x|
  have hpos (y : ℝ) (hy : 0 ≤ y) :
      ‖deriv (fun z ↦ deriv (p.fields.vorticity z) τ) y‖ ≤ K * y := by
    by_cases hy10 : y ≤ 10
    · rw [(p.hasDerivAt_spatial_deriv_time y hτ).deriv]
      exact hb τ (Ioo_subset_Icc_self hτ) y ⟨hy, hy10⟩
    · have he : (fun z ↦ deriv (p.fields.vorticity z) τ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (lt_of_not_ge hy10)] with z hz
        exact p.time_vorticity_eq_zero_of_ten_le hτ hz.le
      rw [he.deriv_eq, deriv_const, norm_zero]
      exact mul_nonneg hK hy
  rcases le_total 0 x with hx | hx
  · simpa only [abs_of_nonneg hx] using hpos x hx
  · have he := even_deriv_of_odd (p.odd_time_vorticity hτ) x
    rw [← he, abs_of_nonpos hx]
    exact hpos (-x) (neg_nonneg.mpr hx)

/-- The time velocity gradient has a uniformly linear origin remainder.
The proof uses the quotient identity, without assuming a second spatial
derivative of the time vorticity. -/
theorem LocalInitialization.exists_time_velocity_origin_bound
    {ε : ℝ} (p : LocalInitialization ε) :
    ∃ K ≥ 0, ∀ τ ∈ Ioo 0 p.duration, ∀ x ∈ Icc (0 : ℝ) 10,
      ‖deriv (fun y ↦ deriv (p.fields.velocity y) τ) x -
        deriv (fun y ↦ deriv (p.fields.velocity y) τ) 0‖ ≤ K * x := by
  obtain ⟨K, hb⟩ := p.exists_spatial_deriv_time_origin_bound
  refine ⟨(4 + 8 * (10 : ℝ) ^ 2) * K / Real.pi, by positivity,
    fun τ hτ x hx ↦ ?_⟩
  rw [p.deriv_time_velocity_eq_hilbertPV hτ x,
    p.deriv_time_velocity_eq_hilbertPV hτ 0, Real.norm_eq_abs]
  simpa only [abs_of_nonneg hx.1] using
    abs_hilbertPV_sub_zero_le_of_deriv_le_mul_abs (x := x)
      (p.contDiff_one_time_vorticity hτ)
      (p.odd_time_vorticity hτ).map_zero (hb τ hτ)
      (fun _ hy ↦ p.time_vorticity_eq_zero_of_le_abs hτ hy)
      (by simpa only [abs_of_nonneg hx.1] using hx.2)

end DeGregorio.Dynamics
