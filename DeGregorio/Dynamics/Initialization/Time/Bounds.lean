/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Initialization.Majorants
public import PDE.Hyperbolic.Transport.EndpointBounds

/-!
# Weighted time-vorticity domain of the constructed trajectory

In the equal-rate equation the linear origin terms cancel. The conserved
origin slope and C² velocity consequently give a quadratic bound for the
transport right-hand side. Fixed normalized support gives its linear zero
at ten. These bounds supply a common weighted L² majorant for the time
derivative of the vorticity.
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
local notation "ν" => volume.restrict (Ioo (0 : ℝ) 10)

/-- The closed-time transport values satisfy the endpoint orders
required by the singular vorticity weight, with one constant for the slab. -/
private theorem LocalInitialization.exists_transport_rhs_bound
    {ε : ℝ} (p : LocalInitialization ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Icc 0 p.duration, ∀ x ∈ Icc (0 : ℝ) 10,
      ‖(p.rate τ + deriv (fun y ↦ p.fields.velocity y τ) x) * p.fields.vorticity x τ -
        (p.rate τ * x + p.fields.velocity x τ) *
          deriv (fun y ↦ p.fields.vorticity y τ) x‖ ≤ K * x ^ 2 * (10 - x) := by
  obtain ⟨C, hC, hrem⟩ := p.origin_deriv_bound
  have hr : Continuous (fun z : ℝ × Icc (0 : ℝ) p.duration ↦ p.rate z.2) :=
    (continuousOn_iff_continuous_domRestrict.mp p.trajectory.continuous_rate).comp continuous_snd
  have hc := (p.continuous_spatial_deriv.norm.add
    ((hr.add p.continuous_velocity_deriv).norm)).add p.continuous_velocity_second_deriv.norm
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    hc.continuousOn
  let M := C + |B|
  have hM : 0 ≤ M := add_nonneg hC (abs_nonneg _)
  have hCM : C ≤ M := le_add_of_nonneg_right (abs_nonneg _)
  refine ⟨4 * M ^ 2, by positivity, fun τ hτ x hx ↦ ?_⟩
  have hcoeff (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 10) :
      ‖deriv (fun z ↦ p.fields.vorticity z τ) y‖ ≤ M ∧
      ‖p.rate τ + deriv (fun z ↦ p.fields.velocity z τ) y‖ ≤ M ∧
      ‖deriv (deriv (fun z ↦ p.fields.velocity z τ)) y‖ ≤ M := by
    have hb := hB (y, (⟨τ, hτ⟩ : Icc (0 : ℝ) p.duration)) ⟨hy, mem_univ _⟩
    change ‖‖deriv (fun z ↦ p.fields.vorticity z τ) y‖ +
      ‖p.rate τ + deriv (fun z ↦ p.fields.velocity z τ) y‖ +
      ‖deriv (deriv (fun z ↦ p.fields.velocity z τ)) y‖‖ ≤ B at hb
    have hsum := (le_abs_self _).trans (hb.trans (le_abs_self B))
    have hg := norm_nonneg (deriv (fun z ↦ p.fields.vorticity z τ) y)
    have hu := norm_nonneg (p.rate τ + deriv (fun z ↦ p.fields.velocity z τ) y)
    have huu := norm_nonneg (deriv (deriv (fun z ↦ p.fields.velocity z τ)) y)
    simp only [Real.norm_eq_abs] at hsum hg hu huu ⊢
    dsimp [M]
    exact ⟨by linarith, by linarith, by linarith⟩
  apply PDE.Hyperbolic.Transport.norm_equal_rate_transport_le_endpoint_envelope
    (a := deriv f 0) (by norm_num) hM
    (p.trajectory.spatial_vorticity τ hτ)
    ((p.spatial_velocity τ hτ).of_le (by norm_num))
    (p.trajectory.odd τ hτ).1.map_zero (p.trajectory.origin τ hτ)
    (p.eq_zero_of_ten_le hτ le_rfl)
  · rw [p.trajectory.endpoint τ hτ]
    ring
  · intro y hy
    have hb := hrem τ hτ y
    rw [abs_of_nonneg hy.1] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hCM hy.1)
  · intro y hy
    have hh := (convex_Icc (0 : ℝ) y).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (p.spatial_velocity τ hτ).differentiable_deriv_two z)
      (fun z hz ↦ (hcoeff z ⟨And.left hz, (And.right hz).trans hy.2⟩).2.2)
      (left_mem_Icc.mpr hy.1) (right_mem_Icc.mpr hy.1)
    simpa only [sub_zero, Real.norm_eq_abs, abs_of_nonneg hy.1] using hh
  · intro y hy
    exact ⟨(hcoeff y hy).1, (hcoeff y hy).2.1⟩
  · exact hx

private theorem time_deriv_eq_transport_rhs
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ} (hτ : τ ∈ Ioo 0 p.duration) (x : ℝ) :
    deriv (p.fields.vorticity x) τ =
      (p.rate τ + deriv (fun y ↦ p.fields.velocity y τ) x) * p.fields.vorticity x τ -
        (p.rate τ * x + p.fields.velocity x τ) *
          deriv (fun y ↦ p.fields.vorticity y τ) x := by
  simpa only [one_mul] using eq_sub_iff_add_eq.mpr (p.trajectory.solution.transport hτ)

/-- A common L² function dominates the weighted time vorticity throughout
the open local lifespan. It is constructed from the endpoint bounds. -/
theorem LocalInitialization.exists_time_vorticity_majorant
    {ε : ℝ} (p : LocalInitialization ε) :
    ∃ A : ℝ → ℝ, MemLp A 2 ν ∧ ∀ x ∈ Ioo (0 : ℝ) 10, ∀ τ ∈ Ioo 0 p.duration,
      |deriv (p.fields.vorticity x) τ * √(φ x)| ≤ A x := by
  obtain ⟨K, _, hK⟩ := p.exists_transport_rhs_bound
  refine ⟨fun x ↦ K * (x ^ 2 * (10 - x) * √(φ x)),
    memLp_endpoint_envelope_energyWeight.const_mul K, fun x hx τ hτ ↦ ?_⟩
  have hb := mul_le_mul_of_nonneg_right
    (hK τ (Ioo_subset_Icc_self hτ) x (Ioo_subset_Icc_self hx)) (Real.sqrt_nonneg (φ x))
  rw [← time_deriv_eq_transport_rhs p hτ x] at hb
  simpa only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg (φ x)), Real.norm_eq_abs,
    mul_assoc] using hb

/-- The time derivative of the normalized vorticity lies in the
canonical weighted L² space at every interior local time. -/
theorem LocalInitialization.memLp_time_vorticity
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ} (hτ : τ ∈ Ioo 0 p.duration) :
    MemLp (fun x ↦ deriv (p.fields.vorticity x) τ * √(φ x)) 2 ν := by
  obtain ⟨A, hA, hb⟩ := p.exists_time_vorticity_majorant
  have hc : Continuous (fun x ↦ deriv (p.fields.vorticity x) τ) := by
    have hc := (p.trajectory.continuous_transport_rhs
      p.continuous_spatial_deriv p.continuous_velocity_deriv).comp
        (continuous_id.prodMk (continuous_const
          (y := (⟨τ, Ioo_subset_Icc_self hτ⟩ : Icc (0 : ℝ) p.duration))))
    exact hc.congr fun x ↦ (time_deriv_eq_transport_rhs p hτ x).symm
  have hφ : Measurable φ := measurable_energyWeight
    (@contDiff_originCutoff 0).continuous.measurable
    (@contDiff_rightCutoff 0).continuous.measurable
    (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.measurable
    (measurable_deriv f)
  apply hA.of_le (hc.measurable.mul hφ.sqrt).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (hb x hx τ hτ).trans (le_abs_self _)

end DeGregorio.Dynamics
