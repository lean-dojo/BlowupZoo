/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Initialization.WeightedBounds
import Mathlib.Topology.Order.ProjIcc
import PDE.Analysis.MeasureTheory.Integral.WeightedSquareContinuity

/-!
# Continuity of the constructed local paper energy

Uniform endpoint bounds on differences of slices give integrable majorants
for both paper energy densities. Dominated convergence therefore propagates the
strict initial energy bound for a positive time. The proof uses only the
constructed H² trajectory and its origin cancellation.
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

private theorem sq_mul_le_of_norm_le
    {a b w : ℝ} (h : ‖a‖ ≤ b) (hw : 0 ≤ w) : a ^ 2 * w ≤ b ^ 2 * w := by
  apply mul_le_mul_of_nonneg_right _ hw
  have hb : 0 ≤ b := (norm_nonneg _).trans h
  rw [Real.norm_eq_abs] at h
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg a) hb).mpr h

/-- The canonical paper energy is continuous on the entire closed
local interval. The spatial domains and dominating bounds are derived from
the constructed trajectory. -/
theorem LocalInitialization.continuous_weightedEnergySquared
    {ε : ℝ} (p : LocalInitialization ε) :
    Continuous (fun τ : Icc (0 : ℝ) p.duration ↦
      weightedEnergySquared originCutoff rightCutoff f
        (fun x ↦ p.fields.vorticity x τ - f x)) := by
  obtain ⟨K, _, hb⟩ := p.exists_slice_difference_bounds
  let a : Icc (0 : ℝ) p.duration := ⟨0, le_rfl, p.trajectory.duration_pos.le⟩
  have hφ : ∀ x ∈ Ioo (0 : ℝ) 10, 0 ≤ φ x := fun x hx ↦ (EvolvedSpatial.energyWeight_pos hx).le
  have hψ : ∀ x ∈ Ioo (0 : ℝ) 10, 0 ≤ ψ x := fun x hx ↦
    (derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)).le
  have hE₀ : Continuous (fun τ : Icc (0 : ℝ) p.duration ↦
      ∫ x in Ioo (0 : ℝ) 10, (p.fields.vorticity x τ - f x) ^ 2 * φ x) := by
    apply continuous_setIntegral_sq_mul_of_difference_bound measurableSet_Ioo a _ _
      (fun x ↦ K ^ 2 * (x ^ 4 * (10 - x) ^ 2 * φ x))
      (fun τ ↦ (p.weightedEnergyIntegrable τ.property).vorticity)
    · intro x _
      exact (p.trajectory.continuous_vorticity.comp
        (continuous_const.prodMk continuous_id)).sub continuous_const
    · exact hφ
    · exact integrable_rescaled_energyWeight.const_mul _
    · intro τ x hx
      have ht := sq_mul_le_of_norm_le (hb τ a x (Ioo_subset_Icc_self hx)).1 (hφ x hx)
      convert ht using 1 <;> ring
  have hfd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 10) : DifferentiableAt ℝ f x :=
    (contDiffOn_two_interpolatedProfile_exactSlopes.contDiffAt
      (Ioo_mem_nhds (by linarith [hx.1]) hx.2)).differentiableAt two_ne_zero
  have hder (τ : Icc (0 : ℝ) p.duration) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 10) :
      deriv (fun y ↦ p.fields.vorticity y τ - f y) x =
        deriv (fun y ↦ p.fields.vorticity y τ) x - deriv f x :=
    deriv_sub (((p.trajectory.spatial_vorticity τ τ.property).differentiable one_ne_zero) x)
      (hfd x hx)
  have hE₁ : Continuous (fun τ : Icc (0 : ℝ) p.duration ↦
      ∫ x in Ioo (0 : ℝ) 10, deriv (fun y ↦ p.fields.vorticity y τ - f y) x ^ 2 * ψ x) := by
    apply continuous_setIntegral_sq_mul_of_difference_bound measurableSet_Ioo a _ _
      (fun x ↦ K ^ 2 * (x ^ 2 * ψ x))
      (fun τ ↦ (p.weightedEnergyIntegrable τ.property).derivative)
    · intro x hx
      simp_rw [hder _ x hx]
      exact (p.continuous_spatial_deriv.comp
        (continuous_const.prodMk continuous_id)).sub continuous_const
    · exact hψ
    · exact integrable_rescaled_derivativeEnergyWeight.const_mul _
    · intro τ x hx
      simp_rw [hder _ x hx]
      have ht := sq_mul_le_of_norm_le (hb τ a x (Ioo_subset_Icc_self hx)).2 (hψ x hx)
      convert ht using 1 <;> ring
  exact hE₀.add (continuous_const.mul hE₁)

/-- The strict small-energy bound holds on a positive interval of the same
constructed trajectory. This is local persistence from continuity, with no
assumed energy differential inequality. -/
theorem LocalInitialization.exists_initial_energy_interval
    {ε : ℝ} (p : LocalInitialization ε) :
    ∃ S : ℝ, 0 < S ∧ S ≤ p.duration ∧ ∀ τ ∈ Icc 0 S,
      weightedEnergySquared originCutoff rightCutoff f
        (fun x ↦ p.fields.vorticity x τ - f x) < ε := by
  let E : Icc (0 : ℝ) p.duration → ℝ := fun τ ↦
    weightedEnergySquared originCutoff rightCutoff f
      (fun x ↦ p.fields.vorticity x τ - f x)
  let e : ℝ → ℝ := E ∘ projIcc 0 p.duration p.trajectory.duration_pos.le
  have he : Continuous e := p.continuous_weightedEnergySquared.comp continuous_projIcc
  have he0 : e 0 < ε := by
    simpa only [e, Function.comp_apply, projIcc_of_mem p.trajectory.duration_pos.le
      ⟨le_rfl, p.trajectory.duration_pos.le⟩, E] using p.initial_energy
  have hn : e ⁻¹' Iio ε ∈ 𝓝 0 :=
    he.continuousAt.preimage_mem_nhds (Iio_mem_nhds he0)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨min p.duration (δ / 2), lt_min p.trajectory.duration_pos (half_pos hδ),
    min_le_left _ _, fun τ hτ ↦ ?_⟩
  have ht : τ ∈ Icc 0 p.duration := ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
  have hdist : dist τ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
    exact (hτ.2.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have hb := hball hdist
  change e τ < ε at hb
  simpa only [e, Function.comp_apply, projIcc_of_mem p.trajectory.duration_pos.le ht, E] using hb

end DeGregorio.Dynamics
