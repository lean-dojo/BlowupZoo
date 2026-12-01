/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Initialization.Basic
import PDE.Analysis.MeasureTheory.Integral.EndpointTraces

/-!
# Uniform endpoint bounds for differences of constructed slices

The propagated linear derivative remainder gives a quadratic vorticity
difference at the origin. Fixed support gives a linear zero at the right
endpoint. These estimates hold uniformly for every pair of closed local
times and supply common majorants for the singular paper weights.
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

/-- Differences of any two local slices satisfy one common quadratic
origin and linear endpoint bound. Their first derivative differences vanish
linearly at the origin. All constants come from the constructed trajectory. -/
theorem LocalInitialization.exists_slice_difference_bounds
    {ε : ℝ} (p : LocalInitialization ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (τ σ : Icc (0 : ℝ) p.duration), ∀ x ∈ Icc (0 : ℝ) 10,
      ‖p.fields.vorticity x τ - p.fields.vorticity x σ‖ ≤ K * x ^ 2 * (10 - x) ∧
      ‖deriv (fun y ↦ p.fields.vorticity y τ) x -
        deriv (fun y ↦ p.fields.vorticity y σ) x‖ ≤ K * x := by
  obtain ⟨C, hC, hbound⟩ := p.origin_deriv_bound
  refine ⟨20 * C, by positivity, fun τ σ x hx ↦ ?_⟩
  let q : ℝ → ℝ := fun y ↦ p.fields.vorticity y τ - p.fields.vorticity y σ
  have hqd (y : ℝ) : HasDerivAt q
      (deriv (fun z ↦ p.fields.vorticity z τ) y -
        deriv (fun z ↦ p.fields.vorticity z σ) y) y :=
    (((p.trajectory.spatial_vorticity τ τ.property).differentiable one_ne_zero) y).hasDerivAt.sub
      (((p.trajectory.spatial_vorticity σ σ.property).differentiable one_ne_zero) y).hasDerivAt
  have hq0 : q 0 = 0 := by
    simp only [q, (p.trajectory.odd τ τ.property).1.map_zero,
      (p.trajectory.odd σ σ.property).1.map_zero, sub_self]
  have hq10 : q 10 = 0 := by
    simp only [q, p.eq_zero_of_ten_le τ.property le_rfl,
      p.eq_zero_of_ten_le σ.property le_rfl, sub_self]
  have hqb (y : ℝ) (hy : 0 ≤ y) : ‖deriv q y‖ ≤ (2 * C) * y := by
    rw [(hqd y).deriv]
    have hid : deriv (fun z ↦ p.fields.vorticity z τ) y -
        deriv (fun z ↦ p.fields.vorticity z σ) y =
      (deriv (fun z ↦ p.fields.vorticity z τ) y - deriv f 0) -
        (deriv (fun z ↦ p.fields.vorticity z σ) y - deriv f 0) := by ring
    rw [hid]
    calc
      _ ≤ ‖deriv (fun z ↦ p.fields.vorticity z τ) y - deriv f 0‖ +
          ‖deriv (fun z ↦ p.fields.vorticity z σ) y - deriv f 0‖ := norm_sub_le _ _
      _ ≤ C * |y| + C * |y| :=
        add_le_add (hbound τ τ.property y) (hbound σ σ.property y)
      _ = (2 * C) * y := by rw [abs_of_nonneg hy]; ring
  have hleft : ‖q x‖ ≤ (2 * C) * x ^ 2 := by
    have hb := (convex_Icc (0 : ℝ) x).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ (hqd y).differentiableAt)
      (fun y hy ↦ (hqb y (And.left hy)).trans
        (mul_le_mul_of_nonneg_left (And.right hy) (by positivity)))
      (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1)
    simpa only [hq0, sub_zero, Real.norm_eq_abs, abs_of_nonneg hx.1, sq, mul_assoc] using hb
  have hright : ‖q x‖ ≤ (20 * C) * (10 - x) := by
    have hb := (convex_Icc x (10 : ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ (hqd y).differentiableAt)
      (fun y hy ↦ (hqb y (hx.1.trans (And.left hy))).trans
        (mul_le_mul_of_nonneg_left (And.right hy) (by positivity)))
      (left_mem_Icc.mpr hx.2) (right_mem_Icc.mpr hx.2)
    simp only [hq10, zero_sub, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hx.2)] at hb
    convert hb using 1
    ring
  constructor
  · change ‖q x‖ ≤ _
    by_cases hsmall : x ≤ 5
    · have hc : 2 * C ≤ (20 * C) * (10 - x) := by nlinarith
      calc
        _ ≤ (2 * C) * x ^ 2 := hleft
        _ ≤ ((20 * C) * (10 - x)) * x ^ 2 :=
          mul_le_mul_of_nonneg_right hc (sq_nonneg _)
        _ = (20 * C) * x ^ 2 * (10 - x) := by ring
    · have hx2 : 1 ≤ x ^ 2 := by nlinarith
      calc
        _ ≤ (20 * C) * (10 - x) := hright
        _ ≤ (20 * C) * x ^ 2 * (10 - x) := by
          apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hx.2)
          exact le_mul_of_one_le_right (by positivity) hx2
  · rw [← (hqd x).deriv]
    exact (hqb x hx.1).trans
      (mul_le_mul_of_nonneg_right (by linarith : 2 * C ≤ 20 * C) hx.1)

/-- Removing the singular orders at both endpoints leaves an
integrable canonical vorticity weight. -/
theorem integrable_rescaled_energyWeight :
    IntegrableOn (fun x ↦ x ^ 4 * (10 - x) ^ 2 * φ x) (Ioo 0 10) := by
  have hφ : ContinuousOn φ (Ioo 0 10) :=
    fun _ hx ↦ (hasDerivAt_energyWeight_exactSlopes hx).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun x : ℝ ↦ x ^ 4 * (10 - x) ^ 2 * φ x) (Ioo 0 10) :=
    ((continuousOn_id.pow 4).mul ((continuousOn_const.sub continuousOn_id).pow 2)).mul hφ
  have hleft := tendsto_pow_four_mul_energyWeight_exactSlopes_origin.mul
    ((((tendsto_id : Tendsto (fun x : ℝ ↦ x) (𝓝 0) (𝓝 0)).const_sub 10).pow 2).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))
  have hright := (((tendsto_id : Tendsto (fun x : ℝ ↦ x) (𝓝 10) (𝓝 10)).pow 4).mono_left
    (nhdsWithin_le_nhds (s := Iio 10))).mul tendsto_sq_mul_energyWeight_exactSlopes_left
  apply integrableOn_Ioo_of_finite_traces hc
  · convert hleft using 1
    funext x
    simp only [id_eq]
    ring
  · simpa only [id_eq, mul_assoc] using hright

/-- The origin factor `x²` removes the only singularity of the canonical
derivative weight; its right endpoint trace is finite. -/
theorem integrable_rescaled_derivativeEnergyWeight :
    IntegrableOn (fun x ↦ x ^ 2 * ψ x) (Ioo 0 10) := by
  have hf : ContDiffOn ℝ 2 f (Ioo (-10) 10) :=
    contDiffOn_two_interpolatedProfile_exactSlopes
  have hψ : ContinuousOn ψ (Ioo 0 10) :=
    continuousOn_derivativeEnergyWeight
      (hf.continuousOn.mono fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩)
      (fun _ hx ↦ (interpolatedProfile_exactSlopes_neg hx).ne)
  have hright := (((tendsto_id : Tendsto (fun x : ℝ ↦ x) (𝓝 10) (𝓝 10)).pow 2).mono_left
    (nhdsWithin_le_nhds (s := Iio 10))).mul tendsto_derivativeEnergyWeight_exactSlopes_left
  exact integrableOn_Ioo_of_finite_traces ((continuousOn_id.pow 2).mul hψ)
    tendsto_sq_mul_derivativeEnergyWeight_exactSlopes_origin hright

end DeGregorio.Dynamics
