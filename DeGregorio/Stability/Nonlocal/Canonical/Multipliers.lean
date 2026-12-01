/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.EnergyWeights.Profile
public import Mathlib.Topology.Order.ExtendFrom

/-!
# Bounded interaction multipliers of the canonical profile

The origin multiplier cancels the fourth-order pole of the weight, and the
right multiplier cancels its second-order pole. Each multiplier tends to zero
at both ends: its own endpoint is handled by the certified weight trace, and
the opposite endpoint by the cutoff. Compactness then supplies the two finite
bounds required by the nonlocal domain certificate.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace DeGregorio.Stability.Nonlocal.Canonical

open Profiles _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "m₀" => (fun x : ℝ ↦ (x ^ 3 * deriv f₀ x * originCutoff x) ^ 2 * φ x)
local notation "m₁" =>
  (fun x : ℝ ↦ ((x - 10) ^ 2 * deriv f₀ x * rightCutoff x) ^ 2 * φ x)

/-- First profile jets are continuous on the open positive support. -/
theorem continuousOn_profile_deriv :
    ContinuousOn (deriv f₀) (Ioo 0 10) :=
  (contDiffOn_two_interpolatedProfile_exactSlopes.continuousOn_deriv_of_isOpen
    isOpen_Ioo (by norm_num)).mono (fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩)

/-- The right limit uses the last polynomial, without differentiating the zero extension. -/
theorem tendsto_profile_deriv_left :
    Tendsto (deriv f₀) (𝓝[<] 10) (𝓝 (exactSlopes (Fin.last 8000))) := by
  have ht : Tendsto (lastProfilePolynomial exactSlopes).derivative.eval (𝓝[<] 10)
      (𝓝 (exactSlopes (Fin.last 8000))) := by
    simpa only [lastProfilePolynomial_derivative_eval_ten] using
      ((lastProfilePolynomial exactSlopes).derivative.continuous.tendsto 10).mono_left
        nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [(mem_nhdsLT_iff_exists_Ioo_subset).mpr
    ⟨7999 / 800, by norm_num, subset_rfl⟩] with x hx
  exact (deriv_interpolatedProfile_eq_lastPolynomial exactSlopes hx).symm

/-- The origin multiplier is continuous through every interior spline knot. -/
theorem continuousOn_originMultiplier : ContinuousOn m₀ (Ioo 0 10) :=
  (((continuousOn_id.pow 3).mul continuousOn_profile_deriv).mul
    (contDiff_originCutoff (n := 1)).continuous.continuousOn).pow 2 |>.mul
      (fun _ hx ↦ (hasDerivAt_energyWeight_exactSlopes hx).continuousAt.continuousWithinAt)

/-- The endpoint multiplier is continuous through every interior spline knot. -/
theorem continuousOn_endpointMultiplier : ContinuousOn m₁ (Ioo 0 10) :=
  ((((continuousOn_id.sub continuousOn_const).pow 2).mul continuousOn_profile_deriv).mul
    (contDiff_rightCutoff (n := 1)).continuous.continuousOn).pow 2 |>.mul
      (fun _ hx ↦ (hasDerivAt_energyWeight_exactSlopes hx).continuousAt.continuousWithinAt)

/-- Two powers of the coordinate remain after canceling the origin weight pole. -/
theorem tendsto_originMultiplier_origin : Tendsto m₀ (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hf : ContinuousAt (deriv f₀) 0 :=
    (contDiffOn_two_interpolatedProfile_exactSlopes.continuousOn_deriv_of_isOpen
      isOpen_Ioo (by norm_num)).continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))
  have ho : Tendsto originCutoff (𝓝[>] 0) (𝓝 (originCutoff 0)) :=
    ((contDiff_originCutoff (n := 1)).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht := (((hid.mul (hf.tendsto.mono_left nhdsWithin_le_nhds)).mul ho).pow 2).mul
    tendsto_pow_four_mul_energyWeight_exactSlopes_origin
  simp only [zero_mul, zero_pow (by decide : 2 ≠ 0)] at ht
  apply ht.congr'
  exact Eventually.of_forall fun _ ↦ by dsimp only; cas

/-- The origin cutoff vanishes on a whole left neighborhood of ten. -/
theorem tendsto_originMultiplier_left : Tendsto m₀ (𝓝[<] 10) (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [(mem_nhdsLT_iff_exists_Ioo_subset).mpr
    ⟨6, by norm_num, subset_rfl⟩] with x hx
  simp only [originCutoff_eq_zero hx.1.le, mul_zero, zero_pow (by decide : 2 ≠ 0),
    zero_mul]

/-- The right cutoff vanishes on a whole right neighborhood of zero. -/
theorem tendsto_endpointMultiplier_origin : Tendsto m₁ (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [(mem_nhdsGT_iff_exists_Ioo_subset).mpr
    ⟨4, by norm_num, subset_rfl⟩] with x hx
  simp only [rightCutoff_eq_zero hx.2.le, mul_zero, zero_pow (by decide : 2 ≠ 0),
    zero_mul]

/-- Two endpoint factors remain after canceling the right weight pole. -/
theorem tendsto_endpointMultiplier_left : Tendsto m₁ (𝓝[<] 10) (𝓝 0) := by
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 10) (𝓝 10) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hr : Tendsto rightCutoff (𝓝[<] 10) (𝓝 (rightCutoff 10)) :=
    ((contDiff_rightCutoff (n := 1)).continuous.tendsto 10).mono_left nhdsWithin_le_nhds
  have ht := ((((hid.sub_const 10).mul tendsto_profile_deriv_left).mul hr).pow 2).mul
    tendsto_sq_mul_energyWeight_exactSlopes_left
  simp only [sub_self, zero_mul, zero_pow (by decide : 2 ≠ 0)] at ht
  apply ht.congr'
  exact Eventually.of_forall fun _ ↦ by dsimp only; cas

/-- The canonical origin multiplier has a finite bound with no coefficient hypothesis. -/
theorem exists_originMultiplier_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ioo 0 10, m₀ x ≤ C := by
  have hc := continuousOn_originMultiplier
  have he := continuousOn_Icc_extendFrom_Ioo hc
    tendsto_originMultiplier_origin tendsto_originMultiplier_left
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn he
  refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have hb := hC x ⟨hx.1.le, hx.2.le⟩
  rw [extendFrom_extends hc x hx, Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans (hb.trans (le_max_left _ _))

/-- The canonical right multiplier has a finite bound with no coefficient hypothesis. -/
theorem exists_endpointMultiplier_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ioo 0 10, m₁ x ≤ C := by
  have hc := continuousOn_endpointMultiplier
  have he := continuousOn_Icc_extendFrom_Ioo hc
    tendsto_endpointMultiplier_origin tendsto_endpointMultiplier_left
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn he
  refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have hb := hC x ⟨hx.1.le, hx.2.le⟩
  rw [extendFrom_extends hc x hx, Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans (hb.trans (le_max_left _ _))

end DeGregorio.Stability.Nonlocal.Canonical
