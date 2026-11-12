/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.HistoryDict
import BoussinesqBlowup.Layer.Regularity.KinematicsLip
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.StageStep.StepRecords.LayerRecords.Kinematics
import CAS.CEGA

/-!
# The half region and the history of a partial run

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `stepFacts_suppliers_aux_level_geom`: If `|⟨v, u⟩| ≤ K ⟨v^⊥, u⟩` with positive cross component,
  then `⟨v^⊥, u⟩ ≥ ‖v‖ ‖u‖ / sqrt (1 + K^2)`.
* `stepFacts_suppliers_aux_perp_facts`: The perpendicular is linear and preserves norms.
* `stepFacts_suppliers_aux_quot`: A perturbation bound for a quotient `N / D` with denominators at
  least `ℓ`.
* `stepFacts_suppliers_aux_tan`: For `0 < x ≤ 1/100`, `x / tan x ≥ 3/4`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- If `|⟨v, u⟩| ≤ K ⟨v^⊥, u⟩` with positive cross component, then
`⟨v^⊥, u⟩ ≥ ‖v‖ ‖u‖ / sqrt (1 + K^2)`. -/
theorem stepFacts_suppliers_aux_level_geom (v u : R2) (K : ℝ) (hpos : 0 < inner ℝ (perp v) u)
    (hb : |inner ℝ v u| ≤ K * inner ℝ (perp v) u) :
    ‖v‖ * ‖u‖ / Real.sqrt (1 + K ^ 2) ≤ inner ℝ (perp v) u := by
  set a := inner ℝ v u with ha
  set b := inner ℝ (perp v) u with hb'
  have hid : a ^ 2 + b ^ 2 = ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
    have h1 : a = v 0 * u 0 + v 1 * u 1 := by
      rw [ha]; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
    have h2 : b = -(v 1) * u 0 + v 0 * u 1 := by
      rw [hb']
      simp [perp, e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      ring
    have hv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.norm_eq_abs,
          Real.norm_eq_abs,
        sq_abs, sq_abs]
    have hu : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.norm_eq_abs,
          Real.norm_eq_abs,
        sq_abs, sq_abs]
    rw [h1, h2, hv, hu]; ring
  have hsq : 0 < Real.sqrt (1 + K ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_iff₀ hsq]
  have hab : a ^ 2 ≤ K ^ 2 * b ^ 2 := by
    have := abs_le.1 hb
    nlinarith [abs_nonneg a, sq_abs a]
  have h3 : ‖v‖ ^ 2 * ‖u‖ ^ 2 ≤ (b * Real.sqrt (1 + K ^ 2)) ^ 2 := by cas
  have h4 : 0 ≤ b * Real.sqrt (1 + K ^ 2) := mul_nonneg hpos.le hsq.le
  nlinarith [sq_nonneg (‖v‖ * ‖u‖ - b * Real.sqrt (1 + K ^ 2)), norm_nonneg v, norm_nonneg u,
    mul_nonneg (norm_nonneg v) (norm_nonneg u)]

/-- The perpendicular is linear and preserves norms. -/
theorem stepFacts_suppliers_aux_perp_facts : (∀ v w : R2, perp v - perp w = perp (v - w)) ∧
    ∀ v : R2, ‖perp v‖ = ‖v‖ := by
  constructor
  · intro v w; ext i; fin_cases i <;> simp [perp, e]; ring
  · intro v
    have h0 : perp v 0 = -v 1 := by simp [perp, e]
    have h1 : perp v 1 = v 0 := by simp [perp, e]
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two, h0,
        h1, norm_neg, add_comm]

/-- A perturbation bound for a quotient `N / D` with denominators at least `ℓ`. -/
theorem stepFacts_suppliers_aux_quot {N N' D D' ℓ δ B : ℝ} (hℓ : 0 < ℓ) (hD : ℓ ≤ D) (hD' : ℓ ≤ D')
    (hN : |N - N'| ≤ δ) (hDD : |D - D'| ≤ δ) (hB : |N'| ≤ B) (hB0 : 0 ≤ B)
    (h1 : δ ≤ ℓ / 8) (h2 : B * δ ≤ ℓ ^ 2 / 8) : |N / D - N' / D'| ≤ 1 / 4 := by
  have hD0 : 0 < D := hℓ.trans_le hD
  have hD0' : 0 < D' := hℓ.trans_le hD'
  have hrepr : N / D - N' / D' = ((N - N') * D' + N' * (D' - D)) / (D * D') := by field_simp; ring
  rw [hrepr, abs_div, abs_of_pos (mul_pos hD0 hD0'), div_le_iff₀ (mul_pos hD0 hD0')]
  have hnum : |(N - N') * D' + N' * (D' - D)| ≤ δ * D' + B * δ := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hD0']; exact mul_le_mul_of_nonneg_right hN hD0'.le
    · rw [abs_mul, abs_sub_comm]; exact mul_le_mul hB hDD (abs_nonneg _) hB0
  have k1 : δ * D' ≤ ℓ / 8 * D' := mul_le_mul_of_nonneg_right h1 hD0'.le
  have k2 : B * δ ≤ ℓ / 8 * D' := h2.trans (by nlinarith)
  have k3 : ℓ * D' ≤ D * D' := mul_le_mul_of_nonneg_right hD hD0'.le
  linarith

/-- For `0 < x ≤ 1/100`, `x / tan x ≥ 3/4`. -/
theorem stepFacts_suppliers_aux_tan (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1 / 100) :
    3 / 4 ≤ x / Real.tan x := by
  have hxpi : x < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have htan : 0 < Real.tan x := Real.tan_pos_of_pos_of_lt_pi_div_two hx hxpi
  have hcos : 3 / 4 ≤ Real.cos x := by have := Real.one_sub_sq_div_two_le_cos (x := x); nlinarith
  have hcos0 : 0 < Real.cos x := by linarith
  have hsin : Real.sin x ≤ x := Real.sin_le hx.le
  rw [le_div_iff₀ htan, Real.tan_eq_sin_div_cos, mul_div_assoc', div_le_iff₀ hcos0]
  nlinarith

end Tower
end BoussinesqBlowup
