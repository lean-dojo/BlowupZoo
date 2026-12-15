module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Integrating a sum of real majorants with a separate point charge

## Motivation
When do two integral budgets pay for a single pointwise envelope?

## The idea
The positive part of the sum is bounded by the sum of the positive parts. Integrate
first, then charge the observation exactly once to the second budget.

## Main results
* `PDE.Analysis.lintegral_ofReal_add_add_le` (all measures): combines the two budgets.

* `PDE.Analysis.lintegral_joint_relax_le` (all): scales the joint price and its point charge.

## Relations
Uses `MeasureTheory.lintegral_add_left'`; applied by `abs_strainPairing_le_of_split`.

## What stays open
An application must still establish the two budgets on its integration domain.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace PDE.Analysis

/-- Adding two real envelopes before clipping and integrating costs no more than their
separate prices, including a nonnegative point charge paid by the second price. -/
theorem lintegral_ofReal_add_add_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {left right : α → ℝ} {point first second : ℝ≥0∞}
    (hm : AEMeasurable (fun x ↦ ENNReal.ofReal (left x)) μ)
    (hl : ∫⁻ x, ENNReal.ofReal (left x) ∂μ ≤ first)
    (hr : point + ∫⁻ x, ENNReal.ofReal (right x) ∂μ ≤ second) :
    (∫⁻ x, ENNReal.ofReal (left x + right x) ∂μ) + point ≤ first + second := by
  have h : ∫⁻ x, ENNReal.ofReal (left x + right x) ∂μ ≤
      (∫⁻ x, ENNReal.ofReal (left x) ∂μ) + ∫⁻ x, ENNReal.ofReal (right x) ∂μ := by
    rw [← lintegral_add_left' hm]
    exact lintegral_mono fun x ↦ ENNReal.ofReal_add_le
  exact (add_le_add_left h _).trans (by rw [add_assoc, add_comm _ point]; gcongr)

/-- Separate nonnegative integral prices suffice for the positive-part envelope. Taking the
positive part of the unscaled density does not change its own nonnegative integral. -/
theorem lintegral_posPart_add_point_le_of_separate {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {left right : α → ℝ} {point first second : ℝ≥0∞}
    (hm : AEMeasurable (fun x ↦ ENNReal.ofReal (left x)) μ)
    (hl : ∫⁻ x, ENNReal.ofReal (left x) ∂μ ≤ first)
    (hr : point + ∫⁻ x, ENNReal.ofReal (right x) ∂μ ≤ second) :
    (∫⁻ x, ENNReal.ofReal (max (left x) 0 + right x) ∂μ) + point ≤ first + second := by
  have clip (x : α) : ENNReal.ofReal (max (left x) 0) = ENNReal.ofReal (left x) := by
    rcases le_total 0 (left x) with hx | hx
    · rw [max_eq_left hx]
    · rw [max_eq_right hx, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hx]
  apply lintegral_ofReal_add_add_le (left := fun x ↦ max (left x) 0) _ _ hr
  · simpa only [clip] using hm
  · simpa only [clip] using hl

/-- A joint positive-part price can pay for the relaxed density and the unchanged point charge.
Only the changing density needs an almost-everywhere comparison. -/
theorem lintegral_joint_relax_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {left right relaxed : α → ℝ} {point : ℝ≥0∞} {scale price : ℝ} (hs : 1 ≤ scale)
    (hrel : ∀ᵐ x ∂μ, relaxed x ≤ scale * right x)
    (hcost : (∫⁻ x, ENNReal.ofReal (max (left x) 0 + right x) ∂μ) + point ≤
      ENNReal.ofReal price) :
    (∫⁻ x, ENNReal.ofReal (left x + relaxed x) ∂μ) + point ≤ ENNReal.ofReal (scale * price) := by
  have hs₀ := zero_le_one.trans hs
  have hs₁ : 1 ≤ ENNReal.ofReal scale := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hs
  have hint : (∫⁻ x, ENNReal.ofReal (left x + relaxed x) ∂μ) ≤ ENNReal.ofReal scale *
      ∫⁻ x, ENNReal.ofReal (max (left x) 0 + right x) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hrel] with x hx
    rw [← ENNReal.ofReal_mul hs₀, mul_add]
    exact ENNReal.ofReal_le_ofReal (add_le_add ((le_max_left _ _).trans
      (le_mul_of_one_le_left (le_max_right _ _) hs)) hx)
  rw [ENNReal.ofReal_mul hs₀]
  exact (add_le_add hint (le_mul_of_one_le_left zero_le hs₁)).trans
    (by rw [← mul_add]; exact mul_le_mul' le_rfl hcost)

end PDE.Analysis
