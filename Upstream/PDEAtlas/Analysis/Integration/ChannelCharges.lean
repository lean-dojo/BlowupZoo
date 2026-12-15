module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Weighted channel charges on one source cell

## Motivation
How do raw and weighted heights pay for distinct parts of the same kernel?

## The idea
Distribute the kernel majorant before integrating. Each height multiplies its own mass.

## Main results
* `lintegral_mul_le_channel_charges` (all): bound the pairing mass by the sum of channel prices.

## Relations
Uses `MeasureTheory.lintegral_finsetSum'` and `MeasureTheory.lintegral_const_mul'`.

## What stays open
The application supplies measurable densities and finite charges.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace PDE.Analysis

/-- Price a kernel dominated by finitely many differently weighted measurable densities.
Each source height pays only for the matching channel's mass, without division by weights. -/
theorem lintegral_mul_le_channel_charges {α J : Type*} [MeasurableSpace α] [Fintype J]
    {μ : Measure α} {source kernel : α → ℝ≥0∞} (weight density : J → α → ℝ≥0∞)
    (height charge : J → ℝ≥0) (hm : ∀ j, AEMeasurable (density j) μ)
    (hs : ∀ j, ∀ᵐ y ∂μ, source y * weight j y ≤ height j)
    (hk : ∀ᵐ y ∂μ, kernel y ≤ ∑ j, weight j y * density j y)
    (hb : ∀ j, ∫⁻ y, density j y ∂μ ≤ charge j) :
    ∫⁻ y, source y * kernel y ∂μ ≤ ∑ j, (height j : ℝ≥0∞) * (charge j : ℝ≥0∞) := by
  classical
  apply le_trans (b := ∫⁻ y, ∑ j, (height j : ℝ≥0∞) * density j y ∂μ)
  · apply lintegral_mono_ae
    filter_upwards [ae_all_iff.2 hs, hk] with y hy hkernel
    apply (mul_le_mul' le_rfl hkernel).trans
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ (mul_assoc ..).symm.le.trans (mul_le_mul' (hy j) le_rfl)
  · rw [lintegral_finsetSum' Finset.univ (f := fun j y ↦ (height j : ℝ≥0∞) * density j y)
      fun j _ ↦ aemeasurable_const.mul (hm j)]
    apply Finset.sum_le_sum fun j _ ↦ ?_
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact mul_le_mul' le_rfl (hb j)

end PDE.Analysis
