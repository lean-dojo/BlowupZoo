module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Two weighted observations under an integral

## Motivation
When is the price of the difference at two points finite?

## The idea
Use the triangle inequality before integration, then sum with the original caps. One
measurable observation suffices for additivity. There is no need to divide by a mode cap.

## Main results
* `MeasureTheory.sum_lintegral_abs_weighted_sub_le` (all): the weighted endpoint bound.

## Relations
Uses `MeasureTheory.lintegral_add_left'` and bounds `FiniteRankData.strainPairCost`.

## What stays open
Endpoint heights alone need not give a sharp estimate near the diagonal.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace MeasureTheory

/-- A finite sum of weighted two-point costs is controlled by the two one-point costs.
Zero mode caps need no integrability assumption on the corresponding time traces. -/
theorem sum_lintegral_abs_weighted_sub_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (modes : Finset ι) (cap : ι → ENNReal) (left right : ι → α → ℝ) (wx wz : ℝ)
    (hmeas : ∀ mode ∈ modes, AEMeasurable (left mode) μ) :
    (∑ mode ∈ modes, cap mode * ∫⁻ time, ENNReal.ofReal
      |left mode time * wx - right mode time * wz| ∂μ) ≤
    (∑ mode ∈ modes, cap mode * ∫⁻ time, ENNReal.ofReal |left mode time| ∂μ) *
      ENNReal.ofReal |wx| +
    (∑ mode ∈ modes, cap mode * ∫⁻ time, ENNReal.ofReal |right mode time| ∂μ) *
      ENNReal.ofReal |wz| := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun mode hm ↦ ?_
  rw [mul_assoc, mul_assoc, ← mul_add]
  refine mul_le_mul_right (le_trans (lintegral_mono (g := fun time ↦
    ENNReal.ofReal |left mode time| * ENNReal.ofReal |wx| +
    ENNReal.ofReal |right mode time| * ENNReal.ofReal |wz|) fun time ↦ ?_) ?_) _
  · exact (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans_eq (by
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), abs_mul, abs_mul,
        ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _)])
  · have first : AEMeasurable (fun time ↦ ENNReal.ofReal |left mode time| *
        ENNReal.ofReal |wx|) μ :=
      ((continuous_abs.measurable.comp_aemeasurable (hmeas mode hm)).ennreal_ofReal).mul_const _
    rw [lintegral_add_left' first (fun time ↦ ENNReal.ofReal |right mode time| *
      ENNReal.ofReal |wz|),
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]

end MeasureTheory
