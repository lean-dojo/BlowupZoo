module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# An observation on a finite prefix and an integrable tail

## Motivation
When is the total absolute cost finite if the formula changes at a stopping time?

## The idea
Integrate the constant prefix bound over a finite interval. After the cut the observation is
a fixed multiple of an absolutely integrable scalar. The endpoint belongs to the prefix.

## Main results
* `MeasureTheory.lintegral_abs_ne_top_of_bounded_prefix` (all): finiteness on the positive ray.

## Relations
Uses `MeasureTheory.lintegral_union`; applied by `SpaceTimeSpec.stream_observation_ne_top`.

## What stays open
Finiteness does not give a prescribed numerical price.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

/-- A bounded observation before the cut and an absolutely integrable scalar tail have finite
total cost. Neither bound needs to be uniform over spatial observations. -/
theorem lintegral_abs_ne_top_of_bounded_prefix {f a : ℝ → ℝ} {T K c : ℝ} (hT : 0 ≤ T)
    (pre : ∀ s ∈ Ioc 0 T, |f s| ≤ K) (post : ∀ s ∈ Ioi T, f s = a s * c)
    (tail : (∫⁻ s in Ioi T, ENNReal.ofReal |a s|) ≠ ⊤) :
    (∫⁻ s in Ioi 0, ENNReal.ofReal |f s|) ≠ ⊤ := by
  rw [← Ioc_union_Ioi_eq_Ioi hT, lintegral_union measurableSet_Ioi (by
    exact Set.disjoint_left.2 fun _ h₁ h₂ ↦ h₁.2.not_gt h₂)]
  refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
  · have h : (∫⁻ s in Ioc 0 T, ENNReal.ofReal |f s|) ≤ ∫⁻ _ in Ioc 0 T, ENNReal.ofReal K := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact ENNReal.ofReal_le_ofReal (pre s hs)
    refine ne_top_of_le_ne_top ?_ h
    rw [setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · have h : (∫⁻ s in Ioi T, ENNReal.ofReal |f s|) =
        (∫⁻ s in Ioi T, ENNReal.ofReal |a s|) * ENNReal.ofReal |c| := by
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [post s hs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    exact h ▸ ENNReal.mul_ne_top tail ENNReal.ofReal_ne_top

end MeasureTheory
