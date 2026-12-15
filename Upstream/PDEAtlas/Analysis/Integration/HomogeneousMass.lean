module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Cell masses under a positive dilation

## Motivation
How does a measured mass on a normalized cell transfer to the physical cell?

## The idea
Change variables using the Haar measure and apply the scaling of the density on this cell.

## Main results
* `MeasureTheory.Measure.setIntegral_smul_of_density_scaling` (all): the scaled Bochner integral.

## Relations
Uses `Measure.setIntegral_comp_smul_of_pos` and `integral_congr_ae`.

## What stays open
An equality of totalized integrals is not a proof of integrability.
-/

public noncomputable section

open MeasureTheory Set
open scoped Pointwise

namespace MeasureTheory.Measure

/-- Scale a set integral of a density known to transform by one scalar on this set.
The value is a Bochner integral and does not itself certify integrability. -/
theorem setIntegral_smul_of_density_scaling {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [IsAddHaarMeasure μ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) {h : ℝ} (hh : 0 < h) (factor : ℝ) (S : Set E)
    (rule : ∀ᵐ z ∂μ.restrict S, f (h • z) = factor • f z) :
    ∫ z in h • S, f z ∂μ = (h ^ Module.finrank ℝ E * factor) • ∫ z in S, f z ∂μ := by
  have eq := Measure.setIntegral_comp_smul_of_pos μ f S hh
  rw [integral_congr_ae rule, integral_smul] at eq
  rw [mul_smul, eq, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hh.ne'), one_smul]

end MeasureTheory.Measure
