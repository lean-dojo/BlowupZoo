module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PDE.Numerics.Certificates.SpaceTime.TimeBasis

/-!
# Absolute Taylor moments on a stopped symmetric slab

## Motivation
How can a stopped history use the same coefficient budgets as a whole interpolation slab?

## The idea
Bound the density by the positive sum of its absolute monomials. Enlarge the integration
interval only after taking absolute values. Reflection doubles the moment on the positive
half; the factorial is needed when the inputs are derivative coefficients.

## Main results
* `integral_abs_taylorBasis` (all): the exact full moment in any degree.
* `integral_abs_le_taylorMoments` (all): a stopped integral with finitely many coefficients.

## Relations
Uses `CAS.Numerics.SpaceTime.integral_abs_pow` and `intervalIntegral.integral_mono_interval`.
These moments price the time integral of a corrected spatial jet on a response slab.

## What stays open
The spatial coefficient bounds and identification of the actual stored interpolant.
-/

public noncomputable section

open MeasureTheory Set

namespace PDE.Analysis

/-- Reflection gives the same absolute moment on each half of a centered slab. -/
theorem integral_abs_taylorBasis (degree : ℕ) {radius : ℝ} (hr : 0 ≤ radius) :
    (∫ s in -radius..radius, |s| ^ degree / degree.factorial) =
      2 * radius ^ (degree + 1) / (degree + 1 : ℝ) / degree.factorial := by
  rw [intervalIntegral.integral_div]
  simpa only [abs_pow] using congrArg (fun value : ℝ ↦ value / degree.factorial)
    (CAS.Numerics.SpaceTime.integral_abs_pow hr degree)

/-- A positive Taylor majorant pays the L¹ norm on any stopped part of the slab. There is
no assumption about the sign or constancy of the actual density. -/
theorem integral_abs_le_taylorMoments {ι : Type*} [Fintype ι] (degree : ι → ℕ)
    {radius left right : ℝ} {g : ℝ → ℝ} {price : ι → ℝ}
    (hl : -radius ≤ left) (hlr : left ≤ right) (hr : right ≤ radius)
    (hg : IntervalIntegrable g volume left right) (hp : ∀ i, 0 ≤ price i)
    (hbound : ∀ s ∈ Icc left right,
      |g s| ≤ ∑ i, price i * (|s| ^ degree i / (degree i).factorial)) :
    (∫ s in left..right, |g s|) ≤ ∑ i, price i *
      (2 * radius ^ (degree i + 1) / (degree i + 1 : ℝ) / (degree i).factorial) := by
  have hrad : 0 ≤ radius := by linarith
  let basis := fun i (s : ℝ) ↦ |s| ^ degree i / (degree i).factorial
  have cont (i) : Continuous (basis i) := (continuous_abs.pow _).div_const _
  have int (i) : IntervalIntegrable (fun s ↦ price i * basis i s) volume left right :=
    ((cont i).intervalIntegrable ..).const_mul _
  have isum : IntervalIntegrable (fun s ↦ ∑ i, price i * basis i s) volume left right := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ (fun i _ ↦ int i)
  refine (intervalIntegral.integral_mono_on hlr hg.norm isum hbound).trans ?_
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ int i]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, ← integral_abs_taylorBasis (degree i) hrad]
  apply mul_le_mul_of_nonneg_left _ (hp i)
  exact intervalIntegral.integral_mono_interval hl hlr hr
    (Filter.Eventually.of_forall fun s ↦ by dsimp [basis]; positivity)
    ((cont i).intervalIntegrable ..)

end PDE.Analysis
