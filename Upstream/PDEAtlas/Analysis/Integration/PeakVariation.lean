module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Absolute variation across one maximum

## Motivation
How can endpoint data recover unsigned mass when the derivative changes sign inside a cell?

## The idea
Integrate the derivative up to the maximum and its negative afterward. Either interval may
be empty, and only the signs in their interiors matter.

## Main results
* `integral_abs_eq_twice_peak_sub` (all): the unsigned integral from three primitive values.

## Relations
Uses `intervalIntegral.integral_eq_sub_of_hasDerivAt` on the two oriented subintervals.

## What stays open
The position of the maximum depends on the density.
-/

public noncomputable section

open MeasureTheory Set

namespace PDE.Analysis

/-- A primitive increasing to a peak and decreasing thereafter has total variation
twice its peak value minus its two endpoint values. -/
theorem integral_abs_eq_twice_peak_sub {f g : ℝ → ℝ} {lo m hi : ℝ} (hl : lo ≤ m)
    (hr : m ≤ hi) (c : ContinuousOn g (Icc lo hi)) (d : ∀ x ∈ Icc lo hi, HasDerivAt f (g x) x)
    (up : ∀ x ∈ Ioo lo m, 0 ≤ g x) (down : ∀ x ∈ Ioo m hi, g x ≤ 0) :
    ∫ x in lo..hi, |g x| = 2 * f m - f lo - f hi := by
  have loSet : uIcc lo m ⊆ Icc lo hi := uIcc_of_le hl ▸ Icc_subset_Icc_right hr
  have hiSet : uIcc m hi ⊆ Icc lo hi := uIcc_of_le hr ▸ Icc_subset_Icc_left hl
  have il := (c.mono loSet).intervalIntegrable (μ := volume)
  have ir := (c.mono hiSet).intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals il.abs ir.abs,
    intervalIntegral.integral_congr_Ioo_of_le hl (fun x hx ↦ abs_of_nonneg (up x hx)),
    intervalIntegral.integral_congr_Ioo_of_le hr (fun x hx ↦ abs_of_nonpos (down x hx)),
    intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ d x (loSet hx)) il,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ d x (hiSet hx)) ir]; ring

end PDE.Analysis
