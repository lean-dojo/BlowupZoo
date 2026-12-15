module

public import Upstream.PDEAtlas.Analysis.Approximation.PowerExponentError

/-!
# Signed radial sums on a bounded exterior cell

## Motivation
How much can changing coefficients and exponents cost on a whole radial cell?

## The idea
For radii between one and the outer endpoint, a power of exponent at most one
is at most the endpoint. The log is bounded by the endpoint minus one. Apply
these bounds to the difference, not to the two signed sums separately.

## Main results
* `abs_sub_sum_rpow_le_on_cell` (all): a radius-independent additive reserve.
* `abs_weighted_sum_le_of_two_defects` (all): keep a common signed price for two channels.

## Relations
Uses `abs_rpow_sub_rpow_le_log_step` and `abs_mul_sub_mul_le_of_le`.

## What stays open
The available slack in a particular numerical price is a separate comparison.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

/-- For radii in `[1, outer]`, only the coefficient and exponent differences cost
anything. Negative powers and zeros of either signed sum need no special treatment. -/
theorem abs_sub_sum_rpow_le_on_cell {ι : Type*} (indices : Finset ι)
    (coeff stored power exponent : ι → ℝ) {radius outer : ℝ}
    (hl : 1 ≤ radius) (hu : radius ≤ outer) (hs : ∀ i ∈ indices, power i ≤ 1)
    (ht : ∀ i ∈ indices, exponent i ≤ 1) :
    |(∑ i ∈ indices, coeff i * radius ^ power i) - ∑ i ∈ indices, stored i * radius ^ exponent i| ≤
      ∑ i ∈ indices, (|coeff i - stored i| * outer + |stored i| *
        (outer * ((outer - 1) * |power i - exponent i|))) := by
  have hr := zero_lt_one.trans_le hl
  have cap {s : ℝ} (h : s ≤ 1) : radius ^ s ≤ outer := by
    simpa using (Real.rpow_le_rpow_of_exponent_le hl h).trans
      (by simpa using hu : radius ^ (1 : ℝ) ≤ outer)
  have hlog : |Real.log radius| ≤ outer - 1 := by
    rw [abs_of_nonneg (Real.log_nonneg hl)]
    exact (Real.log_le_sub_one_of_pos hr).trans (sub_le_sub_right hu 1)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  apply abs_mul_sub_mul_le_of_le (le_refl _) _ (le_refl _)
    ((abs_of_nonneg (Real.rpow_nonneg hr.le _)).le.trans (cap (hs i hi)))
  refine (abs_rpow_sub_rpow_le_log_step hr _ _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (max_le (cap (hs i hi)) (cap (ht i hi)))
    (mul_le_mul_of_nonneg_right hlog (abs_nonneg _)) (by positivity) (hr.le.trans hu)

/-- Transfer a signed two-channel price by spending only on the changes of the channels.
For a radial weight times a mode these are the weight and its ordinary derivative. -/
theorem abs_weighted_sum_le_of_two_defects {first second value nominal slope nominalSlope
    valueCost slopeCost price : ℝ} (hp : |first * nominal + second * nominalSlope| ≤ price)
    (hv : |value - nominal| ≤ valueCost) (hs : |slope - nominalSlope| ≤ slopeCost) :
    |first * value + second * slope| ≤ price + (|first| * valueCost + |second| * slopeCost) := by
  calc
    _ = |(first * nominal + second * nominalSlope) +
        (first * (value - nominal) + second * (slope - nominalSlope))| := by congr 1; ring
    _ ≤ _ := (abs_add_le ..).trans (add_le_add hp ((abs_add_le ..).trans (by
      rw [abs_mul, abs_mul]; gcongr)))

end PDE.Analysis
