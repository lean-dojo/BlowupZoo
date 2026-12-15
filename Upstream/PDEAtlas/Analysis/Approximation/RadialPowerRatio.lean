module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A quotient of positive radial power sums on one cell

## Motivation
Does taking the smaller of an ordinary and a regularized quotient bound preserve an upper bound?

## The idea
Factor any chosen power out of each sum. Each residual monomial lies between its endpoint
values. A positive denominator coefficient keeps even the sum of the lower bounds positive.

## Main results
* `ratio_le_radialEndpointPrice` (all): either choice of shifts covers the entire positive cell.

## Relations
Uses `Real.rpow_le_rpow_of_nonpos` and `Real.rpow_sub` to justify radial quotient tables.

## What stays open
An outward-rounded implementation must enclose the operand it actually evaluates.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Termwise upper or lower price after factoring out the indicated radial power. -/
def radialEndpointSum (upper : Bool) (coeff exponent : ι → ℝ) (shift lo hi : ℝ) : ℝ :=
  ∑ i, coeff i * (if upper then max (lo ^ (exponent i - shift)) (hi ^ (exponent i - shift))
    else min (lo ^ (exponent i - shift)) (hi ^ (exponent i - shift)))

/-- The ordinary price uses zero shifts; regularization uses the two leading powers. -/
def radialEndpointPrice (num power : ι → ℝ) (den degree : κ → ℝ) (left right lo hi : ℝ) : ℝ :=
  radialEndpointSum true num power left lo hi / radialEndpointSum false den degree right lo hi *
    max (lo ^ (left - right)) (hi ^ (left - right))

private theorem power_between {lo radius hi : ℝ} (positive : 0 < lo) (lower : lo ≤ radius)
    (upper : radius ≤ hi) (exponent : ℝ) :
    min (lo ^ exponent) (hi ^ exponent) ≤ radius ^ exponent ∧
    radius ^ exponent ≤ max (lo ^ exponent) (hi ^ exponent) := by
  rcases le_total 0 exponent with pos | neg
  · exact ⟨(min_le_left ..).trans (Real.rpow_le_rpow positive.le lower pos),
      (Real.rpow_le_rpow (positive.le.trans lower) upper pos).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans
      (Real.rpow_le_rpow_of_nonpos (positive.trans_le lower) upper neg),
      (Real.rpow_le_rpow_of_nonpos positive lower neg).trans (le_max_left ..)⟩

private theorem factor_shift (coeff exponent : ι → ℝ) {radius : ℝ} (hr : 0 < radius)
    (shift : ℝ) : (∑ i, coeff i * radius ^ exponent i) =
      (∑ i, coeff i * radius ^ (exponent i - shift)) * radius ^ shift := by
  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
  rw [mul_assoc, ← Real.rpow_add hr, sub_add_cancel]

/-- A single shifted price bounds the true ratio at every positive radius of the cell.
Thus the minimum over any two choices of shifts is still sound. -/
theorem ratio_le_radialEndpointPrice (num power : ι → ℝ) (den degree : κ → ℝ)
    (hn : ∀ i, 0 ≤ num i) (hd : ∀ i, 0 ≤ den i) (somePos : ∃ i, 0 < den i)
    {lo radius hi : ℝ} (positive : 0 < lo) (lower : lo ≤ radius) (upper : radius ≤ hi)
    (left right : ℝ) :
    (∑ i, num i * radius ^ power i) / (∑ i, den i * radius ^ degree i) ≤
      radialEndpointPrice num power den degree left right lo hi := by
  have hr := positive.trans_le lower
  have hh := hr.trans_le upper
  have numBound : (∑ i, num i * radius ^ (power i - left)) ≤
      radialEndpointSum true num power left lo hi :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (power_between positive lower upper _).2 (hn i)
  have denBound : radialEndpointSum false den degree right lo hi ≤
      ∑ i, den i * radius ^ (degree i - right) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (power_between positive lower upper _).1 (hd i)
  have denPos : 0 < radialEndpointSum false den degree right lo hi := by
    obtain ⟨index, strict⟩ := somePos
    apply Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd i) (le_min
      (Real.rpow_nonneg positive.le _) (Real.rpow_nonneg hh.le _)))
    exact ⟨index, Finset.mem_univ _, mul_pos strict (lt_min (Real.rpow_pos_of_pos positive _)
      (Real.rpow_pos_of_pos hh _))⟩
  have numPos : 0 ≤ ∑ i, num i * radius ^ (power i - left) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hn i) (Real.rpow_nonneg hr.le _)
  rw [factor_shift num power hr left, factor_shift den degree hr right, mul_div_mul_comm,
    ← Real.rpow_sub hr]
  exact mul_le_mul (div_le_div₀ (numPos.trans numBound) numBound denPos denBound)
    (power_between positive lower upper _).2 (Real.rpow_nonneg hr.le _)
    (div_nonneg (numPos.trans numBound) denPos.le)

end PDE.Analysis
