module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PDE.Analysis.Scalar.ElementaryBounds

/-!
# Changing exponents in a signed sum

## Motivation
Can a change of powers be priced without discarding cancellation in the original sum?

## The idea
Use the exponential tangent in both directions. Each power changes by at most the
larger endpoint power times the logarithmic step. Add only these errors to the signed price.

## Main results
* `abs_rpow_sub_rpow_le_log_step` (all): an exponent change on positive radii.
* `mul_deriv_sum_rpow_eq` (all): the signed derivative multiplied by radius.
* `abs_sum_rpow_le_signed_price` (all): an additive transfer across zeros.

## Relations
Uses `Real.add_one_le_exp` and `abs_mul_sub_mul_le_of_le` for the signed radial weight.

## What stays open
Positive-radius bounds alone do not settle a singular origin or a fixed cell budget.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

/-- The exponential tangent at one exponent bounds the power at another. -/
theorem rpow_mul_tangent_le {radius : ℝ} (hr : 0 < radius) (base target : ℝ) :
    radius ^ base * (1 + Real.log radius * (target - base)) ≤ radius ^ target := by
  calc
    _ ≤ radius ^ base * Real.exp (Real.log radius * (target - base)) :=
      mul_le_mul_of_nonneg_left (by rw [add_comm]; exact Real.add_one_le_exp _)
        (Real.rpow_nonneg hr.le _)
    _ = radius ^ base * radius ^ (target - base) := by rw [Real.rpow_def_of_pos hr (target - base)]
    _ = _ := by rw [← Real.rpow_add hr]; congr 1; ring

/-- Moving the exponent of a positive radius uses the larger endpoint power, on either
side of radius one. No lower bound on the derivative of a signed weight is needed. -/
theorem abs_rpow_sub_rpow_le_log_step {radius : ℝ} (hr : 0 < radius) (first last : ℝ) :
    |radius ^ first - radius ^ last| ≤ max (radius ^ first) (radius ^ last) *
      |Real.log radius * (first - last)| := by
  have oneSide (left right : ℝ) : radius ^ left - radius ^ right ≤
      max (radius ^ left) (radius ^ right) * |Real.log radius * (left - right)| := by
    calc
      _ ≤ radius ^ left * (Real.log radius * (left - right)) := by
        linarith only [rpow_mul_tangent_le hr left right]
      _ ≤ radius ^ left * |Real.log radius * (left - right)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg hr.le _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  apply abs_le.mpr
  constructor
  · have lower := oneSide last first
    rw [max_comm, show last - first = -(first - last) by ring, mul_neg, abs_neg] at lower
    linarith
  · exact oneSide first last

/-- On positive radii the logarithmically scaled derivative is the same signed sum with
each coefficient multiplied by its exponent. -/
theorem mul_deriv_sum_rpow_eq {ι : Type*} (indices : Finset ι) (coeff power : ι → ℝ)
    {radius : ℝ} (hr : 0 < radius) :
    radius * deriv (fun dist : ℝ ↦ ∑ index ∈ indices, coeff index * dist ^ power index) radius =
      ∑ index ∈ indices, coeff index * power index * radius ^ power index := by
  have hd := HasDerivAt.fun_sum fun index (_ : index ∈ indices) ↦
    (Real.hasDerivAt_rpow_const (x := radius) (p := power index) (Or.inl hr.ne')).const_mul
      (coeff index)
  rw [hd.deriv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro index _
  rw [Real.rpow_sub_one hr.ne']
  field_simp

/-- The binary signed sum stays intact. Only the changes of its individual powers and
coefficients are added in absolute value. Apply with coefficient `c*s` for `r W′(r)`. -/
theorem abs_sum_rpow_le_signed_price {ι : Type*} (indices : Finset ι)
    (coeff stored power exponent : ι → ℝ) {radius price : ℝ} (hr : 0 < radius)
    (hp : |∑ index ∈ indices, stored index * radius ^ exponent index| ≤ price) :
    |∑ index ∈ indices, coeff index * radius ^ power index| ≤ price +
      ∑ index ∈ indices, (|coeff index - stored index| * radius ^ power index + |stored index| *
        (max (radius ^ power index) (radius ^ exponent index) *
          |Real.log radius * (power index - exponent index)|)) := by
  let claimed := ∑ index ∈ indices, coeff index * radius ^ power index
  let machine := ∑ index ∈ indices, stored index * radius ^ exponent index
  change |claimed| ≤ _
  calc
    |claimed| = |machine + (claimed - machine)| := by rw [add_sub_cancel]
    _ ≤ |machine| + |claimed - machine| := abs_add_le ..
    _ ≤ _ := by
      apply add_le_add hp
      dsimp only [claimed, machine]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun index _ ↦ ?_)
      exact abs_mul_sub_mul_le_of_le (le_refl _) (abs_rpow_sub_rpow_le_log_step hr _ _)
        (le_refl _) (abs_of_nonneg (Real.rpow_nonneg hr.le _)).le

end PDE.Analysis
