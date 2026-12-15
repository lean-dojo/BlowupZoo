module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import PDE.Analysis.Calculus.CoordinatePaths
import Mathlib.Tactic

/-!
# The minimum is not an exterior axis price

## Motivation

Can one charge the smaller of the height and derivative of a weighted residual in (D.6)?

## The idea

The smooth odd function `256 x / (256 + x²)` has height eight and maximal slope one.
At distance sixteen its square-root quotient is two. A positive signed remainder can
therefore become negative on exactly the same line, with no rounding or change of weights.

## Main results

* `exists_odd_axis_price_above_test` (example): a smooth odd field with the stated prices.
* `exists_positive_test_negative_axis_margin` (example): the two signed tests have opposite signs.

## Relations

`PDE.Analysis.abs_sub_div_sqrt_le_sqrt_mul` gives the geometric-mean price by taking the second
point on the zero trace.
`FrozenResidualChecks.axis` asks for a physical pointwise bound, not just the computed minimum.

## What stays open

Neither example computes the frozen profile or changes a headline. Whether an alternative
price fits the actual strict exterior margin is a separate numerical comparison.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open scoped ContDiff

/-- The value and derivative bounds on an odd smooth trace need not bound its square-root
quotient by their minimum: evaluate a rational function at its positive maximum. -/
theorem exists_odd_axis_price_above_test :
    ∃ field : ℝ → ℝ, ContDiff ℝ ∞ field ∧ (∀ x, field (-x) = -field x) ∧ field 0 = 0 ∧
      (∀ x, |field x| ≤ 8) ∧ (∀ x, |deriv field x| ≤ 1) ∧ |field 16| / √16 = 2 := by
  let field := fun x : ℝ ↦ 256 * x / (256 + x ^ 2)
  refine ⟨field, ?_, fun x ↦ by simp [field, neg_div], by norm_num [field],
    ?_, ?_, by norm_num [field]⟩
  · dsimp [field]
    fun_prop (disch := intros; positivity)
  · intro x
    have hd : 0 < 256 + x ^ 2 := by positivity
    rw [show field x = _ from rfl, abs_div, abs_of_pos hd, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 256), div_le_iff₀ hd]
    nlinarith [sq_nonneg (|x| - 16), sq_abs x]
  · intro x
    have hd : 0 < 256 + x ^ 2 := by positivity
    have hder := (((hasDerivAt_id x).const_mul 256).div
      (((hasDerivAt_id x).pow 2).const_add 256) hd.ne').deriv
    change deriv (fun y : ℝ ↦ 256 * y / (256 + y ^ 2)) x = _ at hder
    change |deriv (fun y : ℝ ↦ 256 * y / (256 + y ^ 2)) x| ≤ 1
    rw [show deriv (fun y : ℝ ↦ 256 * y / (256 + y ^ 2)) x =
          256 * (256 - x ^ 2) / (256 + x ^ 2) ^ 2 by rw [hder]; simp; ring]
    rw [abs_div, abs_of_pos (sq_pos_of_pos hd), div_le_iff₀ (sq_pos_of_pos hd), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 256)]
    have hdiff : |256 - x ^ 2| ≤ 256 + x ^ 2 :=
      abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg x]⟩
    nlinarith [mul_le_mul_of_nonneg_left hdiff (by norm_num : (0 : ℝ) ≤ 256),
      sq_nonneg (x ^ 2), sq_nonneg x]

/-- The same pre-residual margin pays the erroneous price but not the physical one. Even if
the horizontal derivative is selected correctly, the two comparisons have opposite signs. -/
theorem exists_positive_test_negative_axis_margin :
    ∃ field : ℝ → ℝ, field 0 = 0 ∧ (∀ x, |field x| ≤ 8) ∧ (∀ x, |deriv field x| ≤ 1) ∧
      0 < 3 / 8 - √2 / 5 * min (8 : ℝ) 1 ∧
      3 / 8 - √2 / 5 * (|field 16| / √16) < 0 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hlo : 1 < √(2 : ℝ) := by nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hhi : √(2 : ℝ) < 3 / 2 := by nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  obtain ⟨field, _, _, hz, ha, hb, hv⟩ := exists_odd_axis_price_above_test
  refine ⟨field, hz, ha, hb, ?_, ?_⟩
  · norm_num; linarith
  · rw [hv]; linarith

end Boussinesq.BoundaryBlowup
