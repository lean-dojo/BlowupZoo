/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# A power bound for a fixed polynomial

A fixed real polynomial `p` satisfies `|p(x)| ≤ C_p x^{deg p}` for all `x ≥ 1`, with `C_p` one plus
the sum of the absolute values of its coefficients. Scalar cost formulas in the stage estimates are
polynomials in a large parameter, and this extracts one degree and one constant for each.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.PolynomialCost

/-- The constant `1 + ∑ |aₙ|` over the coefficients of `p`. -/
@[expose] def coefficientCost (p : Polynomial ℝ) : ℝ := 1+∑ n ∈ p.support, |p.coeff n|

/-- The coefficient cost is positive. -/
theorem coefficientCost_pos (p : Polynomial ℝ) : 0 < coefficientCost p := by
  unfold coefficientCost; positivity

/-- `|p(x)| ≤ C_p x^{deg p}` for `x ≥ 1`. -/
theorem eval_bound (p : Polynomial ℝ) (x : ℝ) (hx : 1 ≤ x) :
    |p.eval x| ≤ coefficientCost p * x ^ p.natDegree := by
  classical
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  calc
    _ ≤ ∑ n ∈ p.support, |p.coeff n * x ^ n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ p.support, |p.coeff n| * x ^ p.natDegree := by
      apply Finset.sum_le_sum
      intro n hn
      rw [abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hx) n)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hx
            (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hn)))
        (abs_nonneg _)
    _ = (∑ n ∈ p.support, |p.coeff n|) * x ^ p.natDegree := (Finset.sum_mul ..).symm
    _ ≤ coefficientCost p * x ^ p.natDegree :=
      mul_le_mul_of_nonneg_right (by unfold coefficientCost; linarith)
        (pow_nonneg (zero_le_one.trans hx) _)

end Euler.PolynomialCost
