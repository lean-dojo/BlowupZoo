/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Positivity
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Diophantine bounds for the torus directions

The eigenvectors `v_r = (1, -b_g)` and `v_t = (b_g, 1)` of `J_g` in (6.2), with `b_g = √2 - 1`,
satisfy the small-divisor bound (6.7): for every nonzero `n = (m, n) ∈ ℤ²`,
`|v_r · n|, |v_t · n| ≥ (1/6)/(1 + |n|)`. As in the proof after (6.7), each symbol is a
quadratic integer `p + q√2`; its product with the conjugate `p - q√2` is the nonzero integer
`p² - 2q²` (by irrationality of `√2`), and the conjugate is at most `3(|m| + |n|)`. The
reciprocal bounds `|1/(v · n)| ≤ 6(1 + |n|)` are the finite derivative loss of the inverse
directional operators, (8.10) in the proof of Lemma 8.2 and (8.19) in Lemma 8.6.

## Main definitions

* `radialSymbol`, `timeSymbol`: the symbols `v_r · n` and `v_t · n`.
* `frequencyLength`: the Euclidean length `|n|`.
* `coveringFrequency`: the matrix `J_g` acting on a frequency.

## Main results

* `radialSymbol_ne_zero`, `timeSymbol_ne_zero`: the symbols vanish only at `n = 0`.
* `radial_reciprocal_bound`, `time_reciprocal_bound`: the bound (6.7).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.1: the small-divisor bound (6.7) for the eigenvectors of equation (6.2).
-/

public section

noncomputable section

namespace NavierStokes.DiophantineGraph

/-- The quadratic integer `p + q√2`. -/
@[expose] def quadraticForm (p q : ℤ) : ℝ := (p : ℝ) + Real.sqrt 2 * (q : ℝ)

/-- Its algebraic norm `p² - 2q²`. -/
def integerNorm (p q : ℤ) : ℤ := p ^ 2 - 2 * q ^ 2

/-- `p + q√2 ≠ 0` unless `p = q = 0`, since `√2` is irrational. -/
private theorem quadraticForm_ne_zero (p q : ℤ) (hpq : p ≠ 0 ∨ q ≠ 0) :
    quadraticForm p q ≠ 0 := by
  by_cases hq : q = 0
  · have hp : p ≠ 0 := hpq.resolve_right (not_not.mpr hq)
    simpa [quadraticForm, hq] using hp
  · exact ((irrational_sqrt_two.mul_intCast hq).intCast_add p).ne_zero

/-- `(p + q√2)(p - q√2) = p² - 2q²`. -/
private theorem conjugate_product (p q : ℤ) :
    quadraticForm p q * quadraticForm p (-q) = (integerNorm p q : ℝ) := by
  simp only [quadraticForm, integerNorm, Int.cast_neg, Int.cast_sub,
    Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
  nlinarith [congrArg (fun x : ℝ ↦ x * (q : ℝ) ^ 2) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))]

/-- The algebraic norm `p² - 2q²` is a nonzero integer unless `p = q = 0`, so its absolute value
is at least one. -/
theorem conjugate_product_lower (p q : ℤ) (hpq : p ≠ 0 ∨ q ≠ 0) :
    1 ≤ |quadraticForm p q| * |quadraticForm p (-q)| := by
  have hne : integerNorm p q ≠ 0 := by
    rw [← Int.cast_ne_zero (α := ℝ), ← conjugate_product]
    exact mul_ne_zero (quadraticForm_ne_zero p q hpq)
      (quadraticForm_ne_zero p (-q) (hpq.imp_right neg_ne_zero.mpr))
  rw [← abs_mul, conjugate_product]
  exact_mod_cast Int.one_le_abs hne

/-- The symbol `v_r · (m, n) = (m + n) - n√2`. -/
@[expose] def radialSymbol (m n : ℤ) : ℝ := quadraticForm (m + n) (-n)

/-- The symbol `v_t · (m, n) = (n - m) + m√2`. -/
@[expose] def timeSymbol (m n : ℤ) : ℝ := quadraticForm (n - m) m

/-- The conjugate `(m + n) + n√2` of the radial symbol. -/
def radialConjugate (m n : ℤ) : ℝ := quadraticForm (m + n) n

/-- The conjugate `(n - m) - m√2` of the time symbol. -/
def timeConjugate (m n : ℤ) : ℝ := quadraticForm (n - m) (-m)

/-- `v_r · (m, n) = m + (1 - √2) n`. -/
theorem radialSymbol_formula (m n : ℤ) :
    radialSymbol m n = (m : ℝ) + (1 - Real.sqrt 2) * (n : ℝ) := by cas

/-- `v_t · (m, n) = (√2 - 1) m + n`. -/
theorem timeSymbol_formula (m n : ℤ) :
    timeSymbol m n = (Real.sqrt 2 - 1) * (m : ℝ) + (n : ℝ) := by cas

/-- For `(m, n) ≠ 0`, the radial symbol times its conjugate is at least `1` in absolute value. -/
private theorem radial_product_lower (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    1 ≤ |radialSymbol m n| * |radialConjugate m n| := by
  have hpq : m + n ≠ 0 ∨ -n ≠ 0 := by omega
  simpa only [radialSymbol, radialConjugate, neg_neg] using
    conjugate_product_lower (m + n) (-n) hpq

/-- For `(m, n) ≠ 0`, the time symbol times its conjugate is at least `1` in absolute value. -/
private theorem time_product_lower (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    1 ≤ |timeSymbol m n| * |timeConjugate m n| := by
  have hpq : n - m ≠ 0 ∨ m ≠ 0 := by omega
  exact conjugate_product_lower (n - m) m hpq

/-- The `ℓ¹` length `|m| + |n|`. -/
private def frequencyL1 (m n : ℤ) : ℝ := |(m : ℝ)| + |(n : ℝ)|

/-- The Euclidean length `|n| = √(m² + n²)`. -/
@[expose] def frequencyLength (m n : ℤ) : ℝ := Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)

/-- `|x + (1 + √2) y| ≤ 3(|x| + |y|)`, the bound on both conjugate symbols. -/
private theorem conjugate_le (x y : ℝ) : |x + (1 + Real.sqrt 2) * y| ≤ 3 * (|x| + |y|) := by
  have h := abs_add_le x ((1 + Real.sqrt 2) * y)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + Real.sqrt 2)] at h
  have h2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  nlinarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg y), abs_nonneg x]

/-- `v_r · n ≠ 0` for `n ≠ 0`. -/
theorem radialSymbol_ne_zero (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) : radialSymbol m n ≠ 0 :=
  fun hz ↦ absurd (radial_product_lower m n hmn) (by simp [hz])

/-- `v_t · n ≠ 0` for `n ≠ 0`. -/
theorem timeSymbol_ne_zero (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) : timeSymbol m n ≠ 0 :=
  fun hz ↦ absurd (time_product_lower m n hmn) (by simp [hz])

/-- A symbol whose product with a conjugate of size `3(|m| + |n|)` is at least one satisfies
`|1/s| ≤ 6(1 + |n|)`. -/
private theorem reciprocal_le {s c : ℝ} {m n : ℤ} (hp : 1 ≤ |s| * |c|)
    (hc : |c| ≤ 3 * frequencyL1 m n) : |1 / s| ≤ 6 * (1 + frequencyLength m n) := by
  have hs : 0 < |s| := abs_pos.mpr fun hz ↦ by simp [hz] at hp; linarith
  have hb : |c| ≤ 6 * (1 + frequencyLength m n) := by
    have hsq : frequencyLength m n ^ 2 = (m : ℝ) ^ 2 + (n : ℝ) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have h0 : 0 ≤ frequencyLength m n := Real.sqrt_nonneg _
    have hm : |(m : ℝ)| ≤ frequencyLength m n := by
      apply (sq_le_sq₀ (abs_nonneg _) h0).mp
      rw [sq_abs, hsq]
      nlinarith [sq_nonneg (n : ℝ)]
    have hn : |(n : ℝ)| ≤ frequencyLength m n := by
      apply (sq_le_sq₀ (abs_nonneg _) h0).mp
      rw [sq_abs, hsq]
      nlinarith [sq_nonneg (m : ℝ)]
    unfold frequencyL1 at hc
    linarith
  rw [abs_div, abs_one, div_le_iff₀ hs]
  nlinarith [mul_le_mul_of_nonneg_left hb hs.le]

/-- (6.7) for `v_r`: `|1/(v_r · n)| ≤ 6(1 + |n|)`. -/
theorem radial_reciprocal_bound (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    |1 / radialSymbol m n| ≤ 6 * (1 + frequencyLength m n) := by
  refine reciprocal_le (radial_product_lower m n hmn) ?_
  have h : radialConjugate m n = (m : ℝ) + (1 + Real.sqrt 2) * (n : ℝ) := by
    simp only [radialConjugate, quadraticForm, Int.cast_add]
    ring
  rw [h]
  exact conjugate_le _ _

/-- (6.7) for `v_t`: `|1/(v_t · n)| ≤ 6(1 + |n|)`. -/
theorem time_reciprocal_bound (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    |1 / timeSymbol m n| ≤ 6 * (1 + frequencyLength m n) := by
  refine reciprocal_le (time_product_lower m n hmn) ?_
  have h : timeConjugate m n = (n : ℝ) + (1 + Real.sqrt 2) * (-(m : ℝ)) := by cas
  rw [h, frequencyL1, add_comm |(m : ℝ)|, ← abs_neg (m : ℝ)]
  exact conjugate_le _ _

/-- The matrix `J_g = [[3,1],[1,5]]` of (6.2) acting on a frequency (`J_g` is symmetric, so
this is also its transpose). -/
@[expose] def coveringFrequency (k : ℤ × ℤ) : ℤ × ℤ :=
  (3 * k.1 + k.2, k.1 + 5 * k.2)

end NavierStokes.DiophantineGraph
