/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

/-!
# Pairings of two combinations of an orthogonal family on an interval

## Motivation

Two functions are expanded in one family that is orthogonal for a weight on an interval, and
no member of the family occurs in both expansions. Is their weighted pairing zero?

## The idea

Yes. The product of the two finite sums is the double sum of the products of their terms. The
integral of a term with two different members vanishes by orthogonality, and a term with one
member twice has the coefficient `a i · a' i = 0`.

## Main results

* `integral_sum_mul_sum_mul_eq_zero_of_orthogonal` (scope: all finite families of continuous
  real functions that are pairwise orthogonal for a continuous weight on an interval, all
  coefficients with `a i · a' i = 0`): `∫ (∑ᵢ aᵢ fᵢ) (∑ⱼ a'ⱼ fⱼ) w = 0`.

## Relations

The integral of the finite sum is `intervalIntegral.integral_finsetSum`. BlowupZoo uses the
lemma for the angular basis of a stored odd field, whose first spherical column does not meet
the later ones (`NavierStokes/Nonuniqueness/Exact/Candidates/OddGramSplit.lean`). Two modules of
that repository expand a product of two finite sums under an integral with a sine weight in
their own proofs (`Ball.integral_sum_mul_sum_mul_sin`, `integral_sum_mul_sq`); they are not
derived from one statement.

## What stays open

The value of the pairing when the coefficients do meet, `∑ᵢ aᵢ a'ᵢ ∫ fᵢ² w`, is not stated.
-/

@[expose] public section

namespace PDE.Analysis

open MeasureTheory Finset

/-- **The pairing of two combinations of an orthogonal family whose coefficients do not meet is
zero.** Let the continuous functions `f i` be pairwise orthogonal on `[x, y]` for the continuous
weight `w`, and let `a i · a' i = 0` for every `i`. Then
`∫ (∑ᵢ aᵢ fᵢ) (∑ⱼ a'ⱼ fⱼ) w = 0`. -/
theorem integral_sum_mul_sum_mul_eq_zero_of_orthogonal {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} {w : ℝ → ℝ} {x y : ℝ} (hf : ∀ i, Continuous (f i)) (hw : Continuous w)
    (horth : ∀ i j, i ≠ j → ∫ t in x..y, f i t * f j t * w t = 0) (a a' : ι → ℝ)
    (h : ∀ i, a i * a' i = 0) :
    ∫ t in x..y, (∑ i, a i * f i t) * (∑ j, a' j * f j t) * w t = 0 := by
  have hc : ∀ i j, Continuous fun t ↦ a i * a' j * (f i t * f j t * w t) := fun i j ↦
    continuous_const.mul (((hf i).mul (hf j)).mul hw)
  have hexp : ∀ t, (∑ i, a i * f i t) * (∑ j, a' j * f j t) * w t =
      ∑ i, ∑ j, a i * a' j * (f i t * f j t * w t) := fun t ↦ by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact sum_congr rfl fun j _ ↦ by ring
  simp only [hexp]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    (continuous_finsetSum _ fun j _ ↦ hc i j).intervalIntegrable _ _]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hc i j).intervalIntegrable _ _]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  by_cases hij : i = j
  · subst hij
    rw [h i, zero_mul]
  · rw [horth i j hij, mul_zero]

end PDE.Analysis
