module

public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Loss in the absolute value under a bounded perturbation

## Motivation
How much can moving an increment toward zero decrease its absolute value?

## The idea
Move toward zero until either the budget or the initial magnitude is exhausted.

## Main results
* `isGreatest_abs_loss` (all): the exact one-sided loss for a symmetric error interval.

## Relations
The right logarithmic derivative of a gap weight uses this loss at a zero coordinate.

## What stays open
The formula alone gives no corresponding improvement for an absolute error.
-/

@[expose] public section

namespace PDE.Analysis

/-- The greatest decrease of the absolute value uses the perturbation pointing toward zero. -/
theorem isGreatest_abs_loss (d : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    IsGreatest {y | ∃ e : ℝ, |e| ≤ b ∧ y = |d| - |d + e|} (min |d| b) := by
  constructor
  · by_cases hd : |d| ≤ b
    · exact ⟨-d, by simpa using hd, by simp [min_eq_left hd]⟩
    · rw [min_eq_right (le_of_not_ge hd)]
      rcases le_or_gt 0 d with hp | hn
      · rw [abs_of_nonneg hp] at hd
        exact ⟨-b, by simp [abs_of_nonneg hb], by rw [abs_of_nonneg hp,
          abs_of_nonneg (by linarith : 0 ≤ d + -b)]; ring⟩
      · rw [abs_of_neg hn] at hd
        exact ⟨b, by simp [abs_of_nonneg hb], by rw [abs_of_neg hn,
          abs_of_nonpos (by linarith : d + b ≤ 0)]; ring⟩
  · rintro y ⟨e, he, rfl⟩
    refine le_min (sub_le_self _ (abs_nonneg _)) ?_
    have h := abs_sub (d + e) e
    rw [add_sub_cancel_right] at h
    linarith

end PDE.Analysis
