module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-!
# The two signs of a normalized coefficient history

## Motivation
When does a nominal signed-history receipt control a relaxed cylinder?

## The idea
A polynomial consisting only of its linear and quadratic terms is a positive combination of
its two normalized endpoint values.

## Main results
* `norm_linear_quadratic_le_of_endpoints` (all): two nominal prices control a relaxed ray.

## Relations
Uses `norm_add_le` and `norm_smul`.

## What stays open
Symmetry of a numerical enclosure is not symmetry of the space of solutions.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

/-- Two signed nominal prices bound every larger zero-constant quadratic ray. The endpoint
coefficients are nonnegative and sum to the square of the dilation. -/
theorem norm_linear_quadratic_le_of_endpoints {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (odd even : E) {radius cap : ℝ} (large : 1 ≤ radius)
    (plus : ‖odd + even‖ ≤ cap) (minus : ‖-odd + even‖ ≤ cap) :
    ‖radius • odd + radius ^ 2 • even‖ ≤ radius ^ 2 * cap := by
  let upper := (radius ^ 2 + radius) / 2
  let lower := (radius ^ 2 - radius) / 2
  have hu : 0 ≤ upper := by dsimp [upper]; positivity
  have hl : 0 ≤ lower := by
    dsimp [lower]
    nlinarith [mul_nonneg (sub_nonneg.mpr large) (show 0 ≤ radius by linarith)]
  have diff : upper - lower = radius := by dsimp [upper, lower]; ring
  have sum : upper + lower = radius ^ 2 := by dsimp [upper, lower]; ring
  have split : upper • (odd + even) + lower • (-odd + even) =
      radius • odd + radius ^ 2 • even := by
    rw [← sum, ← diff]
    simp only [smul_add, sub_smul, add_smul, smul_neg]
    abel
  rw [← split]
  calc
    _ ≤ ‖upper • (odd + even)‖ + ‖lower • (-odd + even)‖ := norm_add_le _ _
    _ ≤ upper * cap + lower * cap := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu, abs_of_nonneg hl]
      exact add_le_add (mul_le_mul_of_nonneg_left plus hu) (mul_le_mul_of_nonneg_left minus hl)
    _ = _ := by rw [← add_mul, sum]

end PDE.Analysis
