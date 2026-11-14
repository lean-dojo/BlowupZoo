/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Comparing a positive quadratic root with trial values

For a quadratic with nonnegative leading coefficient and negative constant term,
the sign at any nonnegative trial value determines which side of its positive
root the trial lies on. This avoids repeatedly estimating the quadratic formula
when only a bracket for the root is needed. We also bound the slope at the root below by `δ`
when `δ² ≤ -4ac`, and bound by implicit differentiation the derivative of a root that depends on
a parameter.
-/

public section

namespace Core.QuadraticRoot

variable {a b c r x : ℝ}

/-- Factoring out a known root `r`: `ax² + bx + c = (x - r)(ax + ar + b)`. -/
private theorem quadratic_eq_sub_mul (hroot : a * r ^ 2 + b * r + c = 0) (x : ℝ) :
    a * x ^ 2 + b * x + c = (x - r) * (a * x + a * r + b) := by linarith

/-- When `a ≥ 0`, `c < 0` and `r > 0` is a root, the cofactor `ax + ar + b` is
positive for every `x ≥ 0`. -/
private theorem factor_pos (ha : 0 ≤ a) (hc : c < 0) (hr : 0 < r)
    (hroot : a * r ^ 2 + b * r + c = 0) (hx : 0 ≤ x) :
    0 < a * x + a * r + b := by
  have hs : 0 < a * r + b := by nlinarith
  linarith only [hs, mul_nonneg ha hx]

/-- A nonnegative trial value lies below the positive root exactly when its residual is negative. -/
theorem lt_root_iff (ha : 0 ≤ a) (hc : c < 0) (hr : 0 < r)
    (hroot : a * r ^ 2 + b * r + c = 0) (hx : 0 ≤ x) :
    x < r ↔ a * x ^ 2 + b * x + c < 0 := by
  rw [quadratic_eq_sub_mul hroot]
  simpa only [zero_mul, sub_neg] using
    (mul_lt_mul_iff_left₀ (b := x - r) (c := (0 : ℝ))
      (factor_pos ha hc hr hroot hx)).symm

/-- A positive residual places a nonnegative trial value above the positive root. -/
theorem root_lt_iff (ha : 0 ≤ a) (hc : c < 0) (hr : 0 < r)
    (hroot : a * r ^ 2 + b * r + c = 0) (hx : 0 ≤ x) :
    r < x ↔ 0 < a * x ^ 2 + b * x + c := by
  rw [quadratic_eq_sub_mul hroot, mul_pos_iff_of_pos_right (factor_pos ha hc hr hroot hx)]
  exact sub_pos.symm

/-- If `δ² ≤ -4ac`, then the slope `2ar + b` at the positive root is at least `δ`.
At a root the squared slope is the discriminant `b² - 4ac`. -/
theorem slope_lower_bound {δ : ℝ} (ha : 0 ≤ a) (hc : c < 0) (hr : 0 < r)
    (hroot : a * r ^ 2 + b * r + c = 0) (hδ : δ ^ 2 ≤ -4 * a * c) :
    δ ≤ 2 * a * r + b := by
  have hpos := factor_pos ha hc hr hroot hr.le
  have hsq : (2 * a * r + b) ^ 2 = b ^ 2 - 4 * a * c := by nlinarith
  nlinarith only [hpos, hsq, hδ, sq_nonneg b]

/-- Implicit differentiation of a root. If `r` depends on a parameter and the
differentiated equation `(2ar + b) ṙ + ḃ r + ċ = 0` holds with slope at least `δ > 0`,
then `|ṙ| ≤ (B R + C) / δ` whenever `|ḃ| ≤ B`, `|ċ| ≤ C` and `|r| ≤ R`.
The radius bound allows either sign of the root. -/
theorem abs_implicit_derivative_le {dr db dc δ R B C : ℝ}
    (hR : |r| ≤ R) (hδ : 0 < δ) (hslope : δ ≤ 2 * a * r + b)
    (hB : |db| ≤ B) (hC : |dc| ≤ C)
    (hidentity : (2 * a * r + b) * dr + db * r + dc = 0) :
    |dr| ≤ (B * R + C) / δ := by
  have hslope0 : 0 ≤ 2 * a * r + b := hδ.le.trans hslope
  have heq : (2 * a * r + b) * dr = -(db * r + dc) := by linarith only [hidentity]
  have hbound : (2 * a * r + b) * |dr| ≤ |db| * |r| + |dc| := by
    calc
      _ = |(2 * a * r + b) * dr| := by rw [abs_mul, abs_of_nonneg hslope0]
      _ = |db * r + dc| := by rw [heq, abs_neg]
      _ ≤ |db * r| + |dc| := abs_add_le _ _
      _ = _ := by rw [abs_mul]
  apply (le_div_iff₀ hδ).mpr
  have hupper := mul_le_mul hB hR (abs_nonneg r) ((abs_nonneg db).trans hB)
  have hlower := mul_le_mul_of_nonneg_right hslope (abs_nonneg dr)
  nlinarith only [hbound, hupper, hlower, hC]

end Core.QuadraticRoot
