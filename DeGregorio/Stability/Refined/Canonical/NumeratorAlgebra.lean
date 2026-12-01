/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Boundary
import CAS.CEGA
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Scalar inequalities for the refined numerator domains

The four estimates combine endpoint cancellation or a bulk-density bound with
a reserve floor. They use only the rational constants chosen for the canonical
interval. Their role is integrability, not a numerical bound for the Gram matrix.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open Set _root_.DeGregorio.LinearStability

private theorem leftDenominator_le {x : ℝ} (hx : x ∈ Icc (1 / 800 : ℝ) 10) :
    Refined.leftDenominator x ≤ 10 ^ 20 := by
  unfold Refined.leftDenominator
  cega

/-- The origin cancellation and inverse-fourth floor bound the left numerator. -/
theorem left_numerator_sq_le_of_origin {x a W : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10)
    (ha : |x ^ 2 * a| ≤ 1) (hfloor : (1 / 7 : ℝ) / x ^ 4 ≤ W) :
    (x * a) ^ 2 ≤ 700 * W := by
  have hA := (sq_le_one_iff_abs_le_one _).mpr ha
  have hf := (div_le_iff₀ (pow_pos hx.1 4)).mp hfloor
  have hx2 : x ^ 2 ≤ 100 := by nlinarith [hx.1, hx.2]
  apply (mul_le_mul_iff_left₀ (pow_pos hx.1 4)).mp
  have he : (x * a) ^ 2 * x ^ 4 = (x ^ 2 * a) ^ 2 * x ^ 2 := by cas
  rw [he]
  calc
    (x ^ 2 * a) ^ 2 * x ^ 2 ≤ 1 * x ^ 2 :=
      mul_le_mul_of_nonneg_right hA (sq_nonneg x)
    _ ≤ 100 := by simpa using hx2
    _ ≤ 700 * W * x ^ 4 := by nlinarith

/-- Away from the origin the left Young density controls its boundary numerator. -/
theorem left_numerator_sq_le_of_bulk {x a W : ℝ}
    (hx : x ∈ Icc (1 / 800 : ℝ) 10) (hW : 0 ≤ W)
    (hbulk : a ^ 2 / Refined.leftDenominator x ≤ 14 * W) :
    (x * a) ^ 2 ≤ 10 ^ 24 * W := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hx2 : x ^ 2 ≤ 100 := by nlinarith [hx.2]
  have hd := (div_le_iff₀ (Refined.leftDenominator_pos hx0.ne')).mp hbulk
  have hden := leftDenominator_le hx
  have hA : a ^ 2 ≤ (14 * 10 ^ 20) * W := by
    calc
      a ^ 2 ≤ 14 * W * Refined.leftDenominator x := hd
      _ ≤ 14 * W * 10 ^ 20 :=
        mul_le_mul_of_nonneg_left hden (by positivity)
      _ = _ := by cas
  rw [mul_pow]
  calc
    x ^ 2 * a ^ 2 ≤ 100 * ((14 * 10 ^ 20) * W) :=
      mul_le_mul hx2 hA (sq_nonneg _) (by positivity)
    _ ≤ 10 ^ 24 * W := by nlinarith

/-- The endpoint cancellation and constant floor control the right numerator. -/
theorem right_numerator_sq_le_of_endpoint {x a W : ℝ}
    (hx : (3999 / 400 : ℝ) ≤ x)
    (ha : |(10 - x) * (x ^ 2 * a)| ≤ 10) (hfloor : (1 / 35000 : ℝ) ≤ W) :
    ((x - 10) * a) ^ 2 ≤ 1000000 * W := by
  have hsq : ((10 - x) * (x ^ 2 * a)) ^ 2 ≤ 100 := by
    simpa only [sq_abs, show (10 : ℝ) ^ 2 = 100 by norm_num] using
      (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 10)).mpr ha
  have hx4 : 100 ≤ x ^ 4 := by
    have hx2 : 10 ≤ x ^ 2 := by nlinarith
    nlinarith [sq_nonneg (x ^ 2 - 10)]
  have hid : ((10 - x) * (x ^ 2 * a)) ^ 2 =
      ((x - 10) * a) ^ 2 * x ^ 4 := by cas
  rw [hid] at hsq
  have hn : ((x - 10) * a) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ((x - 10) * a)]
  linarith

/-- Away from the endpoint one power of its distance may be removed from the bulk square. -/
theorem right_numerator_sq_le_of_bulk {x a W : ℝ}
    (hx : x ≤ (3999 / 400 : ℝ)) (hW : 0 ≤ W)
    (hbulk : ((x - 10) ^ 2 * a) ^ 2 ≤ (189 / 50 : ℝ) * W) :
    ((x - 10) * a) ^ 2 ≤ 1000000 * W := by
  have hr2 : (1 / 160000 : ℝ) ≤ (x - 10) ^ 2 := by
    have hr : (1 / 400 : ℝ) ≤ 10 - x := by linarith
    nlinarith [sq_nonneg (10 - x - 1 / 400)]
  have hid : ((x - 10) ^ 2 * a) ^ 2 =
      ((x - 10) * a) ^ 2 * (x - 10) ^ 2 := by cas
  rw [hid] at hbulk
  have hn := mul_le_mul_of_nonneg_left hr2 (sq_nonneg ((x - 10) * a))
  nlinarith

end DeGregorio.Stability.Refined.Canonical
