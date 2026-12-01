/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Cauchy–Schwarz inequality for a weighted integral over an interval

## Motivation

An integral `∫ₐᵇ f g m w` of two continuous functions against a nonnegative weight `w` and a
factor `m` of absolute value at most one occurs whenever a product of two modes is paired with a
bounded function. How large can it be, in terms of the two weighted integrals of `f²` and `g²`?

## The idea

The factor `m` is dropped at the cost of absolute values. For every real `t` the integral of
`(t |f| - |g|)² w` is not negative. It is a quadratic polynomial in `t`, so its discriminant is
not positive, and that is the inequality.

## Main results

* `abs_intervalIntegral_mul_mul_le_sqrt_mul_sqrt` (scope: all `a ⩽ b` and all continuous `f`,
  `g`, `m`, `w` on the line with `w ⩾ 0` and `|m| ⩽ 1` on `[a, b]`):
  `|∫ₐᵇ f g m w| ⩽ √(∫ₐᵇ f² w) √(∫ₐᵇ g² w)`.

## Relations

For two functions in `L²` of a measure PDEAtlas has
`MeasureTheory.abs_integral_mul_le_lpNorm_two_mul_lpNorm_two`, with the norms of `Lp`, and
`MeasureTheory.abs_integral_mul_le_weighted_sqrt` for a weight and its reciprocal. The statement
here is a case of the first, for the restricted measure and the functions `f m √w` and `g √w`.
It is the form for interval integrals of continuous functions, with no `Lp` space in the
statement, and it is proved directly from the discriminant. It is
used for the angular integrals of two Bessel fields
(`NavierStokes.Nonuniqueness.Exact.Expansion.abs_angularIntegral_le_sqrt_mul_sqrt`).

## What stays open

The statement asks for continuity on the whole line and for a continuous weight; interval
integrability of the three products would be enough.
-/

@[expose] public section

open MeasureTheory Set

namespace PDE.Analysis

/-- **The Cauchy–Schwarz inequality for a weighted interval integral.** For `a ⩽ b` and
continuous `f`, `g`, `m`, `w` with `w ⩾ 0` and `|m| ⩽ 1` on `[a, b]`,
`|∫ₐᵇ f g m w| ⩽ √(∫ₐᵇ f² w) √(∫ₐᵇ g² w)`. The proof uses the discriminant of the quadratic
polynomial `t ↦ ∫ₐᵇ (t |f| - |g|)² w`. -/
theorem abs_intervalIntegral_mul_mul_le_sqrt_mul_sqrt {a b : ℝ} (hab : a ≤ b) {f g m w : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hm : Continuous m) (hw : Continuous w)
    (hw0 : ∀ x ∈ Icc a b, 0 ≤ w x) (hm1 : ∀ x ∈ Icc a b, |m x| ≤ 1) :
    |∫ x in a..b, f x * g x * m x * w x| ≤
      √(∫ x in a..b, f x * f x * w x) * √(∫ x in a..b, g x * g x * w x) := by
  set F := ∫ x in a..b, f x * f x * w x with hF
  set G := ∫ x in a..b, g x * g x * w x with hG
  set J := ∫ x in a..b, |f x| * |g x| * w x with hJ
  have hcF : Continuous fun x ↦ f x * f x * w x := (hf.mul hf).mul hw
  have hcG : Continuous fun x ↦ g x * g x * w x := (hg.mul hg).mul hw
  have hcJ : Continuous fun x ↦ |f x| * |g x| * w x := (hf.abs.mul hg.abs).mul hw
  have hF0 : 0 ≤ F := intervalIntegral.integral_nonneg hab fun x hx ↦
    mul_nonneg (mul_self_nonneg _) (hw0 x hx)
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hab fun x hx ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hw0 x hx)
  -- the integral is at most `J`
  have hIJ : |∫ x in a..b, f x * g x * m x * w x| ≤ J := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    refine intervalIntegral.integral_mono_on hab
      ((((hf.mul hg).mul hm).mul hw).abs.intervalIntegrable _ _) (hcJ.intervalIntegrable _ _)
      fun x hx ↦ ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hw0 x hx)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hm1 x hx)) (hw0 x hx)
  -- the quadratic `F t² - 2 J t + G` is nonnegative
  have hquad : ∀ t : ℝ, 0 ≤ F * (t * t) + -(2 * J) * t + G := by
    intro t
    have h : ∫ x in a..b, (t * |f x| - |g x|) ^ 2 * w x = F * (t * t) + -(2 * J) * t + G := by
      have e : ∀ x, (t * |f x| - |g x|) ^ 2 * w x =
          t * t * (f x * f x * w x) - 2 * t * (|f x| * |g x| * w x) + g x * g x * w x := by
        intro x
        have h1 : |f x| * |f x| = f x * f x := abs_mul_abs_self _
        have h2 : |g x| * |g x| = g x * g x := abs_mul_abs_self _
        calc (t * |f x| - |g x|) ^ 2 * w x
            = t * t * (|f x| * |f x| * w x) - 2 * t * (|f x| * |g x| * w x) +
                |g x| * |g x| * w x := by ring
          _ = _ := by rw [h1, h2]
      have i1 : IntervalIntegrable (fun x ↦ t * t * (f x * f x * w x)) volume a b :=
        (continuous_const.mul hcF).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun x ↦ 2 * t * (|f x| * |g x| * w x)) volume a b :=
        (continuous_const.mul hcJ).intervalIntegrable _ _
      have i3 : IntervalIntegrable (fun x ↦ g x * g x * w x) volume a b :=
        hcG.intervalIntegrable _ _
      have i12 : IntervalIntegrable
          (fun x ↦ t * t * (f x * f x * w x) - 2 * t * (|f x| * |g x| * w x)) volume a b :=
        i1.sub i2
      simp only [e]
      rw [intervalIntegral.integral_add i12 i3, intervalIntegral.integral_sub i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [← h]
    exact intervalIntegral.integral_nonneg hab fun x hx ↦ mul_nonneg (sq_nonneg _) (hw0 x hx)
  have hdisc := discrim_le_zero hquad
  have hJ2 : J ^ 2 ≤ F * G := by
    rw [discrim] at hdisc
    nlinarith
  calc |∫ x in a..b, f x * g x * m x * w x| ≤ J := hIJ
    _ = |J| := (abs_of_nonneg hJ0).symm
    _ ≤ √(F * G) := Real.abs_le_sqrt hJ2
    _ = √F * √G := Real.sqrt_mul hF0 G

end PDE.Analysis
