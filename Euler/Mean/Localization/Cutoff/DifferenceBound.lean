/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

public import Euler.Mean.Boundary.Difference
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Bounds for cutoff difference quotients

Difference quotients of a cutoff are again cutoffs, supported in the ball of radius `R + 1` when
the step is at most one. Their cutoff bound, the norm controlling the boundary operator, is
uniform in the step and given by `cutoffDifferenceConstant` from the first and second derivative
bounds of the cutoff.

## Main definitions

* `cutoffDifferenceConstant`: the uniform bound on difference quotients of a cutoff.

## Main results

* `differenceQuotient_support`: support of difference quotients for steps of length at most one.
* `lpNorm_le_bound_volume`: the Lp norm of a bounded function supported on a finite-measure set.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerMeanCutoffCurl
open scoped ContDiff ENNReal

/-- If `|f| ≤ C` and `f` vanishes off a set `K` of finite measure, then `‖f‖_p ≤ C vol(K)^{1/p}`. -/
theorem lpNorm_le_bound_volume {E : Type*} [NormedAddCommGroup E]
    (f : ℝ^3 → E) (hf : AEStronglyMeasurable f volume) (K : Set ℝ^3)
    (hK : volume K ≠ (∞ : ℝ≥0∞)) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖f x‖ ≤ C) (hzero : ∀ x ∉ K, f x = 0) (p : ℝ≥0∞) :
    lpNorm f p volume ≤ C * (volume K).toReal ^ (1 / p.toReal) := by
  have he : eLpNorm f p volume ≤ ENNReal.ofReal C * volume K ^ (1 / p.toReal) := by
    calc
      _ ≤ eLpNorm ((toMeasurable volume K).indicator (fun _ : ℝ^3 ↦ C)) p volume := by
        apply eLpNorm_mono hf
        intro x
        by_cases hx : x ∈ toMeasurable volume K
        · simpa only [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg hC] using hbound x
        · have hxK : x ∉ K := fun hxK ↦ hx (subset_toMeasurable volume K hxK)
          simp only [Set.indicator_of_notMem hx, hzero x hxK, norm_zero, le_refl]
      _ ≤ _ := by
        simpa only [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hC, measure_toMeasurable] using
          (eLpNorm_indicator_const_le (μ := (volume : Measure ℝ^3))
            C p (measurableSet_toMeasurable volume K).nullMeasurableSet)
  have hfinite : ENNReal.ofReal C * volume K ^ (1 / p.toReal) ≠ (∞ : ℝ≥0∞) := by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK)
  have H := ENNReal.toReal_mono hfinite he
  simpa only [toReal_eLpNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    ENNReal.toReal_rpow] using H

/-- The derivative of a difference quotient of a cutoff is the difference quotient of its
derivative. -/
theorem differenceQuotient_fderiv (χ : Cutoff) (a : ℝ^3) (h : ℝ) (x : ℝ^3) :
    fderiv ℝ (χ.differenceQuotient a h).field x =
      h⁻¹ • (fderiv ℝ χ.field (x+h•a) - fderiv ℝ χ.field x) := by
  change fderiv ℝ (h⁻¹ • ((χ.translate (h•a)).field - χ.field)) x = _
  rw [fderiv_const_smul (f := (χ.translate (h•a)).field - χ.field)
      (((χ.translate (h•a)).smooth.sub χ.smooth).differentiable (by simp) x) h⁻¹,
    fderiv_sub (f := (χ.translate (h•a)).field) (g := χ.field)
      ((χ.translate (h•a)).smooth.differentiable (by simp) x)
      (χ.smooth.differentiable (by simp) x)]
  change h⁻¹ • (fderiv ℝ (fun y ↦ χ.field (y+h•a)) x - fderiv ℝ χ.field x) = _
  rw [fderiv_comp_add_right]

/-- For steps of length at most one, difference quotients of a cutoff supported in `B_R` are
supported in `B_{R+1}`. -/
theorem differenceQuotient_support (χ : Cutoff) (R : ℝ)
    (hsupport : tsupport χ.field ⊆ Metric.closedBall (0 : ℝ^3) R)
    (a : ℝ^3) (h : ℝ) (hstep : ‖h • a‖ ≤ 1) :
    tsupport (χ.differenceQuotient a h).field ⊆ Metric.closedBall (0 : ℝ^3) (R+1) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hn
  have hxlarge : R+1 < ‖x‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hn
  have hxout : x ∉ tsupport χ.field := by
    intro ht
    have ht' := hsupport ht
    simp only [Metric.mem_closedBall, dist_zero_right] at ht'
    linarith
  have hyout : x+h•a ∉ tsupport χ.field := by
    intro ht
    have ht' := hsupport ht
    simp only [Metric.mem_closedBall, dist_zero_right] at ht'
    have htriangle := norm_sub_le (x+h•a) (h•a)
    rw [add_sub_cancel_right] at htriangle
    linarith
  have hzero : (χ.differenceQuotient a h).field x = 0 := by
    rw [Cutoff.differenceQuotient_field, image_eq_zero_of_notMem_tsupport hxout,
      image_eq_zero_of_notMem_tsupport hyout, sub_self, mul_zero]
  exact hx hzero

/-- The uniform bound `3 C_curl (M₁ + M₂ vol(B_{R+1})^{1/3})` on the cutoff norm of difference
quotients. -/
@[expose] def cutoffDifferenceConstant (R M₁ M₂ : ℝ) : ℝ :=
  3 * cutoffCurlConstant *
    (M₁ + M₂ * (volume (Metric.closedBall (0 : ℝ^3) (R+1))).toReal ^ (1/3 : ℝ))

end EulerMeanBoundary
