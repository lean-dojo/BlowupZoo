/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant.Algebra

/-! # Regularized logarithmic kernels for the two moment integrals

Factoring out the normalized profile denominator leaves two fixed smooth
kernels on `(-10, 10)`. Their midpoint quadrature can be certified independently
of the spline and its slope uncertainty. The right endpoint is treated by its
singular-weight floor, so no logarithm is evaluated at ten.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments

open Profiles Majorant Set _root_.DeGregorio.LinearStability.VelocityMoments

/-- The logarithm shared by both trace kernels. -/
def traceLog (x : ℝ) : ℝ := Real.log ((10 + x) / (10 - x))

/-- The regularized origin moment kernel, with the common factor `S/π²` removed. -/
def originKernel (x : ℝ) : ℝ :=
  10 * x ^ 2 * (10 - x) ^ 2 * (10 + x) * (x * traceLog x - 20) ^ 2 /
    kernelPolynomial x

/-- The regularized endpoint moment kernel, with the common factor `S/π²` removed. -/
def endpointKernel (x : ℝ) : ℝ :=
  10 * x ^ 4 * ((10 - x) * (10 + x) * traceLog x + 20 * x) ^ 2 /
    ((10 + x) * kernelPolynomial x)

/-- The origin moment density uses the normalized canonical denominator. -/
theorem origin_density_eq {x : ℝ} (hx : x ∈ Ioo 0 10) :
    (gc 10 x + g0 x) ^ 2 / weight x =
      normalizedDenominator x / Real.pi ^ 2 * originKernel x := by
  rw [weight_eq_normalized hx]
  unfold gc g0 originKernel traceLog
  have hne := And.intro hx.1.ne' (And.intro (sub_pos.mpr hx.2).ne'
    (And.intro (kernelPolynomial_pos x).ne'
      (And.intro (normalizedDenominator_pos hx).ne' Real.pi_ne_zero)))
  have hy : 10 + x ≠ 0 := by linarith only [hx.1]
  generalize kernelPolynomial x = n at *
  generalize normalizedDenominator x = s at *
  generalize Real.log ((10 + x) / (10 - x)) = l
  cas using And.intro hne hy

/-- The reflected moment density has the same normalized denominator. -/
theorem endpoint_density_eq {x : ℝ} (hx : x ∈ Ioo 0 10) :
    (gc 10 x + gL 10 x) ^ 2 / weight x =
      normalizedDenominator x / Real.pi ^ 2 * endpointKernel x := by
  rw [weight_eq_normalized hx]
  unfold gc gL endpointKernel traceLog
  have hne := And.intro hx.1.ne' (And.intro (sub_pos.mpr hx.2).ne'
    (And.intro (kernelPolynomial_pos x).ne'
      (And.intro (normalizedDenominator_pos hx).ne' Real.pi_ne_zero)))
  have hy : 10 + x ≠ 0 := by linarith only [hx.1]
  have hz : (10 : ℝ) ^ 2 - x ^ 2 ≠ 0 := by
    nlinarith only [hx.1, hx.2, sq_nonneg (10 - x)]
  generalize kernelPolynomial x = n at *
  generalize normalizedDenominator x = s at *
  generalize Real.log ((10 + x) / (10 - x)) = l
  cas using And.intro hne (And.intro hy hz)

/-- The origin kernel is nonnegative on the support. -/
theorem originKernel_nonneg {x : ℝ} (hx : x ∈ Icc 0 10) : 0 ≤ originKernel x := by
  unfold originKernel
  have hn := (kernelPolynomial_pos x).le
  have hy : 0 ≤ 10 + x := by linarith only [hx.1]
  positivity

/-- The endpoint kernel is nonnegative on the support. -/
theorem endpointKernel_nonneg {x : ℝ} (hx : x ∈ Icc 0 10) : 0 ≤ endpointKernel x := by
  unfold endpointKernel
  have hn := (kernelPolynomial_pos x).le
  have hy : 0 ≤ 10 + x := by linarith only [hx.1]
  positivity

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments
