/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.HeatKernel.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import PDE.Analysis.Calculus.GaussianIntegral.Bounds

/-!
# Gaussian moments for Fourier differentiation

The zeroth, first and second norm moments of a Gaussian are integrable. The first and second
moments are dominated by LeanPDE's `integrable_polynomial_gaussian` with exponent one.
-/


noncomputable section

open MeasureTheory

namespace NavierStokesR3.Comparison

open ProblemStatement

/-- A real Gaussian, regarded as a complex-valued function, is integrable. -/
theorem integrable_complex_gaussian {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ^3 ↦ (Real.exp (-a * ‖x‖ ^ 2) : ℂ)) := by
  simpa only [zero_mul, add_zero, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_pow] using
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (a : ℂ)) (by simpa only [Complex.ofReal_re] using ha) 0 (0 : ℝ^3)

/-- The second norm moment of a Gaussian is integrable. -/
theorem integrable_norm_sq_gaussian {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ^3 ↦ ‖x‖ ^ 2 * Real.exp (-a * ‖x‖ ^ 2)) :=
  (PDE.Analysis.GaussianIntegral.integrable_polynomial_gaussian a ha 1).mono' (by fun_prop)
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity), pow_one]
      gcongr
      linarith)

/-- The first norm moment of a Gaussian is integrable. -/
theorem integrable_norm_gaussian {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ^3 ↦ ‖x‖ * Real.exp (-a * ‖x‖ ^ 2)) :=
  (PDE.Analysis.GaussianIntegral.integrable_polynomial_gaussian a ha 1).mono' (by fun_prop)
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity), pow_one]
      gcongr
      nlinarith [sq_nonneg (‖x‖ - 1 / 2)])

end NavierStokesR3.Comparison
