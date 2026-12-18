/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Fourier.ComparisonSetup

/-!
# Fourier conjugation and Parseval on Schwartz functions

These identities concern the ordinary Fourier integral on Euclidean space. Parseval's identity is
Mathlib's Plancherel theorem `SchwartzMap.integral_norm_sq_fourier`, read on the underlying
functions; no extension of the Fourier transform to all of `L²` is introduced.
-/

noncomputable section

open MeasureTheory
open scoped FourierTransform ComplexConjugate RealInnerProductSpace

namespace NavierStokesR3.SchwartzParseval

open ProblemStatement Comparison

/-- Conjugation changes the sign in the Fourier kernel. -/
theorem fourier_conj_apply (f : ℝ^3 → ℂ) (ξ : ℝ^3) :
    𝓕 (fun x ↦ conj (f x)) ξ = conj (𝓕⁻ f ξ) := by
  rw [Real.fourier_eq, Real.fourierInv_eq, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [Circle.smul_def, smul_eq_mul, map_mul, Circle.starRingEnd_addChar]

/-- A Schwartz function has a finite squared `L²` norm. -/
theorem integrable_norm_sq (f : ComplexTest) :
    Integrable (fun x : ℝ^3 ↦ ‖f x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp
    (f.memLp 2 two_ne_zero)

/-- The Fourier transform of a Schwartz function has a finite squared `L²` norm. -/
theorem integrable_norm_sq_fourier (f : ComplexTest) :
    Integrable (fun ξ : ℝ^3 ↦ ‖𝓕 f ξ‖ ^ 2) :=
  integrable_norm_sq (FourierTransform.fourierCLE ℂ ComplexTest f)

/-- Parseval's identity for the real squared `L²` norm of a Schwartz function. -/
theorem integral_norm_sq_fourier (f : ComplexTest) :
    (∫ ξ : ℝ^3, ‖𝓕 f ξ‖ ^ 2) = ∫ x : ℝ^3, ‖f x‖ ^ 2 := by
  simpa only [SchwartzMap.fourier_coe] using SchwartzMap.integral_norm_sq_fourier f

end NavierStokesR3.SchwartzParseval
