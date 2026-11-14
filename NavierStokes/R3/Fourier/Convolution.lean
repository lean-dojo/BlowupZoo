/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Fourier.ComparisonSetup

/-!
# An inverse Fourier multiplier as a convolution

For integrable `A` and `ψ`, the inverse Fourier transform of `A * fourier ψ` is the convolution of
`fourierInv A` with `ψ`. Absolute product integrability also proves that the spatial convolution
exists at every point.

## Main results

* `fourierIntegralInv_mul_fourier`: an integrable Fourier multiplier acts as a convolution.
-/


noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace NavierStokesR3.Comparison

open ProblemStatement

/-- The double integrand of the inverse Fourier transform of `A ψ̂` is integrable. -/
private theorem integrable_inverseFourierProduct {A ψ : ℝ^3 → ℂ}
    (hA : Integrable A) (hψ : Integrable ψ) (x : ℝ^3) :
    Integrable (fun p : ℝ^3 × ℝ^3 ↦
      Real.fourierChar ⟪p.1, x - p.2⟫ • (A p.1 * ψ p.2))
      ((volume : Measure ℝ^3).prod (volume : Measure ℝ^3)) := by
  have hp : Continuous (fun p : ℝ^3 × ℝ^3 ↦ Real.fourierChar ⟪p.1, x - p.2⟫) :=
    Real.continuous_fourierChar.comp
      (continuous_fst.inner (continuous_const.sub continuous_snd))
  refine (hA.norm.mul_prod hψ.norm).mono' ?_ ?_
  · exact hp.aestronglyMeasurable.smul
      (hA.aestronglyMeasurable.comp_fst.mul hψ.aestronglyMeasurable.comp_snd)
  · exact Filter.Eventually.of_forall fun p ↦ by norm_num

/-- Integrating the double integrand in frequency gives `Ǎ(x - y) ψ(y)`. -/
private theorem inverseFourierProduct_integral_frequency (A ψ : ℝ^3 → ℂ)
    (x y : ℝ^3) :
    (∫ ξ : ℝ^3, Real.fourierChar ⟪ξ, x - y⟫ • (A ξ * ψ y)) =
      FourierTransform.fourierInv A (x - y) * ψ y := by
  rw [Real.fourierInv_eq]
  simp only [Circle.smul_def, smul_eq_mul, ← mul_assoc, integral_mul_const]

/-- Integrating the double integrand in space gives `e(⟪ξ, x⟫) A(ξ) ψ̂(ξ)`. -/
private theorem inverseFourierProduct_integral_space (A ψ : ℝ^3 → ℂ)
    (x ξ : ℝ^3) :
    (∫ y : ℝ^3, Real.fourierChar ⟪ξ, x - y⟫ • (A ξ * ψ y)) =
      Real.fourierChar ⟪ξ, x⟫ • (A ξ * FourierTransform.fourier ψ ξ) := by
  rw [Real.fourier_eq]
  calc
    (∫ y : ℝ^3, Real.fourierChar ⟪ξ, x - y⟫ • (A ξ * ψ y)) =
        ∫ y : ℝ^3, Real.fourierChar ⟪ξ, x⟫ •
          (A ξ * (Real.fourierChar (-⟪y, ξ⟫) • ψ y)) := by
      apply integral_congr_ae
      filter_upwards [] with y
      have hphase : Real.fourierChar ⟪ξ, x - y⟫ =
          Real.fourierChar ⟪ξ, x⟫ * Real.fourierChar (-⟪y, ξ⟫) := by
        rw [← Real.fourierChar.map_add_eq_mul]
        congr 1
        rw [inner_sub_right, real_inner_comm y ξ]
        ring
      rw [hphase, mul_smul]
      simp only [Circle.smul_def, smul_eq_mul]
      ring
    _ = Real.fourierChar ⟪ξ, x⟫ •
        (A ξ * ∫ y : ℝ^3, Real.fourierChar (-⟪y, ξ⟫) • ψ y) := by
      simp only [Circle.smul_def, smul_eq_mul, integral_const_mul]

/-- Convolution with an inverse Fourier transform is integrable at every fixed point. -/
theorem integrable_fourierIntegralInv_convolution {A ψ : ℝ^3 → ℂ}
    (hA : Integrable A) (hψ : Integrable ψ) (x : ℝ^3) :
    Integrable (fun y : ℝ^3 ↦ FourierTransform.fourierInv A (x - y) * ψ y) := by
  apply (integrable_inverseFourierProduct hA hψ x).integral_prod_right.congr
  exact Filter.Eventually.of_forall fun y ↦
    inverseFourierProduct_integral_frequency A ψ x y

/-- Multiplication by an integrable Fourier multiplier becomes a spatial convolution. -/
theorem fourierIntegralInv_mul_fourier {A ψ : ℝ^3 → ℂ}
    (hA : Integrable A) (hψ : Integrable ψ) (x : ℝ^3) :
    FourierTransform.fourierInv (fun ξ : ℝ^3 ↦ A ξ * FourierTransform.fourier ψ ξ) x =
      ∫ y : ℝ^3, FourierTransform.fourierInv A (x - y) * ψ y := by
  calc
    FourierTransform.fourierInv (fun ξ : ℝ^3 ↦ A ξ * FourierTransform.fourier ψ ξ) x =
        ∫ ξ : ℝ^3, ∫ y : ℝ^3,
          Real.fourierChar ⟪ξ, x - y⟫ • (A ξ * ψ y) := by
      rw [Real.fourierInv_eq]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ ↦
        (inverseFourierProduct_integral_space A ψ x ξ).symm
    _ = ∫ y : ℝ^3, ∫ ξ : ℝ^3,
        Real.fourierChar ⟪ξ, x - y⟫ • (A ξ * ψ y) :=
      integral_integral_swap (integrable_inverseFourierProduct hA hψ x)
    _ = ∫ y : ℝ^3, FourierTransform.fourierInv A (x - y) * ψ y := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y ↦
        inverseFourierProduct_integral_frequency A ψ x y

end NavierStokesR3.Comparison
