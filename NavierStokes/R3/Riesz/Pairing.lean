/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Riesz.SymbolRegularity
import NavierStokes.R3.Fourier.Schwartz.Parseval

/-!
# Pairings for the double Riesz transform on test functions

The operator is the inverse Fourier integral from
`Comparison.rieszTest`. Its even, real multiplier gives both the bilinear
transpose identity and the Hermitian Fourier pairing. No extension to an
operator on all of `L²` is used.

## Main results

* `rieszTest_pairing_fourier_conj`: the Hermitian Fourier pairing for the double Riesz
  transform.
-/

noncomputable section

open MeasureTheory
open scoped FourierTransform ComplexConjugate RealInnerProductSpace

namespace NavierStokesR3.RieszTestOperators

open ProblemStatement Comparison

/-- The transformed test can be paired with any integrable complex function. -/
private theorem integrable_rieszTest_mul (i j : Fin 3) (ψ : ComplexTest)
    {f : ℝ^3 → ℂ} (hf : Integrable f) :
    Integrable (fun x : ℝ^3 ↦ rieszTest i j ψ x * f x) := by
  apply hf.bdd_mul (continuous_rieszTest i j ψ).aestronglyMeasurable
  exact Filter.Eventually.of_forall (norm_rieszTest_le_integral i j ψ)

/-- The integrable input may also be placed on the left of the pairing. -/
theorem integrable_mul_rieszTest (i j : Fin 3) (ψ : ComplexTest)
    {f : ℝ^3 → ℂ} (hf : Integrable f) :
    Integrable (fun x : ℝ^3 ↦ f x * rieszTest i j ψ x) := by
  simpa only [mul_comm] using integrable_rieszTest_mul i j ψ hf

/-- Fourier duality with the inverse Fourier kernel. -/
private theorem integral_fourierInv_mul {f g : ℝ^3 → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x : ℝ^3, 𝓕⁻ f x * g x) =
      ∫ ξ : ℝ^3, f ξ * 𝓕 g (-ξ) := by
  have hflip : (-innerₗ ℝ^3).flip = -innerₗ ℝ^3 := by
    ext x y
    exact congrArg Neg.neg (real_inner_comm y x).symm
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := -innerₗ ℝ^3)
    (μ := (volume : Measure ℝ^3)) (ν := (volume : Measure ℝ^3))
    Real.continuous_fourierChar (innerSL ℝ).continuous₂.neg hf hg
  rw [hflip] at h
  simp only [smul_eq_mul] at h
  change (∫ x : ℝ^3, 𝓕⁻ f x * g x) = ∫ ξ : ℝ^3, f ξ * 𝓕⁻ g ξ at h
  simpa only [Real.fourierInv_eq_fourier_neg] using h

/-- Hermitian Fourier pairing for the double Riesz transform. -/
theorem rieszTest_pairing_fourier_conj (i j : Fin 3) (ψ φ : ComplexTest) :
    (∫ x : ℝ^3, rieszTest i j ψ x * conj (φ x)) =
      ∫ ξ : ℝ^3, (rieszSymbol i j ξ : ℂ) * 𝓕 ψ ξ * conj (𝓕 φ ξ) := by
  have hφ : Integrable (fun x : ℝ^3 ↦ conj (φ x)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp φ.integrable
  rw [rieszTest, integral_fourierInv_mul (integrable_rieszMultiplier i j ψ) hφ]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [SchwartzParseval.fourier_conj_apply,
    Real.fourierInv_eq_fourier_neg, neg_neg]
  simp only [FourierTransform.fourierCLE_apply, SchwartzMap.fourier_coe]

end NavierStokesR3.RieszTestOperators
