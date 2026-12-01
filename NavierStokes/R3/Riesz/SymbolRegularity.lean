/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Fourier.ComparisonSetup

/-!
# Bounded Riesz symbols and smooth Riesz transforms of test functions

The multiplier is defined at the origin by the ordinary totalized real quotient.
Its bound by one gives integrability of every polynomial moment of a multiplied
Schwartz transform, hence smoothness and boundedness of its inverse Fourier integral.

## Main results

* `norm_rieszSymbol_le`: the Riesz symbol is bounded by one.
* `contDiff_rieszTest`: the Riesz test is smooth.
* `exists_bound_rieszTest`: the Riesz test is bounded.
-/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace NavierStokesR3.RieszTestOperators

open ProblemStatement Comparison

/-- The Riesz symbol `-ξᵢξⱼ/|ξ|²` is bounded by one. -/
theorem norm_rieszSymbol_le (i j : Fin 3) (ξ : ℝ^3) :
    ‖rieszSymbol i j ξ‖ ≤ 1 := by
  by_cases hξ : ξ = 0
  · simp [hξ, rieszSymbol]
  have hpos : 0 < ‖ξ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hξ) _
  rw [rieszSymbol, norm_div, norm_neg, norm_mul,
    Real.norm_of_nonneg (sq_nonneg ‖ξ‖)]
  apply (div_le_one hpos).mpr
  simpa only [pow_two] using
    mul_le_mul (PiLp.norm_apply_le ξ i) (PiLp.norm_apply_le ξ j)
      (norm_nonneg (ξ j)) (norm_nonneg ξ)

/-- The complex Riesz symbol is bounded by one. -/
theorem norm_rieszSymbol_complex_le (i j : Fin 3) (ξ : ℝ^3) :
    ‖(rieszSymbol i j ξ : ℂ)‖ ≤ 1 := by
  simpa only [Complex.norm_real] using norm_rieszSymbol_le i j ξ

/-- The Riesz symbol is measurable. -/
private theorem measurable_rieszSymbol (i j : Fin 3) : Measurable (rieszSymbol i j) := by
  exact (((EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).continuous.measurable.mul
    (EuclideanSpace.proj j : ℝ^3 →L[ℝ] ℝ).continuous.measurable).neg).div
      (continuous_norm.measurable.pow_const 2)

/-- The identity `m(ξ) |ξ|² = -ξᵢξⱼ`. -/
theorem rieszSymbol_mul_norm_sq (i j : Fin 3) (ξ : ℝ^3) :
    rieszSymbol i j ξ * ‖ξ‖ ^ 2 = -(ξ i * ξ j) := by
  by_cases hξ : ξ = 0
  · simp [hξ, rieszSymbol]
  · exact div_mul_cancel₀ _ (ne_of_gt (pow_pos (norm_pos_iff.mpr hξ) 2))

/-- The Riesz multiplied Fourier transform is measurable. -/
private theorem measurable_rieszMultiplier (i j : Fin 3) (ψ : ComplexTest) :
    Measurable (fun ξ : ℝ^3 ↦
      (rieszSymbol i j ξ : ℂ) * (FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ) := by
  exact (Complex.continuous_ofReal.measurable.comp (measurable_rieszSymbol i j)).mul
    (FourierTransform.fourierCLE ℂ ComplexTest ψ).continuous.measurable

/-- The Riesz multiplied Fourier transform is bounded by the Fourier transform. -/
private theorem norm_rieszMultiplier_le (i j : Fin 3) (ψ : ComplexTest) (ξ : ℝ^3) :
    ‖(rieszSymbol i j ξ : ℂ) * (FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ‖ ≤
      ‖(FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_rieszSymbol_complex_le i j ξ)

/-- The Riesz multiplied Fourier transform is integrable. -/
theorem integrable_rieszMultiplier (i j : Fin 3) (ψ : ComplexTest) :
    Integrable (fun ξ : ℝ^3 ↦
      (rieszSymbol i j ξ : ℂ) * (FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ) := by
  refine (FourierTransform.fourierCLE ℂ ComplexTest ψ).integrable.norm.mono'
    (measurable_rieszMultiplier i j ψ).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (norm_rieszMultiplier_le i j ψ)

/-- Every polynomial moment of the Riesz multiplied Fourier transform is integrable. -/
theorem integrable_pow_mul_norm_rieszMultiplier (i j : Fin 3) (ψ : ComplexTest)
    (n : ℕ) :
    Integrable (fun ξ : ℝ^3 ↦ ‖ξ‖ ^ n *
      ‖(rieszSymbol i j ξ : ℂ) * (FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ‖) := by
  refine ((FourierTransform.fourierCLE ℂ ComplexTest ψ).integrable_pow_mul volume n).mono'
    ((continuous_norm.measurable.pow_const n).mul
      (measurable_rieszMultiplier i j ψ).norm).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ξ ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg ξ) n) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (norm_rieszMultiplier_le i j ψ ξ)
    (pow_nonneg (norm_nonneg ξ) n)

/-- The Riesz test is smooth. -/
theorem contDiff_rieszTest (i j : Fin 3) (ψ : ComplexTest) :
    ContDiff ℝ ∞ (rieszTest i j ψ) := by
  have hF : ContDiff ℝ ∞ (FourierTransform.fourier (fun ξ : ℝ^3 ↦
      (rieszSymbol i j ξ : ℂ) * (FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ)) :=
    Real.contDiff_fourier fun n _ ↦ integrable_pow_mul_norm_rieszMultiplier i j ψ n
  have heq : rieszTest i j ψ = fun x : ℝ^3 ↦ FourierTransform.fourier
      (fun ξ : ℝ^3 ↦
        (rieszSymbol i j ξ : ℂ) * (FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ) (-x) := by
    funext x
    exact Real.fourierInv_eq_fourier_neg _ x
  rw [heq]
  exact hF.comp contDiff_id.neg

/-- The Riesz test is continuous. -/
theorem continuous_rieszTest (i j : Fin 3) (ψ : ComplexTest) :
    Continuous (rieszTest i j ψ) :=
  (contDiff_rieszTest i j ψ).continuous

/-- The Riesz test is bounded by the integral of its multiplied Fourier transform. -/
private theorem norm_rieszTest_le_integral_multiplier (i j : Fin 3) (ψ : ComplexTest) (x : ℝ^3) :
    ‖rieszTest i j ψ x‖ ≤
      ∫ ξ : ℝ^3, ‖(rieszSymbol i j ξ : ℂ) * (FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ‖ := by
  exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

/-- The Riesz test is bounded by the integral of the Fourier transform of the input. -/
theorem norm_rieszTest_le_integral (i j : Fin 3) (ψ : ComplexTest) (x : ℝ^3) :
    ‖rieszTest i j ψ x‖ ≤ ∫ ξ : ℝ^3, ‖(FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ‖ := by
  apply (norm_rieszTest_le_integral_multiplier i j ψ x).trans
  exact integral_mono (integrable_rieszMultiplier i j ψ).norm
    (FourierTransform.fourierCLE ℂ ComplexTest ψ).integrable.norm (norm_rieszMultiplier_le i j ψ)

/-- The Riesz test is bounded. -/
theorem exists_bound_rieszTest (i j : Fin 3) (ψ : ComplexTest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ^3, ‖rieszTest i j ψ x‖ ≤ C := by
  exact ⟨∫ ξ : ℝ^3, ‖(FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ‖,
    integral_nonneg fun _ ↦ norm_nonneg _, norm_rieszTest_le_integral i j ψ⟩

end NavierStokesR3.RieszTestOperators
