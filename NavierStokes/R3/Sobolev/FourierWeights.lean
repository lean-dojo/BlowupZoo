/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Fourier.ComparisonSetup

/-!
# A polynomially weighted Fourier embedding

Polynomial weights act through Mathlib’s Schwartz multiplier API. Their
weighted squared norms are integrable at every natural order; monotonicity
of the weight compares the Fourier `H³` norm with the `H⁴` embedding.

## Main definitions

* `weightedFourierEmbedding`: the weighted Fourier embedding of tests into `L²`.

## Main results

* `weightedFourierEmbedding_injective`: the embedding is injective.
* `sqrt_fourierHNormSq_le_norm_weightedFourierEmbedding`: it controls every Fourier Sobolev norm
  through order four.
-/


noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal

namespace NavierStokesR3.FourierSobolevWeights

open ProblemStatement Comparison

/-- Multiplication by the fourth-order Sobolev weight preserves Schwartz space. -/
def weightedSchwartz : ComplexTest →L[ℂ] ComplexTest :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ : ℝ^3 ↦ (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ))

/-- Evaluation of `weightedSchwartz`. -/
@[simp] private theorem weightedSchwartz_apply (ψ : ComplexTest) (ξ : ℝ^3) :
    weightedSchwartz ψ ξ = (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) * ψ ξ := by
  exact SchwartzMap.smulLeftCLM_apply_apply (by fun_prop) ψ ξ

/-- Weighted Fourier embedding of tests into ordinary complex `L²`. -/
def weightedFourierEmbedding : ComplexTest →L[ℂ] Lp ℂ 2 (volume : Measure ℝ^3) :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).comp
    (weightedSchwartz.comp (FourierTransform.fourierCLE ℂ ComplexTest).toContinuousLinearMap)

/-- The weighted Fourier embedding is the Fourier transform times `(1 + ‖ξ‖²)²`, almost
everywhere. -/
private theorem weightedFourierEmbedding_ae_eq (ψ : ComplexTest) :
    weightedFourierEmbedding ψ =ᵐ[volume] fun ξ : ℝ^3 ↦
      (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) * (FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ := by
  exact (SchwartzMap.coeFn_toLp (weightedSchwartz
    (FourierTransform.fourierCLE ℂ ComplexTest ψ)) (p := 2) two_ne_zero volume).trans
      (Filter.Eventually.of_forall (weightedSchwartz_apply _))

/-- The weighted Fourier embedding is injective. -/
theorem weightedFourierEmbedding_injective : Function.Injective weightedFourierEmbedding := by
  intro ψ φ h
  apply (FourierTransform.fourierCLE ℂ ComplexTest).injective
  have hw : weightedSchwartz (FourierTransform.fourierCLE ℂ ComplexTest ψ) =
      weightedSchwartz (FourierTransform.fourierCLE ℂ ComplexTest φ) :=
    SchwartzMap.injective_toLp (p := 2) two_ne_zero volume h
  ext ξ
  -- The Sobolev weight never vanishes, so it preserves pointwise equality.
  have hξ := congrArg (fun f : ComplexTest ↦ f ξ) hw
  simp only [weightedSchwartz_apply] at hξ
  exact mul_left_cancel₀ (by
    exact_mod_cast (sq_pos_of_pos (show (0 : ℝ) < 1 + ‖ξ‖ ^ 2 by positivity)).ne') hξ

/-- The squared modulus of the weighted test is `(1 + ‖ξ‖²)⁴ |ψ(ξ)|²`. -/
private theorem norm_weightedSchwartz_apply_sq (ψ : ComplexTest) (ξ : ℝ^3) :
    ‖weightedSchwartz ψ ξ‖ ^ 2 = (1 + ‖ξ‖ ^ 2) ^ 4 * ‖ψ ξ‖ ^ 2 := by
  rw [weightedSchwartz_apply, norm_mul, Complex.norm_real]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  ring

/-- Every polynomially weighted Fourier squared norm of a Schwartz test is integrable. -/
theorem integrable_fourierHNormSq (k : ℕ) (ψ : ComplexTest) :
    Integrable (fun ξ : ℝ^3 ↦ (1 + ‖ξ‖ ^ 2) ^ k *
      ‖(FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ‖ ^ 2) volume := by
  let φ := FourierTransform.fourierCLE ℂ ComplexTest ψ
  have hw : (fun ξ : ℝ^3 ↦ (((1 + ‖ξ‖ ^ 2) ^ k : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  -- Polynomial multiplication preserves Schwartz decay; the two factors are in L².
  have hi := ((SchwartzMap.smulLeftCLM ℂ
    (fun ξ : ℝ^3 ↦ (((1 + ‖ξ‖ ^ 2) ^ k : ℝ) : ℂ)) φ).memLp 2 two_ne_zero volume).norm.integrable_mul
      (φ.memLp 2 two_ne_zero volume).norm
  change Integrable (fun ξ ↦ ‖SchwartzMap.smulLeftCLM ℂ
    (fun η : ℝ^3 ↦ (((1 + ‖η‖ ^ 2) ^ k : ℝ) : ℂ)) φ ξ‖ * ‖φ ξ‖) volume at hi
  have hpos (ξ : ℝ^3) : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ k := by positivity
  simpa only [SchwartzMap.smulLeftCLM_apply_apply hw, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (hpos _), mul_assoc, ← pow_two] using hi

/-- Increasing the natural Sobolev order increases the squared Fourier norm. -/
private theorem fourierHNormSq_mono {k l : ℕ} (hkl : k ≤ l) (ψ : ComplexTest) :
    fourierHNormSq k ψ ≤ fourierHNormSq l ψ := by
  apply integral_mono (integrable_fourierHNormSq k ψ) (integrable_fourierHNormSq l ψ)
  intro ξ
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right (sq_nonneg ‖ξ‖)) hkl) (sq_nonneg _)

/-- The `L²` norm of `weightedFourierEmbedding ψ` is the Fourier `H⁴` norm of `ψ`. -/
private theorem norm_weightedFourierEmbedding_eq_sqrt (ψ : ComplexTest) :
    ‖weightedFourierEmbedding ψ‖ = Real.sqrt (fourierHNormSq 4 ψ) := by
  change ‖(weightedSchwartz (FourierTransform.fourierCLE ℂ ComplexTest ψ)).toLp 2 volume‖ = _
  rw [SchwartzMap.norm_toLp, MemLp.eLpNorm_eq_integral_rpow_norm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    ((weightedSchwartz (FourierTransform.fourierCLE ℂ ComplexTest ψ)).memLp 2 two_ne_zero volume)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_weightedSchwartz_apply_sq]
  have hi : 0 ≤ ∫ ξ : ℝ^3, (1 + ‖ξ‖ ^ 2) ^ 4 *
      ‖(FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ‖ ^ 2 :=
    integral_nonneg fun ξ ↦ by positivity
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hi _), Real.sqrt_eq_rpow]
  simp only [fourierHNormSq, one_div]

/-- The weighted L² embedding controls every Fourier Sobolev norm through order four. -/
theorem sqrt_fourierHNormSq_le_norm_weightedFourierEmbedding {k : ℕ} (hk : k ≤ 4)
    (ψ : ComplexTest) :
    Real.sqrt (fourierHNormSq k ψ) ≤ ‖weightedFourierEmbedding ψ‖ := by
  rw [norm_weightedFourierEmbedding_eq_sqrt]
  exact Real.sqrt_le_sqrt (fourierHNormSq_mono hk ψ)

/-- The pairing of `q ∈ L²` with `weightedFourierEmbedding ψ` as an integral over frequency. -/
theorem inner_weightedFourierEmbedding_eq_integral (q : Lp ℂ 2 (volume : Measure ℝ^3))
    (ψ : ComplexTest) :
    @inner ℂ _ _ q (weightedFourierEmbedding ψ) = ∫ ξ : ℝ^3, star (q ξ) *
      (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) * (FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weightedFourierEmbedding_ae_eq ψ] with ξ hξ
  rw [hξ]
  simp only [RCLike.inner_apply', mul_assoc]
  rfl

end NavierStokesR3.FourierSobolevWeights
