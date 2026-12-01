/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Fourier.Schwartz.Parseval
import NavierStokes.R3.Fourier.TestDerivatives
import NavierStokes.R3.Sobolev.FourierWeights
import NavierStokes.R3.Riesz.SymbolRegularity
import CAS.CEGA

/-!
# Fourier bounds for pressure test functionals

The functional of the time-averaged pressure difference in the proof of Lemma 10.5 is
bounded on Schwartz tests by the Fourier `H³` norm. Each test and each of its coordinate
derivatives is bounded pointwise by the integral of its Fourier transform, and that
integral is controlled by `(1 + |ξ|²)³ |ψ̂|²` through `fourierMomentConstant`. The Riesz
symbols are bounded by one, so the same bounds hold for the double Riesz test.

## Main results

* `integral_first_moment_le`: the weighted Cauchy-Schwarz estimate.
* `exists_uniform_test_bound`: one constant for all test expressions of pressure recovery.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.5: the Fourier estimates placing `H_a` in `H⁻³`.
-/

noncomputable section

open MeasureTheory
open scoped FourierTransform

namespace NavierStokesR3.PressureTestBounds

open ProblemStatement Comparison HarmonicTestFunctionals

/-- A finite numerical constant depending only on three-dimensional Lebesgue measure. -/
def fourierMomentConstant : ℝ :=
  Real.sqrt (∫ ξ : ℝ^3, (1 + ‖ξ‖ ^ 2)⁻¹ ^ 2)

/-- The elementary weighted Cauchy-Schwarz estimate behind the `H³` bounds. -/
private theorem integral_first_moment_le {f : ℝ^3 → ℂ}
    (hf : AEStronglyMeasurable f)
    (hw : Integrable (fun ξ : ℝ^3 ↦ (1 + ‖ξ‖ ^ 2) ^ 3 * ‖f ξ‖ ^ 2)) :
    (∫ ξ : ℝ^3, ‖ξ‖ * ‖f ξ‖) ≤ fourierMomentConstant *
      Real.sqrt (∫ ξ : ℝ^3, (1 + ‖ξ‖ ^ 2) ^ 3 * ‖f ξ‖ ^ 2) := by
  let a : ℝ^3 → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2)⁻¹
  let b : ℝ^3 → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) * ‖ξ‖ * ‖f ξ‖
  have ha : AEStronglyMeasurable a := by fun_prop
  have hb : AEStronglyMeasurable b := by fun_prop
  have hb_le (ξ : ℝ^3) : b ξ ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ 3 * ‖f ξ‖ ^ 2 := by
    dsimp [b]
    calc
      ((1 + ‖ξ‖ ^ 2) * ‖ξ‖ * ‖f ξ‖) ^ 2 =
          (1 + ‖ξ‖ ^ 2) ^ 2 * ‖ξ‖ ^ 2 * ‖f ξ‖ ^ 2 := by ring
      _ ≤ (1 + ‖ξ‖ ^ 2) ^ 2 * (1 + ‖ξ‖ ^ 2) * ‖f ξ‖ ^ 2 := by nlinarith
      _ = (1 + ‖ξ‖ ^ 2) ^ 3 * ‖f ξ‖ ^ 2 := by ring
  have hb_int : Integrable (fun ξ ↦ b ξ ^ 2) :=
    hw.mono' (hb.pow 2) (Filter.Eventually.of_forall fun ξ ↦ by cas)
  have ha_lp : MemLp a 2 := by
    refine (memLp_two_iff_integrable_sq ha).mpr ?_
    -- `(1 + |ξ|²)⁻²` is integrable in dimension three.
    have h := integrable_rpow_neg_one_add_norm_sq
      (μ := (volume : Measure ℝ^3)) (r := 4) (by norm_num)
    convert! h using 1
    ext ξ
    norm_num [a]
  have hb_lp : MemLp b 2 := (memLp_two_iff_integrable_sq hb).mpr hb_int
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := (volume : Measure ℝ^3)) (f := a) (g := b) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun ξ ↦ by dsimp [a]; positivity))
    (Filter.Eventually.of_forall (fun ξ ↦ by dsimp [b]; positivity))
    (by simpa using ha_lp) (by simpa using hb_lp)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  have hprod : (fun ξ : ℝ^3 ↦ a ξ * b ξ) = fun ξ ↦ ‖ξ‖ * ‖f ξ‖ := by
    funext ξ
    dsimp [a, b]
    have hq : (1 + ‖ξ‖ ^ 2 : ℝ) ≠ 0 := by positivity
    simp [← mul_assoc, hq]
  rw [hprod] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (integral_mono hb_int hw hb_le)) (Real.sqrt_nonneg _))

/-- A Fourier multiplier of order at most two has the required `H³` control. -/
private theorem sqrt_l2Sq_le_of_fourier_bound (ψ φ : ComplexTest) {C : ℝ}
    (hφ : ∀ ξ : ℝ^3, ‖FourierTransform.fourierCLE ℂ ComplexTest φ ξ‖ ≤
      C * (1 + ‖ξ‖ ^ 2) * ‖FourierTransform.fourierCLE ℂ ComplexTest ψ ξ‖) :
    Real.sqrt (l2Sq (φ : ℝ^3 → ℂ)) ≤ C * Real.sqrt (fourierHNormSq 3 ψ) := by
  have hsq : (∫ ξ : ℝ^3, ‖FourierTransform.fourierCLE ℂ ComplexTest φ ξ‖ ^ 2) ≤
      C ^ 2 * fourierHNormSq 3 ψ := by
    rw [fourierHNormSq, ← integral_const_mul]
    apply integral_mono (SchwartzParseval.integrable_norm_sq_fourier φ)
      ((FourierSobolevWeights.integrable_fourierHNormSq 3 ψ).const_mul (C ^ 2))
    intro ξ
    calc
      ‖FourierTransform.fourierCLE ℂ ComplexTest φ ξ‖ ^ 2 ≤
          (C * (1 + ‖ξ‖ ^ 2) * ‖FourierTransform.fourierCLE ℂ ComplexTest ψ ξ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hφ ξ) 2
      _ = C ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ 2 *
          ‖FourierTransform.fourierCLE ℂ ComplexTest ψ ξ‖ ^ 2) := by ring
      _ ≤ C ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ 3 *
          ‖FourierTransform.fourierCLE ℂ ComplexTest ψ ξ‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact pow_le_pow_right₀ (le_add_of_nonneg_right (sq_nonneg ‖ξ‖)) (by norm_num)
  simp only [FourierTransform.fourierCLE_apply] at hsq
  rw [SchwartzParseval.integral_norm_sq_fourier] at hsq
  rcases le_or_gt 0 C with hC | hC
  swap
  · -- For `C < 0` the bound forces `ψ̂ = 0`, so both sides vanish.
    have h0 : ∀ ξ : ℝ^3, ‖FourierTransform.fourierCLE ℂ ComplexTest ψ ξ‖ = 0 := fun ξ ↦ by
      have h1 := (norm_nonneg _).trans (hφ ξ)
      have h3 : C * (1 + ‖ξ‖ ^ 2) < 0 := mul_neg_of_neg_of_pos hC (by positivity)
      exact le_antisymm (nonpos_of_mul_nonneg_right h1 h3) (norm_nonneg _)
    have hH : fourierHNormSq 3 ψ = 0 := by
      simp only [fourierHNormSq, h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, MeasureTheory.integral_zero]
    rw [hH, mul_zero] at hsq
    rw [hH, Real.sqrt_zero, mul_zero, Real.sqrt_eq_zero'.2 (by simpa [l2Sq] using hsq)]
  calc
    Real.sqrt (l2Sq (φ : ℝ^3 → ℂ)) ≤
        Real.sqrt (C ^ 2 * fourierHNormSq 3 ψ) := Real.sqrt_le_sqrt hsq
    _ = C * Real.sqrt (fourierHNormSq 3 ψ) := by cas

/-- The Fourier transform of `∂ᵢψ` is bounded by `2π |ξ| |ψ̂(ξ)|`. -/
private theorem norm_fourier_partialCLM_le (i : Fin 3) (ψ : ComplexTest) (ξ : ℝ^3) :
    ‖FourierTransform.fourierCLE ℂ ComplexTest (partialCLM i ψ) ξ‖ ≤
      (2 * Real.pi) * ‖ξ‖ * ‖FourierTransform.fourierCLE ℂ ComplexTest ψ ξ‖ := by
  have h : ‖FourierTransform.fourierCLE ℂ ComplexTest (partialCLM i ψ) ξ‖ =
      (2 * Real.pi) * ‖ξ i‖ * ‖FourierTransform.fourierCLE ℂ ComplexTest ψ ξ‖ := by
    rw [fourier_partialCLM_apply]
    simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  rw [h]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le ξ i) (by positivity)) (norm_nonneg _)

/-- A Schwartz test is bounded pointwise by the integral of its Fourier transform. -/
theorem norm_test_le_integral_fourier (ψ : ComplexTest) (x : ℝ^3) :
    ‖ψ x‖ ≤ ∫ ξ : ℝ^3, ‖FourierTransform.fourierCLE ℂ ComplexTest ψ ξ‖ := by
  calc
    ‖ψ x‖ = ‖(𝓕⁻ (𝓕 ψ)) x‖ := by norm_num
    _ ≤ _ := VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

/-- The integral of `|∂ᵢψ^|` is bounded by the weighted Fourier energy. -/
private theorem integral_norm_fourier_partialCLM_le (i : Fin 3) (ψ : ComplexTest) :
    (∫ ξ : ℝ^3, ‖FourierTransform.fourierCLE ℂ ComplexTest (partialCLM i ψ) ξ‖) ≤
      (2 * Real.pi * fourierMomentConstant) * Real.sqrt (fourierHNormSq 3 ψ) := by
  have hm : Integrable (fun ξ : ℝ^3 ↦ ‖ξ‖ *
      ‖FourierTransform.fourierCLE ℂ ComplexTest ψ ξ‖) := by
    simpa only [pow_one] using
      (FourierTransform.fourierCLE ℂ ComplexTest ψ).integrable_pow_mul volume 1
  calc
    (∫ ξ : ℝ^3, ‖FourierTransform.fourierCLE ℂ ComplexTest (partialCLM i ψ) ξ‖) ≤
        ∫ ξ : ℝ^3, (2 * Real.pi) *
          (‖ξ‖ * ‖FourierTransform.fourierCLE ℂ ComplexTest ψ ξ‖) := by
      apply integral_mono
        (FourierTransform.fourierCLE ℂ ComplexTest (partialCLM i ψ)).integrable.norm
        (hm.const_mul (2 * Real.pi))
      intro ξ
      simpa only [mul_assoc] using norm_fourier_partialCLM_le i ψ ξ
    _ = (2 * Real.pi) * (∫ ξ : ℝ^3, ‖ξ‖ *
        ‖FourierTransform.fourierCLE ℂ ComplexTest ψ ξ‖) := integral_const_mul _ _
    _ ≤ (2 * Real.pi) * (fourierMomentConstant * Real.sqrt (fourierHNormSq 3 ψ)) :=
      mul_le_mul_of_nonneg_left
        (integral_first_moment_le
          (FourierTransform.fourierCLE ℂ ComplexTest ψ).continuous.aestronglyMeasurable
          (FourierSobolevWeights.integrable_fourierHNormSq 3 ψ)) (by positivity)
    _ = _ := by ring

/-- One constant controls all test expressions appearing in pressure recovery. -/
theorem exists_uniform_test_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : ComplexTest,
      Real.sqrt (l2Sq (ψ : ℝ^3 → ℂ)) ≤ C * Real.sqrt (fourierHNormSq 3 ψ) ∧
      (∀ i : Fin 3, Real.sqrt (l2Sq (partialCLM i (partialCLM i ψ) : ℝ^3 → ℂ)) ≤
        C * Real.sqrt (fourierHNormSq 3 ψ)) ∧
      (∀ (i : Fin 3) (x : ℝ^3), ‖partialCLM i ψ x‖ ≤
        C * Real.sqrt (fourierHNormSq 3 ψ)) ∧
      (∀ (i j k : Fin 3) (x : ℝ^3), ‖rieszTest i j (partialCLM k ψ) x‖ ≤
        C * Real.sqrt (fourierHNormSq 3 ψ)) := by
  let C := max 1 (max ((2 * Real.pi) ^ 2) (2 * Real.pi * fourierMomentConstant))
  have h₁ : 1 ≤ C := le_max_left _ _
  have h₂ : (2 * Real.pi) ^ 2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : 2 * Real.pi * fourierMomentConstant ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, zero_le_one.trans h₁, fun ψ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · -- `|ψ̂| ≤ (1 + |ξ|²) |ψ̂|`.
    refine (sqrt_l2Sq_le_of_fourier_bound ψ ψ fun ξ ↦ ?_).trans
      (mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg _))
    rw [one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg ‖ξ‖))
  · -- `|(∂ᵢ∂ᵢψ)^| ≤ (2π)² |ξ|² |ψ̂|`.
    intro i
    refine (sqrt_l2Sq_le_of_fourier_bound ψ (partialCLM i (partialCLM i ψ))
      fun ξ ↦ ?_).trans (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _))
    calc
      ‖FourierTransform.fourierCLE ℂ ComplexTest (partialCLM i (partialCLM i ψ)) ξ‖ ≤
          (2 * Real.pi) * ‖ξ‖ *
            ‖FourierTransform.fourierCLE ℂ ComplexTest (partialCLM i ψ) ξ‖ :=
        norm_fourier_partialCLM_le i (partialCLM i ψ) ξ
      _ ≤ (2 * Real.pi) * ‖ξ‖ *
          ((2 * Real.pi) * ‖ξ‖ * ‖FourierTransform.fourierCLE ℂ ComplexTest ψ ξ‖) :=
        mul_le_mul_of_nonneg_left (norm_fourier_partialCLM_le i ψ ξ) (by positivity)
      _ = (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 *
          ‖FourierTransform.fourierCLE ℂ ComplexTest ψ ξ‖ := by ring
      _ ≤ (2 * Real.pi) ^ 2 * (1 + ‖ξ‖ ^ 2) *
          ‖FourierTransform.fourierCLE ℂ ComplexTest ψ ξ‖ := by gcongr; linarith
  · intro i x
    exact ((norm_test_le_integral_fourier (partialCLM i ψ) x).trans
      (integral_norm_fourier_partialCLM_le i ψ)).trans
      (mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg _))
  · -- The Riesz symbols are bounded by one.
    intro i j k x
    exact ((RieszTestOperators.norm_rieszTest_le_integral i j (partialCLM k ψ) x).trans
      (integral_norm_fourier_partialCLM_le k ψ)).trans
      (mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg _))

end NavierStokesR3.PressureTestBounds
