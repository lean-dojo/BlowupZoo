/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Fourier.TestDerivatives
import NavierStokes.R3.Sobolev.FourierWeights
import NavierStokes.R3.Sobolev.HilbertFunctionalExtension
import NavierStokes.R3.Fourier.WeakUniqueness
import NavierStokes.R3.Fourier.Schwartz.CompactApproximation

/-!
# Harmonic functionals bounded in an inhomogeneous Fourier Sobolev norm

A complex-linear Schwartz functional bounded by the Fourier `H³` norm is
represented in polynomially weighted `L²`. If it annihilates Laplacians, its
representing function vanishes away from the origin. Since volume has no atom
at the origin, the whole functional vanishes.

## Main results

* `eq_zero_of_harmonic`: a harmonic Schwartz functional bounded in Fourier `H⁻³` vanishes.
* `eq_zero_of_compact_harmonic`: the same with harmonicity tested on compact tests.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.5: the harmonic functional `H_a` in `H⁻³` vanishes.
-/


noncomputable section

open MeasureTheory

namespace NavierStokesR3.HarmonicTestFunctionals

open ProblemStatement Comparison

/-- The `H³` bound supplies a Hilbert-space representative after a polynomial
Fourier embedding. No Fourier transform of arbitrary `L²` functions is needed. -/
private theorem exists_inner_representation_of_fourierHNormSq_bound
    (F : ComplexTest →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ ψ : ComplexTest, ‖F ψ‖ ≤ C * Real.sqrt (fourierHNormSq 3 ψ)) :
    ∃ q : ComplexL2, ∀ ψ : ComplexTest,
      F ψ = @inner ℂ ComplexL2 _ q (FourierSobolevWeights.weightedFourierEmbedding ψ) := by
  apply HilbertFunctionalExtension.exists_inner_representation (C := C)
    FourierSobolevWeights.weightedFourierEmbedding.toLinearMap
    FourierSobolevWeights.weightedFourierEmbedding_injective F
  intro ψ
  exact (hbound ψ).trans (mul_le_mul_of_nonneg_left
    (FourierSobolevWeights.sqrt_fourierHNormSq_le_norm_weightedFourierEmbedding
      (by decide : 3 ≤ 4) ψ) hC)

/-- In particular, a functional with the stated Fourier bound is continuous
for the Schwartz topology. -/
private theorem continuous_of_fourierHNormSq_bound
    (F : ComplexTest →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ ψ : ComplexTest, ‖F ψ‖ ≤ C * Real.sqrt (fourierHNormSq 3 ψ)) :
    Continuous F := by
  obtain ⟨q, hq⟩ := exists_inner_representation_of_fourierHNormSq_bound F hC hbound
  have hc : Continuous (fun ψ : ComplexTest ↦
      @inner ℂ ComplexL2 _ q (FourierSobolevWeights.weightedFourierEmbedding ψ)) :=
    continuous_const.inner FourierSobolevWeights.weightedFourierEmbedding.continuous
  exact hc.congr fun ψ ↦ (hq ψ).symm

/-- A weighted `L²` representative that annihilates ordinary Laplacians is zero. -/
private theorem representative_eq_zero_of_harmonic
    (q : ComplexL2)
    (hq : ∀ ψ : ComplexTest, @inner ℂ ComplexL2 _ q
      (FourierSobolevWeights.weightedFourierEmbedding (laplacianCLM ψ)) = 0) :
    q = 0 := by
  apply WeakFourierUniqueness.eq_zero_of_integral_weight_normSq_test_eq_zero q
  intro φ
  let ψ : ComplexTest := (FourierTransform.fourierCLE ℂ ComplexTest).symm φ
  have hzero := hq ψ
  rw [FourierSobolevWeights.inner_weightedFourierEmbedding_eq_integral] at hzero
  let c : ℂ := -(4 * (Real.pi : ℂ) ^ 2)
  have hc : c ≠ 0 := by
    dsimp [c]
    apply neg_ne_zero.mpr
    apply mul_ne_zero (by norm_num)
    exact pow_ne_zero 2 (by exact_mod_cast Real.pi_ne_zero)
  have hi : (fun ξ : ℝ^3 ↦ star (q ξ) *
      (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) *
        FourierTransform.fourierCLE ℂ ComplexTest (laplacianCLM ψ) ξ) =
      (fun ξ : ℝ^3 ↦ c • (star (q ξ) *
        (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) * φ ξ)) := by
    funext ξ
    rw [fourier_laplacianCLM_apply]
    simp only [ψ, ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, c]
    ring
  rw [hi, integral_smul] at hzero
  change c * (∫ ξ : ℝ^3, star (q ξ) *
    (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) * φ ξ) = 0 at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hc

/-- A harmonic Schwartz functional bounded in Fourier `H⁻³` vanishes. -/
private theorem eq_zero_of_harmonic
    (F : ComplexTest →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ ψ : ComplexTest, ‖F ψ‖ ≤ C * Real.sqrt (fourierHNormSq 3 ψ))
    (hharmonic : ∀ ψ : ComplexTest, F (laplacianCLM ψ) = 0) : F = 0 := by
  obtain ⟨q, hq⟩ := exists_inner_representation_of_fourierHNormSq_bound F hC hbound
  have hqzero : q = 0 := representative_eq_zero_of_harmonic q (fun ψ ↦ by
    rw [← hq]
    exact hharmonic ψ)
  ext ψ
  change F ψ = 0
  rw [hq, hqzero]
  simp

/-- The pressure-recovery form: harmonicity need only be known against compactly
supported tests. The Fourier bound supplies the continuity needed to pass to
all Schwartz tests. -/
theorem eq_zero_of_compact_harmonic
    (F : ComplexTest →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ ψ : ComplexTest, ‖F ψ‖ ≤ C * Real.sqrt (fourierHNormSq 3 ψ))
    (hharmonic : ∀ ψ : ComplexTest, HasCompactSupport (ψ : ℝ^3 → ℂ) →
      F (laplacianCLM ψ) = 0) : F = 0 := by
  apply eq_zero_of_harmonic F hC hbound
  intro ψ
  exact SchwartzCompactApproximation.continuous_zero_of_compactSupport
    (fun φ : ComplexTest ↦ F (laplacianCLM φ))
    ((continuous_of_fourierHNormSq_bound F hC hbound).comp laplacianCLM.continuous)
    hharmonic ψ

end NavierStokesR3.HarmonicTestFunctionals
