/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Fourier.ComparisonSetup
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import CAS.CEGA

/-!
# Weak uniqueness for the weighted Fourier representation

Compact smooth functions are Schwartz functions, so a locally integrable
function annihilating every Schwartz test vanishes almost everywhere. Applied
to the weighted conjugate of an `L²` function, this removes the Fourier
Laplacian multiplier away from its single zero at the origin.

## Main results

* `ae_eq_zero_of_integral_schwartz_test_mul_eq_zero`: a locally integrable function is
  determined by its Schwartz pairings.
* `eq_zero_of_integral_weight_normSq_test_eq_zero`: vanishing weighted Fourier Laplacian
  pairings force an `L²` function to vanish.
-/


noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace NavierStokesR3.WeakFourierUniqueness

open ProblemStatement

/-- The real-test fundamental lemma, with multiplication written in `ℂ`. -/
private theorem ae_eq_zero_of_integral_real_test_mul_eq_zero
    (h : ℝ^3 → ℂ) (hh : LocallyIntegrable h (volume : Measure ℝ^3))
    (hzero : ∀ g : ℝ^3 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x : ℝ^3, (g x : ℂ) * h x) = 0) :
    h =ᵐ[volume] 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hh
  intro g hg hs
  have hsmul : (fun x : ℝ^3 ↦ g x • h x) =
      (fun x : ℝ^3 ↦ (g x : ℂ) * h x) := by rfl
  rw [hsmul]
  exact hzero g hg hs

/-- A locally integrable function is determined by its Schwartz pairings. -/
theorem ae_eq_zero_of_integral_schwartz_test_mul_eq_zero
    (h : ℝ^3 → ℂ) (hh : LocallyIntegrable h (volume : Measure ℝ^3))
    (hzero : ∀ ψ : Comparison.ComplexTest, (∫ x : ℝ^3, h x * ψ x) = 0) :
    h =ᵐ[volume] 0 := by
  apply ae_eq_zero_of_integral_real_test_mul_eq_zero h hh
  intro g hg hs
  have hgC : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ (g x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hg
  have hsC : HasCompactSupport (fun x : ℝ^3 ↦ (g x : ℂ)) :=
    hs.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have htest := hzero (hsC.toSchwartzMap hgC)
  change (∫ x : ℝ^3, h x * (g x : ℂ)) = 0 at htest
  simpa only [mul_comm] using htest

/-- Polynomial weights preserve the local integrability of an `L²` function. -/
private theorem locallyIntegrable_weighted_star (q : Lp ℂ 2 (volume : Measure ℝ^3)) :
    LocallyIntegrable (fun ξ : ℝ^3 ↦
      star (q ξ) * (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))
      (volume : Measure ℝ^3) := by
  have hqstar : LocallyIntegrable (fun ξ : ℝ^3 ↦ star (q ξ))
      (volume : Measure ℝ^3) :=
    (Complex.conjCLE.toContinuousLinearMap.comp_memLp q).locallyIntegrable (by norm_num)
  have hw : Continuous (fun ξ : ℝ^3 ↦ (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.continuous.comp
      ((continuous_const.add (continuous_norm.pow 2)).pow 2)
  have hn : Continuous (fun ξ : ℝ^3 ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.continuous.comp (continuous_norm.pow 2)
  exact locallyIntegrableOn_univ.mp
    (((hqstar.locallyIntegrableOn univ).mul_continuousOn hw.continuousOn
      isClosed_univ.isLocallyClosed).mul_continuousOn hn.continuousOn
      isClosed_univ.isLocallyClosed)

/-- If the weighted Fourier Laplacian pairings of an `L²` function vanish,
the function is zero in `L²`. -/
theorem eq_zero_of_integral_weight_normSq_test_eq_zero
    (q : Lp ℂ 2 (volume : Measure ℝ^3))
    (hq : ∀ ψ : Comparison.ComplexTest,
      (∫ ξ : ℝ^3, star (q ξ) * (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) *
        ((‖ξ‖ ^ 2 : ℝ) : ℂ) * ψ ξ) = 0) :
    q = 0 := by
  have hz : (fun ξ : ℝ^3 ↦
      star (q ξ) * (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))
      =ᵐ[volume] 0 :=
    ae_eq_zero_of_integral_schwartz_test_mul_eq_zero _
      (locallyIntegrable_weighted_star q) hq
  have hne : ∀ᵐ ξ : ℝ^3 ∂volume, ξ ≠ 0 := by
    simp [ae_iff]
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hz, hne] with ξ hξ hξne
  have hwR : (1 + ‖ξ‖ ^ 2) ^ 2 ≠ (0 : ℝ) :=
    pow_ne_zero 2 (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))
  have hw : (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    simpa only [ne_eq, Complex.ofReal_eq_zero] using hwR
  have hnR : ‖ξ‖ ^ 2 ≠ (0 : ℝ) :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hξne)
  have hn : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by cas
  have hs : star (q ξ) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hξ).resolve_right hn)).resolve_right hw
  simpa only [star_star, star_zero, Pi.zero_apply] using congrArg star hs

end NavierStokesR3.WeakFourierUniqueness
