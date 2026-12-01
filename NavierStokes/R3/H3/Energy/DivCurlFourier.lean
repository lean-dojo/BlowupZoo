/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Fourier.WeakUniqueness
import Mathlib.Analysis.Fourier.LpSpace

/-!
# Orthogonality of divergence-free and curl-free L² fields

A square integrable field `W` with zero distributional divergence and a square integrable
field `G` with zero distributional curl are orthogonal in `L²`
(`inner_eq_zero_of_divergence_eq_zero_curl_eq_zero`). On the Fourier side the two
conditions say that `𝓕W(ξ)` is orthogonal to `ξ` and `𝓕G(ξ)` is parallel to `ξ` for almost
every `ξ`, so the pointwise pairing vanishes, and Plancherel returns the result to physical
space.

## Main results

* `inner_eq_zero_of_divergence_eq_zero_curl_eq_zero`: divergence-free and curl-free `L²`
  fields are orthogonal.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators FourierTransform

namespace NavierStokesR3.H3DivCurlFourier

open ProblemStatement
open Comparison (ComplexL2)
open NavierStokes.ProblemStatement (coordinateVector)

/-- Complex tempered distributions on `ℝ³`. -/
abbrev ComplexDistribution := TemperedDistribution ℝ^3 ℂ

/-- The coordinate function `ξ ↦ ξᵢ`, as a complex-valued Fourier multiplier. -/
def coordinate (i : Fin 3) (ξ : ℝ^3) : ℂ := ξ i

/-- The coordinate function is the inner product with the `i`-th basis vector. -/
private theorem coordinate_eq_inner (i : Fin 3) :
    coordinate i = fun ξ : ℝ^3 ↦ (inner ℝ ξ (coordinateVector i) : ℂ) := by
  funext ξ
  simp [coordinate, coordinateVector, EuclideanSpace.inner_single_right]

/-- The coordinate function has temperate growth. -/
private theorem coordinate_temperate (i : Fin 3) : (coordinate i).HasTemperateGrowth := by
  rw [coordinate_eq_inner]
  fun_prop

/-- The tempered distribution `ξᵢ f(ξ)` for `f ∈ L²`. -/
def multiplier (i : Fin 3) (f : ComplexL2) : ComplexDistribution :=
  TemperedDistribution.smulLeftCLM ℂ (coordinate i) (Lp.toTemperedDistribution f)

/-- Evaluation of `ξᵢ f` on a Schwartz test as an integral. -/
private theorem multiplier_apply (i : Fin 3) (f : ComplexL2) (ψ : Comparison.ComplexTest) :
    multiplier i f ψ = ∫ ξ : ℝ^3, coordinate i ξ * f ξ * ψ ξ := by
  simp only [multiplier, TemperedDistribution.smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [SchwartzMap.smulLeftCLM_apply_apply (coordinate_temperate i)]
  simp only [smul_eq_mul]
  ring

/-- The integrand `ξᵢ f(ξ) ψ(ξ)` is integrable for `f ∈ L²` and Schwartz `ψ`. -/
private theorem integrable_coordinate_test (i : Fin 3) (f : ComplexL2)
    (ψ : Comparison.ComplexTest) :
    Integrable (fun ξ : ℝ^3 ↦ coordinate i ξ * f ξ * ψ ξ) := by
  have ht := (SchwartzMap.smulLeftCLM ℂ (coordinate i) ψ).memLp (p := 2) (μ := volume)
  have hi := ht.integrable_mul (Lp.memLp f)
  convert hi using 1
  ext ξ
  simp only [Pi.mul_apply]
  rw [SchwartzMap.smulLeftCLM_apply_apply (coordinate_temperate i)]
  simp only [smul_eq_mul]
  ring

/-- The product `ξᵢ f(ξ)` is locally integrable for `f ∈ L²`. -/
private theorem locallyIntegrable_coordinate (i : Fin 3) (f : ComplexL2) :
    LocallyIntegrable (fun ξ : ℝ^3 ↦ coordinate i ξ * f ξ) volume := by
  have h := ((Lp.memLp f).locallyIntegrable (by norm_num)).locallyIntegrableOn univ
  have hc : Continuous (coordinate i) := by
    rw [coordinate_eq_inner]
    fun_prop
  have hm := h.mul_continuousOn hc.continuousOn
    isClosed_univ.isLocallyClosed
  simpa only [mul_comm] using locallyIntegrableOn_univ.mp hm

/-- Pointwise linear algebra at `ξ ≠ 0`: if `ξ · w = 0` and `ξᵢ gⱼ = ξⱼ gᵢ`, then `g` is a
multiple of `ξ` and `∑ᵢ conj(wᵢ) gᵢ = 0`. -/
private theorem inner_eq_zero_of_coordinate_relations (ξ : ℝ^3) (hξ : ξ ≠ 0)
    (w g : Fin 3 → ℂ)
    (hw : ∑ i : Fin 3, coordinate i ξ * w i = 0)
    (hg : ∀ i j, coordinate i ξ * g j = coordinate j ξ * g i) :
    ∑ i : Fin 3, star (w i) * g i = 0 := by
  have he : ∃ k : Fin 3, coordinate k ξ ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hξ
    ext k
    simpa [coordinate] using hn k
  obtain ⟨k, hk⟩ := he
  have hwc : ∑ i : Fin 3, coordinate i ξ * star (w i) = 0 := by
    have h := congrArg star hw
    simpa [coordinate, mul_comm] using h
  apply (mul_eq_zero.mp (show coordinate k ξ *
      (∑ i : Fin 3, star (w i) * g i) = 0 from ?_)).resolve_left hk
  calc
    coordinate k ξ * (∑ i : Fin 3, star (w i) * g i) =
        ∑ i : Fin 3, star (w i) * (coordinate k ξ * g i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i : Fin 3, star (w i) * (coordinate i ξ * g k) := by grind
    _ = (∑ i : Fin 3, coordinate i ξ * star (w i)) * g k := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [hwc, zero_mul]

/-- The Fourier transform turns `∂ᵢ` into multiplication by `2πi ξᵢ`. -/
private theorem fourier_coordinate_derivative (i : Fin 3) (f : ComplexL2) :
    𝓕 (LineDeriv.lineDerivOp (coordinateVector i) (Lp.toTemperedDistribution f)) =
      (2 * (Real.pi : ℂ) * Complex.I) • multiplier i (𝓕 f) := by
  rw [TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq]
  rw [multiplier, coordinate_eq_inner]

/-- The `L²` pairing of two vector fields as an integral of the pointwise pairing. -/
theorem sum_inner_eq_integral (W G : Fin 3 → ComplexL2) :
    (∑ i : Fin 3, inner ℂ (W i) (G i)) =
      ∫ ξ : ℝ^3, ∑ i : Fin 3, star (W i ξ) * G i ξ := by
  simp only [L2.inner_def, RCLike.inner_apply]
  rw [integral_finsetSum]
  · congr 1
    funext i
    apply integral_congr_ae
    filter_upwards [] with ξ
    change G i ξ * star (W i ξ) = star (W i ξ) * G i ξ
    exact mul_comm _ _
  · intro i _
    exact ((Lp.memLp (W i)).star).integrable_mul (Lp.memLp (G i))

/-- Plancherel orthogonality needs only the distributional divergence and curl
equations and square integrability of the two fields. -/
theorem inner_eq_zero_of_divergence_eq_zero_curl_eq_zero (W G : Fin 3 → ComplexL2)
    (hW : (∑ i : Fin 3, LineDeriv.lineDerivOp (coordinateVector i)
      (Lp.toTemperedDistribution (W i))) = 0)
    (hG : ∀ i j : Fin 3, LineDeriv.lineDerivOp (coordinateVector i)
      (Lp.toTemperedDistribution (G j)) = LineDeriv.lineDerivOp (coordinateVector j)
        (Lp.toTemperedDistribution (G i))) :
    ∑ i : Fin 3, inner ℂ (W i) (G i) = 0 := by
  have hc0 : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  -- Zero divergence: `∑ᵢ ξᵢ 𝓕Wᵢ(ξ) = 0` almost everywhere.
  have hd : ∀ᵐ ξ : ℝ^3 ∂volume, ∑ i : Fin 3, coordinate i ξ * (𝓕 (W i)) ξ = 0 := by
    apply WeakFourierUniqueness.ae_eq_zero_of_integral_schwartz_test_mul_eq_zero
    · exact locallyIntegrable_finsetSum _ fun i _ ↦ locallyIntegrable_coordinate i _
    intro ψ
    have h := congrArg (FourierTransform.fourierCLM ℂ ComplexDistribution) hW
    change 𝓕 (∑ i : Fin 3, LineDeriv.lineDerivOp (coordinateVector i)
        (Lp.toTemperedDistribution (W i))) = 𝓕 (0 : ComplexDistribution) at h
    rw [FourierTransform.fourier_sum, FourierTransform.fourier_zero] at h
    simp_rw [fourier_coordinate_derivative] at h
    rw [← Finset.smul_sum] at h
    have hψ := congrArg (fun T : ComplexDistribution ↦ T ψ)
      ((smul_eq_zero.mp h).resolve_left hc0)
    change (∑ i : Fin 3, multiplier i (𝓕 (W i)) ψ) = 0 at hψ
    simp only [multiplier_apply] at hψ
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ ↦ integrable_coordinate_test i _ ψ]
    exact hψ
  -- Zero curl: `ξᵢ 𝓕Gⱼ(ξ) = ξⱼ 𝓕Gᵢ(ξ)` almost everywhere.
  have hc : ∀ᵐ ξ : ℝ^3 ∂volume, ∀ i j : Fin 3,
      coordinate i ξ * (𝓕 (G j)) ξ = coordinate j ξ * (𝓕 (G i)) ξ := by
    simp only [ae_all_iff]
    intro i j
    have h := congrArg (FourierTransform.fourierCLM ℂ ComplexDistribution) (hG i j)
    change 𝓕 (LineDeriv.lineDerivOp (coordinateVector i)
        (Lp.toTemperedDistribution (G j))) =
      𝓕 (LineDeriv.lineDerivOp (coordinateVector j)
        (Lp.toTemperedDistribution (G i))) at h
    rw [fourier_coordinate_derivative, fourier_coordinate_derivative] at h
    have hm := smul_right_injective ComplexDistribution hc0 h
    have hz : (fun ξ : ℝ^3 ↦ coordinate i ξ * 𝓕 (G j) ξ - coordinate j ξ * 𝓕 (G i) ξ)
        =ᵐ[volume] 0 := by
      apply WeakFourierUniqueness.ae_eq_zero_of_integral_schwartz_test_mul_eq_zero
      · exact (locallyIntegrable_coordinate i _).sub (locallyIntegrable_coordinate j _)
      intro ψ
      have hψ := congrArg (fun T : ComplexDistribution ↦ T ψ) hm
      simp only [multiplier_apply] at hψ
      simp_rw [sub_mul]
      rw [integral_sub (integrable_coordinate_test i _ ψ)
        (integrable_coordinate_test j _ ψ), hψ, sub_self]
    filter_upwards [hz] with ξ hξ
    exact sub_eq_zero.mp hξ
  have hne : ∀ᵐ ξ : ℝ^3 ∂volume, ξ ≠ 0 := by simp [ae_iff]
  have hpt : ∀ᵐ ξ : ℝ^3 ∂volume,
      ∑ i : Fin 3, star ((𝓕 (W i)) ξ) * (𝓕 (G i)) ξ = 0 := by
    filter_upwards [hd, hc, hne] with ξ hdξ hcξ hξ
    exact inner_eq_zero_of_coordinate_relations ξ hξ _ _ hdξ hcξ
  have hF : (∑ i : Fin 3, inner ℂ (W i) (G i)) =
      ∑ i : Fin 3, inner ℂ (𝓕 (W i)) (𝓕 (G i)) :=
    Finset.sum_congr rfl fun i _ ↦ (Lp.inner_fourier_eq (W i) (G i)).symm
  rw [hF, sum_inner_eq_integral]
  exact integral_eq_zero_of_ae hpt

end NavierStokesR3.H3DivCurlFourier
