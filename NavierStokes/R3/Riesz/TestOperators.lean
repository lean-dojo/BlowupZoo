/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Riesz.L2Bounds
import NavierStokes.R3.Sobolev.SmoothL6
import NavierStokes.R3.Sobolev.LpNormTools
import NavierStokes.R3.Fourier.TestDerivatives
import NavierStokes.R3.Riesz.LinearityDecay
import PDE.FDeriv.PartialDeriv.Energy

/-!
# Differential identities for the Riesz test operators

The operators here are the inverse Fourier integrals `Comparison.rieszTest`.
Differentiation uses their integrable Fourier moments.

## Main results

* `partial_rieszTest_eq`: coordinate derivatives commute with the Riesz test.
* `lpNorm_six_rieszTest_le`: the homogeneous `L⁶` estimate for the Riesz test.
* `pressurePair_laplacianCLM`: the canonical pressure functional solves the Poisson
  equation on tests.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.5: the identity `Δπ* = -∑ ∂ᵢ∂ⱼ gᵢⱼ` for (10.16).
-/

noncomputable section

open MeasureTheory
open scoped ContDiff FourierTransform RealInnerProductSpace BigOperators ENNReal

namespace NavierStokesR3.RieszTestOperators

open ProblemStatement Comparison
open HarmonicTestFunctionals PDE
open NavierStokes.ProblemStatement (partialDeriv_eq_fderiv_coordinateVector)

/-- A coordinate derivative, retained as a Schwartz function. -/
abbrev partialTest (k : Fin 3) (ψ : ComplexTest) : ComplexTest :=
  LineDeriv.lineDerivOpCLM ℂ ComplexTest (NavierStokes.ProblemStatement.coordinateVector k) ψ

/-- Evaluation of `partialTest`. -/
theorem partialTest_apply (k : Fin 3) (ψ : ComplexTest) (x : ℝ^3) :
    partialTest k ψ x = ∂[k] (fun y ↦ ψ y) x := rfl

/-- The Fourier transform of a directional derivative of a Schwartz function. -/
private theorem fourier_pderivTest (ψ : ComplexTest) (d ξ : ℝ^3) :
    (FourierTransform.fourierCLE ℂ ComplexTest (LineDeriv.lineDerivOpCLM ℂ ComplexTest d ψ)) ξ =
      (2 * Real.pi * Complex.I) * (⟪ξ, d⟫ : ℂ) *
        (FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ := by
  have hD : Integrable (fderiv ℝ (fun y ↦ ψ y)) :=
    (SchwartzMap.fderivCLM ℂ ℝ^3 ℂ ψ).integrable
  change 𝓕 (fun x ↦ fderiv ℝ (fun y ↦ ψ y) x d) ξ = _
  rw [← Real.fourier_continuousLinearMap_apply hD,
    Real.fourier_fderiv ψ.integrable ψ.differentiable hD]
  simp only [VectorFourier.fourierSMulRight_apply, _root_.neg_apply, Complex.real_smul,
    smul_eq_mul, Complex.ofReal_neg, FourierTransform.fourierCLE_apply, SchwartzMap.fourier_coe]
  erw [innerSL_apply_apply]
  ring

/-- An integrable first Fourier moment permits differentiation of the inverse
Fourier integral in every direction. -/
theorem fderiv_fourierInv_apply {f : ℝ^3 → ℂ} (hf : Integrable f)
    (hf1 : Integrable (fun ξ : ℝ^3 ↦ ‖ξ‖ * ‖f ξ‖)) (x d : ℝ^3) :
    fderiv ℝ (𝓕⁻ f) x d =
      𝓕⁻ (fun ξ : ℝ^3 ↦
        (2 * Real.pi * Complex.I) * (⟪ξ, d⟫ : ℂ) * f ξ) x := by
  let L : ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ :=
    -(innerSL ℝ : ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ)
  have hL : L.toLinearMap₁₂ = -innerₗ ℝ^3 := rfl
  have hR : Integrable (VectorFourier.fourierSMulRight L f) := by
    refine (hf1.const_mul (2 * Real.pi * ‖L‖)).mono'
      hf.aestronglyMeasurable.fourierSMulRight ?_
    filter_upwards with ξ
    exact (VectorFourier.norm_fourierSMulRight_le L f ξ).trans_eq (by ring)
  have hd : fderiv ℝ (𝓕⁻ f) x =
      𝓕⁻ (VectorFourier.fourierSMulRight L f) x := by
    simpa only [FourierTransform.fourierInv, hL] using
      (VectorFourier.hasFDerivAt_fourierIntegral L hf hf1 x).fderiv
  rw [hd]
  have heval : (𝓕⁻ (VectorFourier.fourierSMulRight L f) x) d =
      𝓕⁻ (fun ξ ↦ VectorFourier.fourierSMulRight L f ξ d) x := by
    simpa only [FourierTransform.fourierInv, hL] using
      (Real.fourierIntegral_continuousLinearMap_apply'
        (L := L) (a := d) (w := x) hR)
  rw [heval]
  apply congrArg (fun g : ℝ^3 → ℂ ↦ 𝓕⁻ g x)
  funext ξ
  simp only [L, VectorFourier.fourierSMulRight_apply, _root_.neg_apply, Complex.real_smul,
    smul_eq_mul, Complex.ofReal_neg]
  erw [innerSL_apply_apply]
  ring

/-- Riesz transforms commute with directional derivatives on Schwartz inputs. -/
private theorem pderiv_rieszTest (i j : Fin 3) (ψ : ComplexTest) (d x : ℝ^3) :
    fderiv ℝ (rieszTest i j ψ) x d =
      rieszTest i j (LineDeriv.lineDerivOpCLM ℂ ComplexTest d ψ) x := by
  change fderiv ℝ (𝓕⁻ (fun ξ : ℝ^3 ↦
      (rieszSymbol i j ξ : ℂ) * (FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ)) x d = _
  rw [fderiv_fourierInv_apply (integrable_rieszMultiplier i j ψ)
    (by simpa only [pow_one] using integrable_pow_mul_norm_rieszMultiplier i j ψ 1)]
  unfold rieszTest
  apply congrArg (fun g : ℝ^3 → ℂ ↦ 𝓕⁻ g x)
  funext ξ
  rw [fourier_pderivTest]
  ring

/-- Coordinate derivatives commute with the Riesz test. -/
private theorem partial_rieszTest_eq (i j : Fin 3) (ψ : ComplexTest) (k : Fin 3) :
    (∂[k] (rieszTest i j ψ)) = rieszTest i j (partialTest k ψ) :=
  funext fun x ↦ pderiv_rieszTest i j ψ (NavierStokes.ProblemStatement.coordinateVector k) x

/-- The derivatives of the Riesz test are square integrable. -/
private theorem memLp_partial_rieszTest (i j : Fin 3) (ψ : ComplexTest) (k : Fin 3) :
    MemLp (∂[k] (rieszTest i j ψ)) 2 volume := by
  rw [partial_rieszTest_eq]
  exact memLp_rieszTest i j (partialTest k ψ)

/-- The sum of the derivative norms of the Riesz test is square integrable. -/
private theorem memLp_partial_norm_sum (i j : Fin 3) (ψ : ComplexTest) :
    MemLp (fun x : ℝ^3 ↦ ∑ k : Fin 3,
      ‖∂[k] (rieszTest i j ψ) x‖) 2 volume := by
  exact MeasureTheory.memLp_finsetSum Finset.univ
    (fun k _ ↦ (memLp_partial_rieszTest i j ψ k).norm)

/-- The complete spatial derivative has a finite `L²` norm. -/
private theorem memLp_fderiv_rieszTest (i j : Fin 3) (ψ : ComplexTest) :
    MemLp (fderiv ℝ (rieszTest i j ψ)) 2 volume := by
  have hC1 : ContDiff ℝ 1 (rieszTest i j ψ) :=
    (contDiff_rieszTest i j ψ).of_le (by simp)
  refine (memLp_partial_norm_sum i j ψ).mono'
    (hC1.continuous_fderiv (by simp)).aestronglyMeasurable ?_
  filter_upwards with x
  exact (fderiv ℝ (rieszTest i j ψ) x).norm_le_sum_norm_apply_single

/-- The Riesz test lies in `L⁶`. -/
theorem memLp_rieszTest_six (i j : Fin 3) (ψ : ComplexTest) :
    MemLp (rieszTest i j ψ) 6 volume :=
  smooth_memLp_six ((contDiff_rieszTest i j ψ).of_le (by simp))
    (memLp_rieszTest i j ψ) (memLp_fderiv_rieszTest i j ψ)

/-- The homogeneous `L⁶` estimate needed in the pressure flux: Sobolev embedding for the
Riesz test, whose derivative has at most three times the `L²` norm of the input's. -/
theorem lpNorm_six_rieszTest_le (i j : Fin 3) (ψ : ComplexTest) :
    comparisonLpNorm 6 (rieszTest i j ψ) ≤
      3 * (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure ℝ^3) 2 : ℝ) *
        comparisonLpNorm 2 (fderiv ℝ (fun y ↦ ψ y)) := by
  -- The Riesz test contracts the `L²` norm of each coordinate derivative, and the three
  -- coordinate columns control the full derivative.
  have hpart (k : Fin 3) : comparisonLpNorm 2 (∂[k] (rieszTest i j ψ)) ≤
      comparisonLpNorm 2 (∂[k] (fun y ↦ ψ y)) := by
    have hψ : MemLp (∂[k] (fun y ↦ ψ y)) 2 volume :=
      (partialTest k ψ).memLp 2 two_ne_zero volume
    have h : (∫ x : ℝ^3, ‖∂[k] (rieszTest i j ψ) x‖ ^ 2) ≤
        ∫ x : ℝ^3, ‖∂[k] (fun y ↦ ψ y) x‖ ^ 2 := by
      rw [partial_rieszTest_eq]
      simpa only [partialTest_apply] using integral_norm_sq_rieszTest_le i j (partialTest k ψ)
    change l2Sq (∂[k] (rieszTest i j ψ)) ≤ l2Sq (∂[k] (fun y ↦ ψ y)) at h
    rw [← LpNormTools.lpNorm_two_sq_eq_l2Sq
        (memLp_partial_rieszTest i j ψ k).aestronglyMeasurable,
      ← LpNormTools.lpNorm_two_sq_eq_l2Sq hψ.aestronglyMeasurable] at h
    exact (sq_le_sq₀ (MeasureTheory.lpNorm_nonneg) (MeasureTheory.lpNorm_nonneg)).mp h
  have hD : comparisonLpNorm 2 (fderiv ℝ (rieszTest i j ψ)) ≤
      3 * comparisonLpNorm 2 (fderiv ℝ (fun y ↦ ψ y)) := by
    have hDψ : MemLp (fderiv ℝ (fun y ↦ ψ y)) 2 volume :=
      (SchwartzMap.fderivCLM ℂ ℝ^3 ℂ ψ).memLp 2 two_ne_zero volume
    calc
      comparisonLpNorm 2 (fderiv ℝ (rieszTest i j ψ)) ≤
          comparisonLpNorm 2 (fun x : ℝ^3 ↦ ∑ k : Fin 3,
            ‖∂[k] (rieszTest i j ψ) x‖) := by
        apply LpNormTools.lpNorm_mono_of_norm_le (memLp_partial_norm_sum i j ψ)
        intro x
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
        exact (fderiv ℝ (rieszTest i j ψ) x).norm_le_sum_norm_apply_single
      _ ≤ ∑ k : Fin 3, comparisonLpNorm 2 (fun x : ℝ^3 ↦
          ‖∂[k] (rieszTest i j ψ) x‖) := by
        simpa only [comparisonLpNorm, Finset.sum_fn] using
          MeasureTheory.lpNorm_sum_le (s := Finset.univ)
            (fun k _ ↦ (memLp_partial_rieszTest i j ψ k).norm)
            (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      _ = ∑ k : Fin 3, comparisonLpNorm 2 (∂[k] (rieszTest i j ψ)) := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [comparisonLpNorm, lpNorm,
          eLpNorm_norm _ (memLp_partial_rieszTest i j ψ k).aestronglyMeasurable]
      _ ≤ ∑ k : Fin 3, comparisonLpNorm 2 (∂[k] (fun y ↦ ψ y)) :=
        Finset.sum_le_sum fun k _ ↦ hpart k
      _ ≤ ∑ _k : Fin 3, comparisonLpNorm 2 (fderiv ℝ (fun y ↦ ψ y)) :=
        Finset.sum_le_sum fun k _ ↦
          LpNormTools.lpNorm_mono_of_norm_le hDψ (norm_partialDeriv_le_norm_fderiv k _)
      _ = 3 * comparisonLpNorm 2 (fderiv ℝ (fun y ↦ ψ y)) := by simp
  have h := smooth_eLpNorm_six_toReal_le
    ((contDiff_rieszTest i j ψ).of_le (by simp))
    (memLp_rieszTest i j ψ) (memLp_fderiv_rieszTest i j ψ)
  change comparisonLpNorm 6 (rieszTest i j ψ) ≤
    (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure ℝ^3) 2 : ℝ) *
      comparisonLpNorm 2 (fderiv ℝ (rieszTest i j ψ)) at h
  calc
    _ ≤ (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure ℝ^3) 2 : ℝ) *
        comparisonLpNorm 2 (fderiv ℝ (rieszTest i j ψ)) := h
    _ ≤ (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure ℝ^3) 2 : ℝ) *
        (3 * comparisonLpNorm 2 (fderiv ℝ (fun y ↦ ψ y))) :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    _ = _ := by ring

/-- Applying the test operator to the ordinary Laplacian recovers the negative
mixed derivative. The multiplier identity is valid also at frequency zero. -/
private theorem rieszTest_laplacianCLM (i j : Fin 3) (ψ : ComplexTest) (x : ℝ^3) :
    rieszTest i j (laplacianCLM ψ) x =
      -(partialCLM i (partialCLM j ψ)) x := by
  have hmult (ξ : ℝ^3) :
      (rieszSymbol i j ξ : ℂ) *
          (FourierTransform.fourierCLE ℂ ComplexTest (laplacianCLM ψ)) ξ =
        (FourierTransform.fourierCLE ℂ ComplexTest (-(partialCLM i (partialCLM j ψ)))) ξ := by
    rw [map_neg]
    change (rieszSymbol i j ξ : ℂ) *
        (FourierTransform.fourierCLE ℂ ComplexTest (laplacianCLM ψ)) ξ =
      -((FourierTransform.fourierCLE ℂ ComplexTest (partialCLM i (partialCLM j ψ))) ξ)
    rw [fourier_laplacianCLM_apply, fourier_partialCLM_apply, fourier_partialCLM_apply]
    have hsymbol : (rieszSymbol i j ξ : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) =
        -((ξ i : ℂ) * (ξ j : ℂ)) := by
      exact_mod_cast rieszSymbol_mul_norm_sq i j ξ
    calc
      _ = -(4 * (Real.pi : ℂ) ^ 2) *
          ((rieszSymbol i j ξ : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
            (FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ := by ring
      _ = _ := by
        rw [hsymbol]
        ring_nf
        simp [Complex.I_sq]
  have hfun : (fun ξ : ℝ^3 ↦ (rieszSymbol i j ξ : ℂ) *
      (FourierTransform.fourierCLE ℂ ComplexTest (laplacianCLM ψ)) ξ) =
      (FourierTransform.fourierCLE ℂ ComplexTest (-(partialCLM i (partialCLM j ψ))) :
        ℝ^3 → ℂ) := funext hmult
  unfold rieszTest
  rw [hfun]
  have hinv := congrArg (fun φ : ComplexTest ↦ φ x)
    ((FourierTransform.fourierCLE ℂ ComplexTest).symm_apply_apply
      (-(partialCLM i (partialCLM j ψ))))
  simpa only [FourierTransform.fourierCLE_symm_apply, SchwartzMap.fourierInv_coe] using! hinv

/-- The canonical pressure functional solves the test-function Poisson equation. -/
theorem pressurePair_laplacianCLM (i j : Fin 3) (g : ℝ^3 → ℝ) (ψ : ComplexTest) :
    pressurePair i j g (laplacianCLM ψ) =
      -(∫ x : ℝ^3, (g x : ℂ) * (partialCLM i (partialCLM j ψ)) x) := by
  simp only [pressurePair, rieszTest_laplacianCLM, mul_neg, integral_neg]

end NavierStokesR3.RieszTestOperators
