/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Original.Analysis.Bounded.Coefficient.Jets

public import Euler.Original.Mean.Source.Gevrey
public import Euler.Original.Mean.Fixed.SobolevGevrey
public import Euler.Mean.Boundary.Regularity.ScaledGevrey

/-!
# Sobolev word estimates for the source mean inverse

The fixed source inverse maps factorial block bounds on the forcing orbit to factorial block
bounds on the coordinate velocity. Blocks are ordered spatial derivatives of L² translation
orbits, as in the Sobolev part of Lemma 3.2. Taking `q = 6` gives the fixed `H⁶` endpoint
without spending six extra factorial shifts. All constants are independent of the grade.

## Main results

* `sourceCoordinateSolver_translation_block_gevrey`: the Sobolev estimate of Lemma 3.2 for the
  solver.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 7.4, 8.3 and 8.4.
-/

public section

noncomputable section

namespace Euler.MeanSourceSobolev

open MeasureTheory Set InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal
  Euler.MeanCoefficients EulerMeanBoundary EulerMeanHarmonic Euler.MeanSourceFixedInverse
  Euler.MeanTimeTranslation Euler.MeanOperatorTranslation Euler.TimeLp Euler.Gevrey
  Euler.OperatorGevreyCalculus Euler.ParameterWordGevrey Euler.MeanSourceGevrey
  Euler.MeanFixedSobolevGevrey
open scoped NNReal ContDiff

variable {ι : Type*} [Fintype ι]
  (directions : ι → ℝ^3) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (T : ℝ) (hT : 0 ≤ T) (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
  (F F₁ H : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (ℝ^3 →L[ℝ] ℝ^3))
  (M0 : BoundedSmoothField (ℝ^3 →L[ℝ] ℝ^3)) (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  (Be Bc L r : ℝ) (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc)
  (hL : boundaryLocalizationC1 * Bc ≤ L) (hr : 0 ≤ r) (hrquarter : r ≤ 1 / 4)
  (hext : ∀ x, r ≤ ‖ℓ • x‖ → ∀ v : ℝ^3, -Be * ‖v‖ ^ 2 ≤ ⟪M0.field x v, v⟫_ℝ)
  (hcore : ∀ x, ‖ℓ • x‖ < r → ∀ v : ℝ^3, -Bc * ‖v‖ ^ 2 ≤ ⟪M0.field x v, v⟫_ℝ)
  (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (operatorPath T F.field t x) = x)
  (hF : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (Euler.VolterraConvolution.extendPath T hT (operatorPath T F.field))
      (operatorPath T F₁.field t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K)
  (hF0 : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
  (hH : ∀ t x v, ⟪H.field t x v, v⟫_ℝ ≤ K * ‖v‖ ^ 2)
  (hsmall : K * (T ^ 2 / 2) + Be * T + boundaryLocalizationC2 * Bc * r ^ 3 * T ≤ 1 / 2)

include hd hℓ1 in
/-- The Sobolev estimate of Lemma 3.2 for the coordinate solver: a forcing bound at radius `R`
gives the coordinate velocity bound at the same radius with one extra shift. -/
theorem sourceCoordinateSolver_translation_block_gevrey
    (f : TimeLp T L2) (hf : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeTranslation T a f))
    (Rc R M CF CF₁ CH CM Cf : ℝ) (hRc : 1024 ≤ Rc)
    (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCH : 0 ≤ CH) (hCM : 0 ≤ CM)
    (hM : 1 ≤ M)
    (hMC : sobolevInverseCost (sourceFixedCoercivity T F F₁ FInv)⁻¹
      (operatorBlockAmplitude ι q T Rc CF CF₁ CH CM scaledBoundaryOperatorAmplitude L) q*
      operatorBlockAmplitude ι q T Rc CF CF₁ CH CM scaledBoundaryOperatorAmplitude L ≤ M)
    (hMD : sobolevInverseCost (sourceFixedCoercivity T F F₁ FInv)⁻¹
      (operatorBlockAmplitude ι q T Rc CF CF₁ CH CM scaledBoundaryOperatorAmplitude L) q*
      forcingBlockAmplitude ι q T Rc CF CF₁ Cf ≤ M)
    (hR : 2*M*(sobolevCoefficientRadius ι Rc+1) ≤ R)
    (hFb : ∀ n t x, ‖iteratedFDeriv ℝ n (F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤
      CF*majorant Rc 0 n)
    (hF₁b : ∀ n t x, ‖iteratedFDeriv ℝ n (F₁.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤
      CF₁*majorant Rc 0 n)
    (hHb : ∀ n t x, ‖iteratedFDeriv ℝ n (H.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤
      CH*majorant Rc 0 n)
    (hMb : ∀ n x, ‖iteratedFDeriv ℝ n (M0.field : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤
      CM*majorant Rc 0 n)
    (d : ℕ)
    (hfb : ∀ n a, block directions q (fun b : ℝ^3 ↦ timeTranslation T b f) n a ≤
      Cf*majorant R d n)
    (n : ℕ) (a : ℝ^3) :
    block directions q (fun b : ℝ^3 ↦ timeSolenoidalTranslation T b
      (sourceCoordinateSolver T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r hBe hBc hL hr hrquarter
        hext hcore hInv hF K hK hF0 hH hsmall f)) n a ≤ majorant R (d+1) n := by
  have hRc0 : 0 ≤ Rc := (by norm_num : (0 : ℝ) ≤ 1024).trans hRc
  have hFr : ContDiff ℝ ∞ (fun b : ℝ^3 ↦ translatePath T b (operatorPath T F.field)) := by
    simpa only [translatePath_operatorPath] using operatorPathTranslation_contDiff T F
  have hF₁r : ContDiff ℝ ∞ (fun b : ℝ^3 ↦ translatePath T b (operatorPath T F₁.field)) := by
    simpa only [translatePath_operatorPath] using operatorPathTranslation_contDiff T F₁
  have hHr : ContDiff ℝ ∞ (fun b : ℝ^3 ↦ translatePath T b (operatorPath T H.field)) := by
    simpa only [translatePath_operatorPath] using operatorPathTranslation_contDiff T H
  have hMr : ContDiff ℝ ∞ (fun b : ℝ^3 ↦ translateOperator b (multiplier M0.field)) := by
    simpa only [translateOperator_multiplier] using multiplierTranslation_contDiff M0
  have hAr : ContDiff ℝ ∞
      (fun b : ℝ^3 ↦ translateOperator b (boundaryOperator (scaledCutoff ℓ hℓ))) := by
    simpa only [translateOperator_boundary] using scaledBoundaryOperator_contDiff ℓ hℓ
  have hAb (k b) : ‖iteratedFDeriv ℝ k
      (fun y : ℝ^3 ↦ translateOperator y (boundaryOperator (scaledCutoff ℓ hℓ))) b‖ ≤
      scaledBoundaryOperatorAmplitude*majorant Rc 0 k := by
    have h := scaledBoundaryOperator_gevrey ℓ hℓ hℓ1 k b
    apply (show ‖iteratedFDeriv ℝ k
      (fun y : ℝ^3 ↦ translateOperator y (boundaryOperator (scaledCutoff ℓ hℓ))) b‖ ≤
      scaledBoundaryOperatorAmplitude*majorant 1024 0 k by
        simpa only [translateOperator_boundary] using h).trans
    exact mul_le_mul_of_nonneg_left (majorant_radius_mono 1024 Rc (by norm_num) hRc 0 k)
      scaledBoundaryOperatorAmplitude_nonneg
  exact solution_translation_block_gevrey directions hd q T hT (operatorPath T F.field)
    (operatorPath T F₁.field)
    (operatorPath T H.field) (multiplier M0.field) (boundaryOperator (scaledCutoff ℓ hℓ)) L
    (sourceFixedCoercivity T F F₁ FInv) (sourceFixedCoercivity_pos T hT F F₁ FInv)
    (sourceFixedForm_coercive T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r hBe hBc hL hr hrquarter
      hext hcore hInv hF K hK hF0 hH hsmall)
    hFr hF₁r hHr hMr hAr f hf Rc R M CF CF₁ CH CM scaledBoundaryOperatorAmplitude Cf
    hRc0 hM hMC hMD hR
    (translatedPath_bound T F Rc CF hRc0 hCF hFb)
    (translatedPath_bound T F₁ Rc CF₁ hRc0 hCF₁ hF₁b)
    (translatedPath_bound T H Rc CH hRc0 hCH hHb)
    (translatedMultiplier_bound M0 Rc CM hRc0 hCM hMb) hAb d hfb n a

end Euler.MeanSourceSobolev
