/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Original.Mean.Source.SpatialRegularity
public import Euler.Original.Mean.Strong.Gevrey
public import Euler.Original.Mean.Source.Sobolev

/-!
# Sobolev bounds for the strong source velocity

The coordinate block bounds of the fixed inverse transfer to the velocity of a strong source
solution. Every strong realization has the same coordinate velocity, so the bound `majorant R (d+1)`
holds for all of them.

## Main results

* `velocity_translation_block_gevrey`: the Gevrey bound for the strong velocity.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanSourceStrongSobolev

open MeasureTheory Set InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal
  Euler.MeanCoefficients EulerMeanBoundary EulerMeanHarmonic Euler.MeanSourceInverse
  Euler.MeanVariationalInverse Euler.MeanSourceFixedInverse Euler.MeanSourceSpatialRegularity
  Euler.MeanTimeTranslation Euler.TimeLp Euler.VolterraConvolution Euler.Gevrey
  Euler.ParameterWordGevrey Euler.MeanSourceSobolev Euler.MeanFixedSobolevGevrey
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
    HasDerivWithinAt (extendPath T hT (operatorPath T F.field))
      (operatorPath T F₁.field t) (Icc (0 : ℝ) T) t)
  (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), operatorPath T F.field t (FInv t x) = x)
  (K : ℝ) (hK : 0 ≤ K)
  (hF0 : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
  (hH : ∀ t x v, ⟪H.field t x v, v⟫_ℝ ≤ K * ‖v‖ ^ 2)
  (hsmall : K * (T ^ 2 / 2) + Be * T + boundaryLocalizationC2 * Bc * r ^ 3 * T ≤ 1 / 2)
  (f : TimeLp T L2)
  (s : StrongMeanEvolution T hT FInv (operatorPath T F.field) (operatorPath T F₁.field)
    (boundaryOperator (scaledCutoff ℓ hℓ)) L
    (sourceMeanSolver T hT ℓ hℓ M0.field M0.field.continuous.aestronglyMeasurable
      ‖M0.field‖₊ M0.field.norm_coe_le_norm Be Bc L r hBe hBc hL hr hrquarter hext hcore
      FInv (operatorPath T H.field) K hK hF0 (operatorPath_quadratic_upper T H.field K hH) hsmall f)
        f)
  (hf : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeTranslation T a f))
  (Rc R M CF CF₁ CH CM Cf : ℝ) (hRc : 1024 ≤ Rc)
  (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCH : 0 ≤ CH) (hCM : 0 ≤ CM)
  (hM : 1 ≤ M)
  (hMC : sobolevInverseCost (sourceFixedCoercivity T F F₁ FInv)⁻¹
    (operatorBlockAmplitude ι q T Rc CF CF₁ CH CM scaledBoundaryOperatorAmplitude L) q *
    operatorBlockAmplitude ι q T Rc CF CF₁ CH CM scaledBoundaryOperatorAmplitude L ≤ M)
  (hMD : sobolevInverseCost (sourceFixedCoercivity T F F₁ FInv)⁻¹
    (operatorBlockAmplitude ι q T Rc CF CF₁ CH CM scaledBoundaryOperatorAmplitude L) q *
    forcingBlockAmplitude ι q T Rc CF CF₁ Cf ≤ M)
  (hR : 2 * M * (sobolevCoefficientRadius ι Rc + 1) ≤ R)
  (hFb : ∀ n t x, ‖iteratedFDeriv ℝ n (F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ CF *
      majorant Rc 0 n)
  (hF₁b : ∀ n t x, ‖iteratedFDeriv ℝ n (F₁.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ CF₁ *
      majorant Rc 0 n)
  (hHb : ∀ n t x, ‖iteratedFDeriv ℝ n (H.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ CH *
      majorant Rc 0 n)
  (hMb : ∀ n x, ‖iteratedFDeriv ℝ n (M0.field : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ CM *
      majorant Rc 0 n)
  (d : ℕ)
  (hfb : ∀ n a, block directions q (fun b : ℝ^3 ↦ timeTranslation T b f) n a ≤ Cf *
      majorant R d n)

include hd hℓ1 hInv hF hRight hf hRc hCF hCF₁ hCH hCM hM hMC hMD hR hFb hF₁b hHb hMb hfb

/-- The strong coordinate velocity inherits the bound of the source solver. -/
theorem velocity_translation_block_gevrey (n : ℕ) (a : ℝ^3) :
    block directions q (fun b : ℝ^3 ↦ timeSolenoidalTranslation T b s.velocityLp) n a ≤
      majorant R (d+1) n := by
  have heq := velocity_eq_sourceCoordinates T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r
    hBe hBc hL hr hrquarter hext hcore hInv hF hRight K hK hF0 hH hsmall f s
  have horbit := congrArg (fun v : TimeLp T solenoidalSpace ↦
    fun b : ℝ^3 ↦ timeSolenoidalTranslation T b v) heq
  exact (congrArg
    (fun g : ℝ^3 → TimeLp T solenoidalSpace ↦ block directions q g n a) horbit).trans_le
    (sourceCoordinateSolver_translation_block_gevrey directions hd q T hT ℓ hℓ hℓ1 F F₁ H M0 FInv Be
      Bc L r
      hBe hBc hL hr hrquarter hext hcore hInv hF K hK hF0 hH hsmall f hf
      Rc R M CF CF₁ CH CM Cf hRc hCF hCF₁ hCH hCM hM hMC hMD hR
      hFb hF₁b hHb hMb d hfb n a)


end Euler.MeanSourceStrongSobolev
