/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Mean.Source.Gevrey
public import Euler.Original.Mean.Translation.Physical
import Euler.Original.Mean.Translation.Gram.Basic

/-!
# Spatial regularity of the source mean inverse

Every strong realization of the source solver has the same coordinate velocity. Its spatial
regularity therefore comes from the fixed variational inverse, and then passes through the Gram
inverse and the physical frame `B = F z_t` of (3.26). No spatial regularity of the unknown
fields is assumed.

## Main results

* `velocity_eq_sourceCoordinates`: a strong velocity is the fixed coordinate solve.
* `velocity_translation_contDiff`: smoothness of the translation orbit of `z_t`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanSourceSpatialRegularity

open MeasureTheory Set InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal
  Euler.MeanCoefficients EulerMeanBoundary EulerMeanHarmonic Euler.MeanSourceInverse
  Euler.MeanVariationalInverse Euler.MeanSourceFixedInverse Euler.MeanTimeTranslation Euler.TimeLp
  Euler.VolterraConvolution
open scoped NNReal ContDiff

variable (T : ℝ) (hT : 0 ≤ T) (ℓ : ℝ) (hℓ : 0 < ℓ)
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

include hInv hF hRight

/-- The velocity of any strong realization is the fixed coordinate solve of the forcing. -/
theorem velocity_eq_sourceCoordinates :
    s.velocityLp = sourceCoordinateSolver T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r
      hBe hBc hL hr hrquarter hext hcore hInv hF K hK hF0 hH hsmall f := by
  have hs := StrongMeanEvolution.velocityLp_eq_meanBackward T hT FInv
    (operatorPath T F.field) (operatorPath T F₁.field) (boundaryOperator (scaledCutoff ℓ hℓ)) L
    (sourceMeanSolver T hT ℓ hℓ M0.field M0.field.continuous.aestronglyMeasurable
      ‖M0.field‖₊ M0.field.norm_coe_le_norm Be Bc L r hBe hBc hL hr hrquarter hext hcore
      FInv (operatorPath T H.field) K hK hF0 (operatorPath_quadratic_upper T H.field K hH) hsmall f)
    f s hInv hF hRight
  exact hs.trans (sourceCoordinateSolver_eq_mean T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r
    hBe hBc hL hr hrquarter hext hcore hInv hF K hK hF0 hH hsmall hRight f).symm

/-- A smooth forcing orbit gives a smooth translation orbit of the coordinate velocity `z_t`. -/
theorem velocity_translation_contDiff
    (hf : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeTranslation T a f)) :
    ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a s.velocityLp) := by
  have heq := velocity_eq_sourceCoordinates T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r
    hBe hBc hL hr hrquarter hext hcore hInv hF hRight K hK hF0 hH hsmall f s
  have horbit : (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a s.velocityLp) =
      fun a : ℝ^3 ↦ timeSolenoidalTranslation T a
        (sourceCoordinateSolver T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r
          hBe hBc hL hr hrquarter hext hcore hInv hF K hK hF0 hH hsmall f) :=
    funext (fun a ↦ congrArg (timeSolenoidalTranslation T a) heq)
  exact Eq.mpr (congrArg (fun g : ℝ^3 → TimeLp T solenoidalSpace ↦ ContDiff ℝ ∞ g) horbit)
    (sourceCoordinateSolver_translation_contDiff T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r
      hBe hBc hL hr hrquarter hext hcore hInv hF K hK hF0 hH hsmall f hf)

end Euler.MeanSourceSpatialRegularity
