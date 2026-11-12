/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Source.VariationalInverse
public import Euler.Original.Mean.Source.OperatorRegularity

/-!
# The source mean inverse on a fixed spatial Hilbert space

The mean inverse of §3.3 solves (3.24) for the coordinate velocity `z_t` in the time L² space of
solenoidal fields. That solve is a bounded operator `sourceCoordinateSolver` on a fixed Hilbert
space, so that spatial translation acts on its input and output. The boundary lower bound needed for
coercivity comes from the harmonic localization estimate behind (3.23). The coefficients are bounded
smooth matrix fields and smooth compact cutoffs. The fixed solver agrees with the source mean
solver, and its translation orbit is smooth whenever the forcing orbit is.

## Main definitions

* `sourceFixedForm`: the source form on fixed solenoidal coordinates.
* `sourceCoordinateSolver`: the Lax-Milgram solver `f ↦ z_t`.

## Main results

* `sourceFixedForm_coercive`: coercivity under (3.11).
* `sourceCoordinateSolver_eq_mean`: agreement with the source mean solver.
* `sourceCoordinateSolver_translation_contDiff`: smoothness of the solution orbit.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanSourceFixedInverse

open MeasureTheory Set InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal
  Euler.MeanCoefficients EulerMeanBoundary EulerMeanHarmonic Euler.MeanSourceInverse
  Euler.MeanVariationalInverse Euler.MeanFixedSpaceInverse Euler.MeanSourceOperatorRegularity
  Euler.MeanTimeTranslation Euler.TimeLp Euler.CoerciveProjection
open scoped NNReal ContDiff

-- Reuse the nested Hilbert-space instances in the source solver construction.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

variable (T : ℝ) (hT : 0 ≤ T) (ℓ : ℝ) (hℓ : 0 < ℓ)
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

/-- The full source form on fixed solenoidal derivative coordinates. -/
@[expose] def sourceFixedForm : TimeLp T solenoidalSpace →L[ℝ] TimeLp T solenoidalSpace :=
  fixedMeanOperator T hT (operatorPath T F.field) (operatorPath T F₁.field)
    (operatorPath T H.field) (multiplier M0.field) (boundaryOperator (scaledCutoff ℓ hℓ)) L

/-- The coercivity constant of the fixed source form, built from the inverse-frame bound. -/
@[expose] def sourceFixedCoercivity : ℝ :=
  fixedMeanCoercivity T (operatorPath T F.field) (operatorPath T F₁.field) FInv

include hT in
/-- The coercivity constant of the fixed source form is positive. -/
theorem sourceFixedCoercivity_pos : 0 < sourceFixedCoercivity T F F₁ FInv :=
  fixedMeanCoercivity_pos T hT (operatorPath T F.field) (operatorPath T F₁.field) FInv

include hBe hBc hL hr hrquarter hext hcore hInv hF K hK hF0 hH hsmall in
/-- Under the quadratic-form bounds and the smallness condition (3.11) the fixed form is coercive.
-/
theorem sourceFixedForm_coercive (v : TimeLp T solenoidalSpace) :
    sourceFixedCoercivity T F F₁ FInv*‖v‖^2 ≤ ⟪sourceFixedForm T hT ℓ hℓ F F₁ H M0 L v,v⟫_ℝ :=
  fixedMeanOperator_coercive T hT (operatorPath T F.field) (operatorPath T F₁.field)
    (operatorPath T H.field) (multiplier M0.field) (boundaryOperator (scaledCutoff ℓ hℓ)) L
    FInv hInv hF K (effectiveNegativeBound Be Bc r) hK
    (effectiveNegativeBound_nonneg Be Bc r hBe hBc hr) hF0
    (operatorPath_quadratic_upper T H.field K hH)
    (scaled_mean_boundary_lower_bound ℓ hℓ M0.field M0.field.continuous.aestronglyMeasurable
      ‖M0.field‖₊ M0.field.norm_coe_le_norm Be Bc L r hBe hBc hL hr hrquarter hext hcore)
    (smallness_effectiveNegativeBound T K Be Bc r hsmall) v

/-- The coordinate mean solver `f ↦ z_t` on the fixed Hilbert space, the Lax-Milgram inverse of
the coercive fixed form. -/
@[expose] def sourceCoordinateSolver : TimeLp T L2 →L[ℝ] TimeLp T solenoidalSpace :=
  (coerciveInverse (sourceFixedForm T hT ℓ hℓ F F₁ H M0 L) (sourceFixedCoercivity T F F₁ FInv)
    (sourceFixedCoercivity_pos T hT F F₁ FInv)
    (sourceFixedForm_coercive T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r hBe hBc hL hr hrquarter
      hext hcore hInv hF K hK hF0 hH hsmall)).comp
    (-(fixedMeanPrimitive T hT (operatorPath T F.field) (operatorPath T F₁.field)).adjoint)

/-- The fixed solver agrees with the source mean solver in coordinates. -/
theorem sourceCoordinateSolver_eq_mean
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), operatorPath T F.field t (FInv t x) = x)
    (f : TimeLp T L2) :
    sourceCoordinateSolver T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r hBe hBc hL hr hrquarter
      hext hcore hInv hF K hK hF0 hH hsmall f =
    meanBackward T hT FInv (operatorPath T F.field) (operatorPath T F₁.field) hInv
      (sourceMeanSolver T hT ℓ hℓ M0.field M0.field.continuous.aestronglyMeasurable
        ‖M0.field‖₊ M0.field.norm_coe_le_norm Be Bc L r hBe hBc hL hr hrquarter hext hcore
        FInv (operatorPath T H.field) K hK hF0
        (operatorPath_quadratic_upper T H.field K hH) hsmall f) :=
  fixedMeanSolver_eq_mean T hT (operatorPath T F.field) (operatorPath T F₁.field)
    (operatorPath T H.field) (multiplier M0.field) (boundaryOperator (scaledCutoff ℓ hℓ)) L
    FInv hInv hF K (effectiveNegativeBound Be Bc r) hK
    (effectiveNegativeBound_nonneg Be Bc r hBe hBc hr) hF0
    (operatorPath_quadratic_upper T H.field K hH)
    (scaled_mean_boundary_lower_bound ℓ hℓ M0.field M0.field.continuous.aestronglyMeasurable
      ‖M0.field‖₊ M0.field.norm_coe_le_norm Be Bc L r hBe hBc hL hr hrquarter hext hcore)
    (smallness_effectiveNegativeBound T K Be Bc r hsmall) hRight f

/-- A smooth forcing orbit gives a smooth orbit of the source solution. Coercivity and the
regularity of the inverse come from the source data. -/
theorem sourceCoordinateSolver_translation_contDiff (f : TimeLp T L2)
    (hf : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeTranslation T a f)) :
    ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a
      (sourceCoordinateSolver T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r hBe hBc hL hr hrquarter
        hext hcore hInv hF K hK hF0 hH hsmall f)) :=
  sourceSolution_translation_contDiff T hT F F₁ H M0 (scaledCutoff ℓ hℓ) L
    (sourceFixedCoercivity T F F₁ FInv) (sourceFixedCoercivity_pos T hT F F₁ FInv)
    (sourceFixedForm_coercive T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r hBe hBc hL hr hrquarter
      hext hcore hInv hF K hK hF0 hH hsmall) f hf

end Euler.MeanSourceFixedInverse
