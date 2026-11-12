/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Fixed.SpaceInverse
import Euler.Mean.Strong.Estimates
import Euler.Analysis.Time.Lp.Coefficient.Map

/-!
# Parameter regularity of the fixed mean form

Restricting a spatial operator to the solenoidal subspace is a bounded linear map. The time
multipliers, the `H¹` transport, the initial trace and the full mean form of (3.21) are
therefore bounded linear or bilinear in the coefficient paths, and inherit their parameter
regularity. This is the input for differentiating the mean inverse in the spatial translation
parameter.

## Main definitions

* `framePathRestriction`: restriction of operator paths to `L²σ`.

## Main results

* `contDiff_fixedMeanOperator`: the fixed mean operator is as regular as its coefficients.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanFixedCoefficientRegularity

open Set ContinuousLinearMap Euler.TimeLp Euler.TerminalTimePrimitive EulerMeanSolenoidal
  Euler.MeanVariationalInverse Euler.MeanFixedSpaceInverse Euler.MeanVariationalOperator
  Euler.TimeLpCoefficientMap Euler.TransverseGramInverse
open scoped ContDiff

private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedAddCommGroup (L2 →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) :=
  inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) :=
  inferInstance

/-- Restriction of an operator on L² to the solenoidal subspace `L²σ`, as a bounded linear map. -/
@[expose] def frameRestriction : (L2 →L[ℝ] L2) →L[ℝ] (solenoidalSpace →L[ℝ] L2) := by
  exact ContinuousLinearMap.flip (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (E' := L2 →L[ℝ] L2) (F' := solenoidalSpace →L[ℝ] L2)
    (G' := solenoidalSpace →L[ℝ] L2) (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (compL ℝ solenoidalSpace L2 L2) solenoidalSpace.subtypeL

/-- Restriction to `L²σ` of a continuous path of operators on L², as a bounded linear map. -/
@[expose] def framePathRestriction (T : ℝ) :
    letI : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
    letI : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
    C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) →L[ℝ] C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) := by
  haveI : ContinuousAdd (solenoidalSpace →L[ℝ] L2) := by infer_instance
  exact ContinuousLinearMap.compLeftContinuous (M := L2 →L[ℝ] L2)
    (M₂ := solenoidalSpace →L[ℝ] L2) ℝ (Icc (0 : ℝ) T) frameRestriction

/-- Evaluation of the restricted frame path. -/
@[simp] theorem framePathRestriction_apply (T : ℝ) (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) :
    framePathRestriction T F = solenoidalFrame T F := by rfl

/-- Restriction of operator paths to `L²σ` has norm at most one. -/
theorem framePathRestriction_norm (T : ℝ) :
    letI : NormedAddCommGroup (L2 →L[ℝ] L2) := inferInstance
    letI : NormedSpace ℝ (L2 →L[ℝ] L2) := inferInstance
    letI : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
    letI : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
    letI : NormedAddCommGroup C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) := inferInstance
    ‖framePathRestriction T‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro F
  simpa only [framePathRestriction_apply, one_mul] using solenoidalFrame_norm_le T F

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (T : ℝ) (hT : 0 ≤ T)
  (F F₁ H : P → C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  (M0 A : P → L2 →L[ℝ] L2) (L : ℝ) {n : ℕ∞ω}

/-- A `C^n` family of frame paths gives a `C^n` family of restricted frame paths. -/
theorem contDiff_solenoidalFrame (hF : ContDiff ℝ n F) :
    letI : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
    letI : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
    letI : NormedAddCommGroup C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) := inferInstance
    ContDiff ℝ n (fun p ↦ solenoidalFrame T (F p)) := by
  change ContDiff ℝ n ((framePathRestriction T) ∘ F)
  exact ContDiff.comp (g := framePathRestriction T) (f := F)
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
      (E := C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
      (F := C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2)) (framePathRestriction T)) hF

/-- The fixed derivative map is `C^n` in the parameter when `F` and `F₁` are. -/
theorem contDiff_fixedMeanDerivative (hF : ContDiff ℝ n F) (hF₁ : ContDiff ℝ n F₁) :
    ContDiff ℝ n (fun p ↦ fixedMeanDerivative T hT (F p) (F₁ p)) :=
  contDiff_productDerivative T hT (fun p ↦ solenoidalFrame T (F p))
    (fun p ↦ solenoidalFrame T (F₁ p)) (contDiff_solenoidalFrame T F hF)
    (contDiff_solenoidalFrame T F₁ hF₁)

/-- The fixed primitive map is `C^n` in the parameter when `F` and `F₁` are. -/
theorem contDiff_fixedMeanPrimitive (hF : ContDiff ℝ n F) (hF₁ : ContDiff ℝ n F₁) :
    ContDiff ℝ n (fun p ↦ fixedMeanPrimitive T hT (F p) (F₁ p)) :=
  contDiff_const.clm_comp (contDiff_fixedMeanDerivative T hT F F₁ hF hF₁)

/-- The fixed mean operator, including the boundary term, is `C^n` in the parameter when `F`, `F₁`,
`H`, `M0` and `A` are. -/
theorem contDiff_fixedMeanOperator
    (hF : ContDiff ℝ n F) (hF₁ : ContDiff ℝ n F₁) (hH : ContDiff ℝ n H)
    (hM0 : ContDiff ℝ n M0) (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun p ↦ fixedMeanOperator T hT (F p) (F₁ p) (H p) (M0 p) (A p) L) := by
  have hD := contDiff_fixedMeanDerivative T hT F F₁ hF hF₁
  have hDadj : ContDiff ℝ n (fun p ↦ (fixedMeanDerivative T hT (F p) (F₁ p)).adjoint) :=
    (realAdjoint (U := TimeLp T solenoidalSpace) (E := TimeLp T L2)).contDiff.comp hD
  have hHC := contDiff_timeMultiplier T hT H hH
  have hC : ContDiff ℝ n (fun p ↦ M0 p+L • A p) := hM0.add (hA.const_smul L)
  have hbase : ContDiff ℝ n (fun p ↦
      meanOperator (primitiveTimeLp T hT) (initialTrace T hT)
        (timeMultiplier T hT (H p)) (M0 p+L • A p)) := by
    exact (contDiff_const.sub (contDiff_const.clm_comp (hHC.clm_comp contDiff_const))).add
      (contDiff_const.clm_comp (hC.clm_comp contDiff_const))
  exact hDadj.clm_comp (hbase.clm_comp hD)

/-- The momentum form of the mean problem is `C^n` in the parameter when `F`, `F₁` and `A` are.
-/
theorem contDiff_meanMomentumOperator
    (hF : ContDiff ℝ n F) (hF₁ : ContDiff ℝ n F₁) (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun p ↦ meanMomentumOperator T hT (F p) (F₁ p) (A p) L) := by
  have hD := contDiff_fixedMeanDerivative T hT F F₁ hF hF₁
  have hP := contDiff_fixedMeanPrimitive T hT F F₁ hF hF₁
  have hR : ContDiff ℝ n (fun p ↦ fixedMeanTrace T hT (F p) (F₁ p)) :=
    contDiff_const.clm_comp hD
  have hDa : ContDiff ℝ n (fun p ↦ (fixedMeanDerivative T hT (F p) (F₁ p)).adjoint) :=
    (realAdjoint (U := TimeLp T solenoidalSpace) (E := TimeLp T L2)).contDiff.comp hD
  have hPa : ContDiff ℝ n (fun p ↦ (fixedMeanPrimitive T hT (F p) (F₁ p)).adjoint) :=
    (realAdjoint (U := TimeLp T solenoidalSpace) (E := TimeLp T L2)).contDiff.comp hP
  have hRa : ContDiff ℝ n (fun p ↦ (fixedMeanTrace T hT (F p) (F₁ p)).adjoint) :=
    (realAdjoint (U := TimeLp T solenoidalSpace) (E := L2)).contDiff.comp hR
  have hM := contDiff_timeMultiplier T hT (fun p ↦ solenoidalFrame T (F p))
    (contDiff_solenoidalFrame T F hF)
  have hM₁ := contDiff_timeMultiplier T hT (fun p ↦ solenoidalFrame T (F₁ p))
    (contDiff_solenoidalFrame T F₁ hF₁)
  exact ((hDa.clm_comp hM).sub (hPa.clm_comp hM₁)).add
    ((hRa.clm_comp (hA.clm_comp hR)).const_smul L)

end Euler.MeanFixedCoefficientRegularity
