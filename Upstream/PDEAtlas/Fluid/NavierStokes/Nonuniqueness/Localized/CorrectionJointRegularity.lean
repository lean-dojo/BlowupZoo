/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.CorrectionJointRegularity
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.CorrectionTimeRegularity

/-!
# Joint regularity of the correction field in physical variables

## Motivation

The equation `∂ₜ u_cor = Δ u_cor + Π g` of `CorrectionTimeRegularity` is an identity between
elements of vector `Hᵐ⁺¹`. A classical solution of the equation of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 17) needs it at every point `(t, x)`, for the function
`u_cor(t, x) = t^{-1/2} U_cor(log t, x / √t)`, and PDEAtlas proves this for its fixed point.
Does it hold for every correction of every localization?

## The idea

Yes. For `0 < t ≤ 1` the classical representative of a component of the physical correction in
vector `Hᵐ⁺¹` is the same component of `x ↦ t^{-1/2} U_cor(log t, x / √t)`. Both are
continuous, and they agree almost everywhere. The physical correction is a `C¹` path on `(0, 1)`
in vector `H⁴`, and `H⁴(ℝ³)` controls one derivative more than its embedding into the
continuous functions needs. So the function is `C¹` in `(t, x)`. Evaluation of the classical
representative at a point `x` is a bounded linear functional on `H⁴(ℝ³)`. Applied to the
equation in vector `H⁴` it gives, at every point of `(0, 1) × ℝ³`,

`∂ₜ u_cor(t, x) = Δₓ u_cor(t, x) + (Π g(t))(x)`.

Here the Laplacian of `u_cor(t)`, taken in vector `H⁶`, has the classical Laplacian of the
function as its classical representative.

## Main results

All for **all** localizations `L` of the far field of an unstable profile and **all**
corrections `U_cor` of `L`.

* `classicalRepresentativeCLM_physicalCorrection` (**all** `m` with `3 < 2m`, all `0 < t ≤ 1`,
  all components): the classical representative of the physical correction in vector `Hᵐ⁺¹` is
  `x ↦ t^{-1/2} U_cor(log t, x / √t)`.
* `contDiffOn_one_physicalCorrectionField` (**all** corrections):
  `(t, x) ↦ t^{-1/2} U_cor(log t, x / √t)` is `C¹` on `(0, 1) × ℝ³`.
* `hasDerivAt_physicalCorrectionField` (**all** `t ∈ (0, 1)`, all `x`, all components): the
  equation above, with the classical representative of `Π g(t)` in vector `H⁴`.

## Relations

These are the general form of PDEAtlas's theorems of the same three names. The proofs are those
of PDEAtlas, with its remainder replaced by the remainder of `L` and its path replaced by
`U_cor`. PDEAtlas's objects are the case `UnstableProfile.explicitLocalization` and the path
`ancientLift η (ancientCorrection D R s)`. Uses
`PDE.Hyperbolic.NonlinearWave.Cauchy.contDiffOn_joint_classicalRepresentative` and
`laplacian_classicalRepresentative` of the same namespace, and `hasDerivAt_physicalCorrection`
and `contDiffOn_one_physicalCorrection` of this folder. Used by `PhysicalCoefficients`,
`PhysicalPressure`, `PhysicalVelocityParts` and `PhysicalMomentum`.

## What stays open

Regularity of the function beyond `C¹` is proved in `PhysicalCoefficients`, under a hypothesis
on two coefficient paths. That `Π g` is `-Π((u·∇)u - (ũ·∇)ũ)` is proved in `PhysicalLerayForm`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open HeatEquation.WholeSpace IncompressibleFlow PDE.Analysis.Evolution
open scoped NNReal ENNReal Sobolev Laplacian

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true

variable {D : UnstableProfile} {L : D.Localization} {Uc : ℝ → VectorH 3 3}

/-- For every correction, at a time `0 < t ≤ 1` the classical representative of the physical
correction is the correction part `t^{-1/2} U_cor(log t, x / √t)` of the physical velocity. -/
theorem classicalRepresentativeCLM_physicalCorrection (hUc : L.IsCorrection Uc) {m : ℕ} (hm :
    (3 : ℝ) < 2 * m) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (j : Fin 3) :
    (classicalRepresentativeCLM (three_lt_two_mul_succ_sub_one hm)
        (physicalCorrection L Uc m hm t j) : ℝ^3 → ℝ) =
      fun x ↦ ((Real.sqrt t)⁻¹ • correctionField Uc (Real.log t) ((Real.sqrt t)⁻¹ • x)) j := by
  have hτ : Real.log t ≤ 0 := Real.log_nonpos ht.le ht1
  have hV := isCorrectionLift_correctionLift hUc m hm
  have hf := physicalFactor_log ht
  symm
  refine eq_classicalRepresentativeCLM_of_ae_eq _ _ ?_ ?_
  · exact (PiLp.continuous_apply 2 _ j).comp
      (contDiff_physicalCorrectionField hUc ht ht1).continuous
  · -- the base representative of the correction lift is the correction field
    have hbase : baseRepresentative (correctionLift L Uc m hm (Real.log t) j) =ᵐ[volume]
        fun y ↦ correctionField Uc (Real.log t) y j := by
      have h := classicalRepresentativeCLM_ae (three_lt_two_mul_succ_sub_one hm)
        (correctionLift L Uc m hm (Real.log t) j)
      rw [correctionField_eq_classicalRepresentative hV hτ]
      exact h.symm
    have hcomp := (Measure.quasiMeasurePreserving_smul volume
      (physicalFactor_pos (Real.log t)).ne').ae_eq_comp hbase
    have hdil := dilationWkpCLM_base_ae (by norm_num) (physicalFactor (Real.log t))
      (physicalFactor_pos (Real.log t)).ne' (correctionLift L Uc m hm (Real.log t) j)
    have hsmul := baseRepresentative_smul_ae (physicalFactor (Real.log t))
      (dilationWkpCLM (by norm_num) (physicalFactor (Real.log t))
        (physicalFactor_pos (Real.log t)).ne' (correctionLift L Uc m hm (Real.log t) j))
    simp only [domainMeasure, Measure.restrict_univ] at hsmul hdil
    change _ =ᵐ[volume] baseRepresentative (physicalFactor (Real.log t) •
      dilationWkpCLM (by norm_num) (physicalFactor (Real.log t))
        (physicalFactor_pos (Real.log t)).ne' (correctionLift L Uc m hm (Real.log t) j))
    filter_upwards [hsmul, hdil, hcomp] with x h₁ h₂ h₃
    rw [h₁, h₂]
    simp only [Function.comp_apply] at h₃
    rw [h₃, ← hf, PiLp.smul_apply, smul_eq_mul]

/-- **Joint `C¹` regularity of the correction field.** For every correction, the correction part
`t^{-1/2} U_cor(log t, x / √t)` of the physical velocity is jointly continuously differentiable in
`(t, x)` on `(0, 1) × ℝ³`. -/
theorem contDiffOn_one_physicalCorrectionField (hUc : L.IsCorrection Uc) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ^3 ↦
      (Real.sqrt p.1)⁻¹ • correctionField Uc (Real.log p.1) ((Real.sqrt p.1)⁻¹ • p.2))
      (Ioo 0 1 ×ˢ univ) := by
  have hm : (3 : ℝ) < 2 * ((3 : ℕ) : ℝ) := by norm_num
  have hk : ((3 : ℕ) : ℝ) < 2 * (((3 + 1 : ℕ) : ℝ) - 1) := three_lt_two_mul_succ_sub_one hm
  have hr : ((3 : ℕ) : ℝ) < 2 * (((3 + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - 1) := by norm_num
  refine contDiffOn_piLp' 2 fun j ↦ ?_
  have hu : ContDiffOn ℝ (1 : ℕ) (fun t ↦ physicalCorrection L Uc 3 hm t j) (Ioo 0 1) :=
    (contDiffOn_piLp 2).mp (by exact_mod_cast contDiffOn_one_physicalCorrection hUc 3 hm) j
  have h := PDE.Hyperbolic.NonlinearWave.Cauchy.contDiffOn_joint_classicalRepresentative
    isOpen_Ioo hk hr hu
  refine (h.congr fun p hp ↦ ?_)
  have hp1 := hp.1
  have heq := congrFun (classicalRepresentativeCLM_physicalCorrection hUc hm hp1.1 hp1.2.le j)
    p.2
  exact heq.symm

/-- **The pointwise equation of the correction field.** For every correction, at every `t ∈ (0, 1)`
and `x ∈ ℝ³` each component of the correction part `u_cor(t, x) = t^{-1/2} U_cor(log t, x / √t)` of
the physical velocity has the time derivative `Δₓ u_cor(t, x) + (Π g(t))(x)`, with the continuous
representative of the projected physical forcing in vector `H⁴`. -/
theorem hasDerivAt_physicalCorrectionField (hUc : L.IsCorrection Uc) {t : ℝ} (ht : t ∈ Ioo
    (0 : ℝ) 1) (x : ℝ^3) (j : Fin 3) :
    HasDerivAt (fun t' ↦
        ((Real.sqrt t')⁻¹ • correctionField Uc (Real.log t') ((Real.sqrt t')⁻¹ • x)) j)
      (Δ (fun y ↦ ((Real.sqrt t)⁻¹ • correctionField Uc (Real.log t)
          ((Real.sqrt t)⁻¹ • y)) j) x +
        classicalRepresentativeCLM (three_lt_two_mul_succ_sub_one (by norm_num : (3 : ℝ) <
          2 * ((3 : ℕ) : ℝ))) (leraySobolev 3 (3 + 1) (physicalForcing L Uc 3
            (by norm_num) t) j) x) t := by
  have hm : (3 : ℝ) < 2 * ((3 : ℕ) : ℝ) := by norm_num
  have hm₂ := three_lt_two_mul_succ (three_lt_two_mul_succ hm)
  have hk := three_lt_two_mul_succ_sub_one hm
  have hk₂ := three_lt_two_mul_succ_sub_one hm₂
  -- the evaluation of the `j`-th classical representative at `x`
  let E : VectorH 3 (3 + 1) →L[ℝ] ℝ := (BoundedContinuousFunction.evalCLM ℝ x).comp
    ((classicalRepresentativeCLM hk).comp (PiLp.proj 2 (𝕜 := ℝ) _ j))
  have hd := E.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_physicalCorrection hUc hm ht)
  have heq : (fun t' ↦ ((Real.sqrt t')⁻¹ • correctionField Uc (Real.log t')
      ((Real.sqrt t')⁻¹ • x)) j) =ᶠ[𝓝 t] fun t' ↦ E (physicalCorrection L Uc 3 hm t') := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
    simp only [E, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      BoundedContinuousFunction.evalCLM_apply]
    rw [classicalRepresentativeCLM_physicalCorrection hUc hm ht'.1 ht'.2.le j]
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [E, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
    BoundedContinuousFunction.evalCLM_apply, map_add, vectorLaplacian_apply]
  congr 1
  rw [← PDE.Hyperbolic.NonlinearWave.Cauchy.laplacian_classicalRepresentative hk₂ hk,
    classicalRepresentativeCLM_physicalCorrection hUc hm₂ ht.1 ht.2.le j]

end NavierStokes.Nonuniqueness.UnstableProfile.Localization
