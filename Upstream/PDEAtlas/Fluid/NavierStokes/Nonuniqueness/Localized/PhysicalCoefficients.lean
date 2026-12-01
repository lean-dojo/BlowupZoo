/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.PhysicalCoefficients
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.CorrectionJointRegularity

/-!
# The physical forcing through coefficient paths

## Motivation

The time bootstrap of `CorrectionTimeRegularity` asks that the physical forcing `g` is as
smooth in time as the correction. PDEAtlas splits `g` for its family into the three kinds of
terms of (2.27) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 17): a forcing path, a
coefficient path applied to the correction, and the convection of the correction. Does the
splitting hold for every localization and every correction?

## The idea

Yes. The convection is homogeneous under the change of variables,
`P_τ ((U·∇) V) = e^τ ((P_τ U)·∇)(P_τ V)`. So for `0 < t ≤ 1`

`g(t) = f(t) + A(t) u_cor(t) - (u_cor(t)·∇) u_cor(t)`,

with `f(t) = t⁻¹ P_{log t} F(log t)` and `A(t) = t⁻¹ P_{log t} (L_far(log t) - B) P_{log t}⁻¹`.
Here `F` and `L_far` are the forcing and the coefficient of the cutoff of `L`, and `B` is the
transport of the linearization at the profile. The paths `f` and `A` are built from the profile
and the remainder of `L` alone. The convection is a bounded bilinear map. So if `f` and `A`
are smooth on `(0, 1)` in every order, `g` is `Cʲ` whenever `u_cor` is, and the time bootstrap
shows that `u_cor` is `Cʲ` for every `j`. A `Cʳ` path in vector `Hʳ⁺⁴` has a classical
representative that is `Cʳ` in `(t, x)`, so `t^{-1/2} U_cor(log t, x / √t)` is smooth.

## Main results

All for **all** localizations `L` of the far field of an unstable profile.

* `physicalCutoffForcing`, `physicalCoefficient` (definitions): `f(t)` in vector `Hᵐ⁺¹`, and
  `A(t)` from vector `Hᵐ⁺²` to vector `Hᵐ⁺¹`.
* `physicalForcing_eq` (**all** corrections, all `m` with `3 < 2m`, all `0 < t ≤ 1`): the splitting.
* `contDiffOn_physicalCorrection_of_coefficients` (**all** corrections, all `j`, all `m` with
  `3 < 2m`): if `f` and `A` are smooth on `(0, 1)` for every `m`, then `u_cor` is `Cʲ` on
  `(0, 1)` in vector `Hᵐ⁺¹`.
* `contDiffOn_physicalCorrectionField_of_coefficients` (**all** corrections): under the same
  hypothesis, `(t, x) ↦ t^{-1/2} U_cor(log t, x / √t)` is smooth on `(0, 1) × ℝ³`.

## Relations

The definitions and proofs are those of PDEAtlas's `physicalCutoffForcing`,
`physicalCoefficient`, `physicalForcing_eq` and the two theorems after it, with its remainder
replaced by the remainder of `L` and its path replaced by `U_cor`. PDEAtlas's objects are the
case `UnstableProfile.explicitLocalization` and the path
`ancientLift η (ancientCorrection D R s)`, which `AncientFamily` of this folder treats. Uses
PDEAtlas's `physicalMap_mixedConvection` and `contDiffOn_physicalCorrection_of_forcing` of this
folder. Used by `PhysicalVelocitySmoothness`, `PhysicalFieldReduction` and `PhysicalLerayForm`.

## What stays open

The smoothness of `f` and `A` in time is a hypothesis in this file. `PhysicalFieldReduction`
reduces it to the smoothness in time of two fields in physical variables, the profile and the
cutoff field, and `PhysicalCutoffSmoothness` proves it for the cutoff field.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open HeatEquation.WholeSpace IncompressibleFlow PDE.Analysis.Evolution
open NavierStokes.SobolevConvection NavierStokes.Selfsimilar
open scoped NNReal ENNReal Sobolev

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true

variable {D : UnstableProfile} (L : D.Localization)

/-- The cutoff forcing in physical variables, `f(t) = t⁻¹ P_{log t} F(log t)`, in vector `Hᵐ⁺¹`. -/
def physicalCutoffForcing (m : ℕ) (t : ℝ) : VectorH 3 (m + 1) :=
  t⁻¹ • physicalMap (m + 1) (Real.log t) (cutoffForcing L (m + 1) (Real.log t))

/-- The linear coefficient in physical variables,
`A(t) = t⁻¹ P_{log t} (L_far(log t) - B) P_{log t}⁻¹`, from vector `Hᵐ⁺²` to vector `Hᵐ⁺¹`, with
the cutoff coefficient `L_far` and the transport `B` of the linearization at the profile. -/
def physicalCoefficient (m : ℕ) (t : ℝ) : VectorH 3 (m + 2) →L[ℝ] VectorH 3 (m + 1) :=
  t⁻¹ • ((physicalMap (m + 1) (Real.log t)).comp ((cutoffCoefficient L (m + 1) (Real.log t) -
    (D.profileCoefficientBounds (m + 1)).transport).comp (physicalMap (m + 2) (-Real.log t))))

variable {L} {Uc : ℝ → VectorH 3 3}

/-- **The physical forcing through coefficient paths.** For every correction and `0 < t ≤ 1`,
`g(t) = f(t) + A(t) u_cor(t) - (u_cor(t)·∇) u_cor(t)` with the physical corrections of orders
`m + 1` and `m + 2`. -/
theorem physicalForcing_eq (hUc : L.IsCorrection Uc) {m : ℕ}
    (hm : (3 : ℝ) < 2 * m) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    physicalForcing L Uc m hm t = physicalCutoffForcing L m t +
      physicalCoefficient L m t (physicalCorrection L Uc (m + 1) (three_lt_two_mul_succ hm) t) -
      mixedConvection (m + 1) (three_lt_two_mul_succ hm) (physicalCorrection L Uc m hm t)
        (physicalCorrection L Uc (m + 1) (three_lt_two_mul_succ hm) t) := by
  have hτ : Real.log t ≤ 0 := Real.log_nonpos ht.le ht1
  rw [physicalForcing, liftForcing, correctionOperator, sub_apply, sub_apply,
    vectorLower_correctionLift_succ hUc hm hτ, map_add, map_sub, map_sub,
    physicalMap_mixedConvection, Real.exp_log ht, smul_add, smul_sub, smul_sub, smul_smul,
    inv_mul_cancel₀ ht.ne', one_smul]
  simp only [physicalCutoffForcing, physicalCoefficient, physicalCorrection,
    smul_apply, ContinuousLinearMap.comp_apply, physicalMap_neg_physicalMap,
    sub_apply, map_sub, smul_sub]
  abel

/-- **Smoothness in time from smooth coefficient paths.** For every correction, if the cutoff
forcing path and the linear coefficient path in physical variables are smooth on `(0, 1)` at every
order, then the physical correction is `Cʲ` on `(0, 1)` with values in every vector `Hᵐ⁺¹`, for
every `j`. -/
theorem contDiffOn_physicalCorrection_of_coefficients (hUc : L.IsCorrection Uc)
    (hf : ∀ m : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalCutoffForcing L m) (Ioo 0 1))
    (hA : ∀ m : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalCoefficient L m) (Ioo 0 1)) :
    ∀ (j m : ℕ) (hm : (3 : ℝ) < 2 * m),
      ContDiffOn ℝ j (physicalCorrection L Uc m hm) (Ioo 0 1) := by
  refine contDiffOn_physicalCorrection_of_forcing hUc fun j hu m hm ↦ ?_
  have hm' := three_lt_two_mul_succ hm
  have hj : (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hc : ContDiffOn ℝ j (fun t ↦ physicalCutoffForcing L m t +
      physicalCoefficient L m t (physicalCorrection L Uc (m + 1) hm' t) -
      mixedConvection (m + 1) hm' (physicalCorrection L Uc m hm t)
        (physicalCorrection L Uc (m + 1) hm' t)) (Ioo 0 1) :=
    (((hf m).of_le hj).add (((hA m).of_le hj).clm_apply (hu (m + 1) hm'))).sub
      (((mixedConvection (m + 1) hm').contDiff.comp_contDiffOn (hu m hm)).clm_apply
        (hu (m + 1) hm'))
  exact hc.congr fun t ht ↦ physicalForcing_eq hUc hm ht.1 ht.2.le

/-- **Joint smoothness of the correction field from smooth coefficient paths.** Under the
hypotheses of `contDiffOn_physicalCorrection_of_coefficients`, the correction part
`t^{-1/2} U_cor(log t, x / √t)` of the physical velocity is jointly smooth on `(0, 1) × ℝ³`. -/
theorem contDiffOn_physicalCorrectionField_of_coefficients (hUc : L.IsCorrection Uc)
    (hf : ∀ m : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalCutoffForcing L m) (Ioo 0 1))
    (hA : ∀ m : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalCoefficient L m) (Ioo 0 1)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ^3 ↦
      (Real.sqrt p.1)⁻¹ • correctionField Uc (Real.log p.1) ((Real.sqrt p.1)⁻¹ • p.2))
      (Ioo 0 1 ×ˢ univ) := by
  refine contDiffOn_infty.mpr fun r ↦ ?_
  have hm : (3 : ℝ) < 2 * ((r + 3 : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hk := three_lt_two_mul_succ_sub_one hm
  have hr : ((3 : ℕ) : ℝ) < 2 * (((r + 3 + 1 : ℕ) : ℝ) - (r : ℝ) - 1) := by
    push_cast
    linarith
  refine contDiffOn_piLp' 2 fun j ↦ ?_
  have hu : ContDiffOn ℝ r (fun t ↦ physicalCorrection L Uc (r + 3) hm t j) (Ioo 0 1) :=
    (contDiffOn_piLp 2).mp (contDiffOn_physicalCorrection_of_coefficients hUc hf hA r
      (r + 3) hm) j
  have h := PDE.Hyperbolic.NonlinearWave.Cauchy.contDiffOn_joint_classicalRepresentative
    isOpen_Ioo hk hr hu
  refine h.congr fun p hp ↦ ?_
  have heq := congrFun (classicalRepresentativeCLM_physicalCorrection hUc hm hp.1.1
    hp.1.2.le j) p.2
  exact heq.symm

end NavierStokes.Nonuniqueness.UnstableProfile.Localization
