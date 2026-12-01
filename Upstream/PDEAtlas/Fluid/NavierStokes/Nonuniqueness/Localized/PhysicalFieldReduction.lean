/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.PhysicalFieldReduction
public import
    Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.PhysicalVelocitySmoothness

/-!
# The coefficient paths through the physical fields

## Motivation

`PhysicalCoefficients` reduces the smoothness of the solution in time to that of two paths `f`
and `A`, which are defined by conjugation with the change of variables. PDEAtlas shows for its
explicit cutoff that they are the forcing `F` and the coefficient `L_far` of (2.27) of Hou,
Wang and Yang (arXiv:2509.25116v3, p. 17), and the transport of the linearization, written
with the fields in physical variables. Is this so for every localization?

## The idea

Yes. The transport by a smooth field and the `L⁴` convection of two smooth fields are covariant
under the change of variables `P_τ v = e^{-τ/2} v(e^{-τ/2} ·)`. At `τ = log t` they become `t`
times the same expressions of the dilated fields, and the change of variables commutes with the
Leray projection `Π`. The factor `t⁻¹` in `f` and `A` cancels this `t`. So for `t > 0`

`A(t) v = -Π(u_cut·∇v + v·∇u_cut) - (ũ·∇v + v·∇ũ)`,
`f(t) = -Π(u_cut·∇u_cut + ũ·∇u_cut + u_cut·∇ũ)`,

with the cutoff field `u_cut(t)` of `L` and the profile `ũ(t) = t^{-1/2} Ũ(· / √t)` in physical
variables, taken in `W^{k,∞}` for `A` and in `W^{k,4}` for `f`. Each path is a bounded linear
or bilinear map applied to the fields. So it is smooth in `t` where the fields are smooth paths.

## Main results

* `physicalCoefficient_eq`, `physicalCutoffForcing_eq` (**all** localizations, all `m`, all
  `t > 0`): the two formulas.
* `contDiffOn_physicalCoefficient_of_fields`, `contDiffOn_physicalCutoffForcing_of_fields`
  (**all** localizations, all `m`): `A` is smooth on `(0, 1)` if the cutoff field and the
  profile are smooth paths on `(0, 1)` in every `W^{k,∞}`, and `f` if they are in every `W^{k,4}`.
* `contDiffOn_physicalCorrection_of_fields`, `contDiffAt_physicalVelocity_of_fields`,
  `physical_time_regularity_of_fields` (**all** localizations, all corrections): under these
  four hypotheses the physical correction is `Cʲ` on `(0, 1)` in vector `Hᵐ⁺¹` for all `j` and
  all `m` with `3 < 2m`, and the physical velocity is smooth at every point of `(0, 1) × ℝ³`.

## Relations

These are the general form of PDEAtlas's `physicalCoefficient_eq`, `physicalCutoffForcing_eq`,
`physical_time_regularity_of_fields` and the theorems between them. The proofs are those of
PDEAtlas, with its remainder replaced by the remainder of `L` and its path replaced by `U_cor`.
PDEAtlas's objects are the case `UnstableProfile.explicitLocalization` and the path
`ancientLift η (ancientCorrection D R s)`. Uses PDEAtlas's `physicalMap_profileConvection`,
`physicalMap_lebesgueConvection` and `UnstableProfile.transport_eq_profileConvection`, and
`contDiffOn_physicalCorrection_of_coefficients` and
`contDiffAt_physicalVelocity_of_coefficients` of this folder. Used by `PhysicalTimeRegularity`
and `PhysicalLerayForm`.

## What stays open

The smoothness of the four field paths is a hypothesis in this file. For the profile it is
proved in PDEAtlas, and `PhysicalTimeRegularity` uses that. For the cutoff field it is proved
in `PhysicalCutoffSmoothness`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open HeatEquation.WholeSpace IncompressibleFlow PDE.Analysis.Evolution
open NavierStokes.SobolevConvection NavierStokes.Selfsimilar
open scoped NNReal ENNReal Sobolev

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true

variable {D : UnstableProfile} {L : D.Localization}

/-- **The linear coefficient through physical fields.** For `t > 0`, the linear coefficient
path is the projected transport by the physical cutoff field minus the unprojected transport
by the physical profile. -/
theorem physicalCoefficient_eq {m : ℕ} {t : ℝ} (ht : 0 < t) :
    physicalCoefficient L m t = profileTransport (m + 1) (physicalCutoffSobolev L (m + 2)
      le_top t) - profileConvection (m + 1) (physicalProfileWkTop D (m + 2) t) := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hexp : Real.exp (Real.log t) = t := Real.exp_log ht
  have hUc : cutoffSobolev L (m + 1 + 1) le_top (Real.log t) =
      vectorWkpOfContDiff (cutoffFieldFn L (Real.log t)) (contDiff_cutoffFieldFn L _)
        (fun j _ ↦ memLp_iteratedFDeriv_cutoffFieldFn L le_top (Real.log t) j) := rfl
  have hU : D.velocityWkTop (m + 1 + 1) = vectorWkpOfContDiff D.U D.contDiff_U
      (fun j _ ↦ D.memLp_top_iteratedFDeriv j) := rfl
  have hcut := physicalMap_profileConvection (m + 1) (Real.log t)
    (contDiff_cutoffFieldFn L (Real.log t))
    (fun j _ ↦ memLp_iteratedFDeriv_cutoffFieldFn L le_top (Real.log t) j) w
  have hprof := physicalMap_profileConvection (m + 1) (Real.log t) D.contDiff_U
    (fun j _ ↦ D.memLp_top_iteratedFDeriv j) w
  rw [hexp, ← hUc] at hcut
  rw [hexp, ← hU] at hprof
  have h₁ : physicalMap (m + 1) (Real.log t) (cutoffCoefficient L (m + 1) (Real.log t)
      (physicalMap (m + 2) (-Real.log t) w)) =
      t • profileTransport (m + 1) (physicalCutoffSobolev L (m + 2) le_top t) w := by
    rw [cutoffCoefficient_apply, map_neg, ← leraySobolev_physicalMap, hcut, map_smul,
      ← smul_neg, profileTransport_apply]
    rfl
  have h₂ : physicalMap (m + 1) (Real.log t) ((D.profileCoefficientBounds (m + 1)).transport
      (physicalMap (m + 2) (-Real.log t) w)) =
      t • profileConvection (m + 1) (physicalProfileWkTop D (m + 2) t) w := by
    rw [UnstableProfile.transport_eq_profileConvection, hprof]
    rfl
  change t⁻¹ • physicalMap (m + 1) (Real.log t) ((cutoffCoefficient L (m + 1) (Real.log t) -
    (D.profileCoefficientBounds (m + 1)).transport) (physicalMap (m + 2) (-Real.log t) w)) = _
  rw [sub_apply, map_sub, h₁, h₂, ← smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul,
    sub_apply]

/-- **The cutoff forcing through physical fields.** For `t > 0`, the cutoff forcing path is
`-Π(u_cut·∇u_cut + ũ·∇u_cut + u_cut·∇ũ)` with the physical cutoff field `u_cut = -e^{tΔ} w` and
the physical profile `ũ` in `L⁴`-based Sobolev spaces. -/
theorem physicalCutoffForcing_eq {m : ℕ} {t : ℝ} (ht : 0 < t) :
    physicalCutoffForcing L m t = -leraySobolev 3 (m + 1)
      (lebesgueConvection (m + 1) (physicalCutoffSobolev L (m + 1) le_rfl t)
          (physicalCutoffSobolev L (m + 2) le_rfl t) +
        lebesgueConvection (m + 1) (physicalProfileWkFour D (m + 1) t)
          (physicalCutoffSobolev L (m + 2) le_rfl t) +
        lebesgueConvection (m + 1) (physicalCutoffSobolev L (m + 1) le_rfl t)
          (physicalProfileWkFour D (m + 2) t)) := by
  have hexp : Real.exp (Real.log t) = t := Real.exp_log ht
  set τ := Real.log t with hτ
  have hc := fun j ↦ memLp_iteratedFDeriv_cutoffFieldFn L le_rfl τ j
  have hu := fun j ↦ D.derivatives_memLp_four j
  have h₁ := physicalMap_lebesgueConvection (m + 1) τ (contDiff_cutoffFieldFn L τ)
    (contDiff_cutoffFieldFn L τ) (fun j _ ↦ hc j) (fun j _ ↦ hc j)
  have h₂ := physicalMap_lebesgueConvection (m + 1) τ D.contDiff_U
    (contDiff_cutoffFieldFn L τ) (fun j _ ↦ hu j) (fun j _ ↦ hc j)
  have h₃ := physicalMap_lebesgueConvection (m + 1) τ (contDiff_cutoffFieldFn L τ)
    D.contDiff_U (fun j _ ↦ hc j) (fun j _ ↦ hu j)
  rw [hexp] at h₁ h₂ h₃
  have hconv : physicalMap (m + 1) τ (cutoffConvection L (m + 1) τ) = t •
      (lebesgueConvection (m + 1) (physicalCutoffSobolev L (m + 1) le_rfl t)
          (physicalCutoffSobolev L (m + 2) le_rfl t) +
        lebesgueConvection (m + 1) (physicalProfileWkFour D (m + 1) t)
          (physicalCutoffSobolev L (m + 2) le_rfl t) +
        lebesgueConvection (m + 1) (physicalCutoffSobolev L (m + 1) le_rfl t)
          (physicalProfileWkFour D (m + 2) t)) := by
    have e₁ : physicalMap (m + 1) τ (lebesgueConvection (m + 1)
        (cutoffSobolev L (m + 1) le_rfl τ) (cutoffSobolev L (m + 1 + 1) le_rfl τ)) =
        t • lebesgueConvection (m + 1) (physicalCutoffSobolev L (m + 1) le_rfl t)
          (physicalCutoffSobolev L (m + 2) le_rfl t) := h₁
    have e₂ : physicalMap (m + 1) τ (lebesgueConvection (m + 1) (D.velocityWkFour (m + 1))
        (cutoffSobolev L (m + 1 + 1) le_rfl τ)) =
        t • lebesgueConvection (m + 1) (physicalProfileWkFour D (m + 1) t)
          (physicalCutoffSobolev L (m + 2) le_rfl t) := h₂
    have e₃ : physicalMap (m + 1) τ (lebesgueConvection (m + 1)
        (cutoffSobolev L (m + 1) le_rfl τ) (D.velocityWkFour (m + 1 + 1))) =
        t • lebesgueConvection (m + 1) (physicalCutoffSobolev L (m + 1) le_rfl t)
          (physicalProfileWkFour D (m + 2) t) := h₃
    rw [smul_add, smul_add]
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) ((map_add _ _ _).trans
      (congrArg₂ (· + ·) e₁ e₂)) e₃)
  have hF : cutoffForcing L (m + 1) τ =
      -leraySobolev 3 (m + 1) (cutoffConvection L (m + 1) τ) := rfl
  calc physicalCutoffForcing L m t
      = t⁻¹ • physicalMap (m + 1) τ (cutoffForcing L (m + 1) τ) := rfl
    _ = t⁻¹ • -leraySobolev 3 (m + 1)
        (physicalMap (m + 1) τ (cutoffConvection L (m + 1) τ)) := by
      rw [hF, map_neg, leraySobolev_physicalMap]
    _ = _ := by
      have key : ∀ Y : VectorH 3 (m + 1),
          t⁻¹ • -leraySobolev 3 (m + 1) (t • Y) = -leraySobolev 3 (m + 1) Y := fun Y ↦ by
        rw [map_smul, smul_neg, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      rw [hconv]
      exact key _

/-! ### Smoothness of the coefficient paths from smooth physical fields -/

/-- The linear coefficient path is smooth on `(0, 1)` when the physical cutoff field and the
physical profile are smooth paths in every `W^{k,∞}`. -/
theorem contDiffOn_physicalCoefficient_of_fields
    (hcut : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalCutoffSobolev L k le_top) (Ioo 0 1))
    (hprof : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalProfileWkTop D k) (Ioo 0 1)) (m : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (physicalCoefficient L m) (Ioo 0 1) := by
  let _ : NormedSpace ℝ (Fin 3 → W^{m + 1 + 1,∞}(ℝ^3)) := Pi.normedSpace
  let _ : NormedSpace ℝ (Fin 3 → W^{m + 1,∞}(ℝ^3)) := Pi.normedSpace
  let _ : NormedSpace ℝ (Fin 3 → Fin 3 → W^{m + 1,∞}(ℝ^3)) := Pi.normedSpace
  have h₁ : ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ profileTransport (m + 1)
      (physicalCutoffSobolev L (m + 2) le_top t)) (Ioo 0 1) :=
    (profileTransportCLM (n := 3) (m + 1)).contDiff.comp_contDiffOn (hcut (m + 2))
  have h₂ : ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ profileConvection (m + 1)
      (physicalProfileWkTop D (m + 2) t)) (Ioo 0 1) :=
    ((velocityTransportCLM (n := 3) (m + 1)).contDiff.comp_contDiffOn
      ((profileVelocity (n := 3) (m + 1)).contDiff.comp_contDiffOn (hprof (m + 2)))).add
      ((stretchingCLM (n := 3) (m + 1)).contDiff.comp_contDiffOn
        ((profileGradient (n := 3) (m + 1)).contDiff.comp_contDiffOn (hprof (m + 2))))
  exact (h₁.sub h₂).congr fun t ht ↦ physicalCoefficient_eq ht.1

/-- The cutoff forcing path is smooth on `(0, 1)` when the physical cutoff field and the physical
profile are smooth paths in every `W^{k,4}`. -/
theorem contDiffOn_physicalCutoffForcing_of_fields
    (hcut : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalCutoffSobolev L k le_rfl) (Ioo 0 1))
    (hprof : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalProfileWkFour D k) (Ioo 0 1)) (m : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (physicalCutoffForcing L m) (Ioo 0 1) := by
  let _ : NormedSpace ℝ (Fin 3 → W^{m + 1,4}(ℝ^3)) := Pi.normedSpace
  let _ : NormedSpace ℝ (Fin 3 → W^{m + 1 + 1,4}(ℝ^3)) := Pi.normedSpace
  have hL := (lebesgueConvection (n := 3) (m + 1)).isBoundedBilinearMap.contDiff
    (n := (⊤ : ℕ∞))
  have h : ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ -leraySobolev 3 (m + 1)
      (lebesgueConvection (m + 1) (physicalCutoffSobolev L (m + 1) le_rfl t)
          (physicalCutoffSobolev L (m + 2) le_rfl t) +
        lebesgueConvection (m + 1) (physicalProfileWkFour D (m + 1) t)
          (physicalCutoffSobolev L (m + 2) le_rfl t) +
        lebesgueConvection (m + 1) (physicalCutoffSobolev L (m + 1) le_rfl t)
          (physicalProfileWkFour D (m + 2) t))) (Ioo 0 1) :=
    ((leraySobolev 3 (m + 1)).contDiff.comp_contDiffOn
      (((hL.comp_contDiffOn ((hcut (m + 1)).prodMk (hcut (m + 2)))).add
        (hL.comp_contDiffOn ((hprof (m + 1)).prodMk (hcut (m + 2))))).add
        (hL.comp_contDiffOn ((hcut (m + 1)).prodMk (hprof (m + 2)))))).neg
  exact h.congr fun t ht ↦ physicalCutoffForcing_eq ht.1

variable {Uc : ℝ → VectorH 3 3}

/-- **Time regularity from smooth physical fields.** For every correction, if the physical cutoff
field `-e^{tΔ} w` and the physical profile `t^{-1/2} Ũ(x / √t)` are smooth paths on `(0, 1)` in
every `W^{k,∞}` and every `W^{k,4}`, then the physical correction is `Cʲ` on `(0, 1)` in the vector
`Hᵐ⁺¹` for every `j` and every `m` with `3 < 2m`, that is `m ≥ 2`. -/
theorem contDiffOn_physicalCorrection_of_fields (hUc : L.IsCorrection Uc)
    (hcut : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalCutoffSobolev L k le_top) (Ioo 0 1))
    (hcut₄ : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalCutoffSobolev L k le_rfl) (Ioo 0 1))
    (hprof : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalProfileWkTop D k) (Ioo 0 1))
    (hprof₄ : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalProfileWkFour D k) (Ioo 0 1)) :
    ∀ (j m : ℕ) (hm : (3 : ℝ) < 2 * m),
      ContDiffOn ℝ j (physicalCorrection L Uc m hm) (Ioo 0 1) :=
  contDiffOn_physicalCorrection_of_coefficients hUc
    (contDiffOn_physicalCutoffForcing_of_fields hcut₄ hprof₄)
    (contDiffOn_physicalCoefficient_of_fields hcut hprof)

/-- **Smoothness of the physical velocity from smooth physical fields.** Under the hypotheses of
`contDiffOn_physicalCorrection_of_fields`, the physical velocity is smooth at every point of
`(0, 1) × ℝ³`. -/
theorem contDiffAt_physicalVelocity_of_fields (hUc : L.IsCorrection Uc)
    (hcut : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalCutoffSobolev L k le_top) (Ioo 0 1))
    (hcut₄ : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalCutoffSobolev L k le_rfl) (Ioo 0 1))
    (hprof : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalProfileWkTop D k) (Ioo 0 1))
    (hprof₄ : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalProfileWkFour D k) (Ioo 0 1))
    {z : ℝ^(3 + 1)} (hz : z ∈ IncompressibleFlow.finiteTimeDomain 3 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (physicalVelocity L Uc) z :=
  contDiffAt_physicalVelocity_of_coefficients hUc
    (contDiffOn_physicalCutoffForcing_of_fields hcut₄ hprof₄)
    (contDiffOn_physicalCoefficient_of_fields hcut hprof) hz

/-- **Time regularity in physical variables and joint smoothness, from smooth physical fields.**
For every correction, if the physical cutoff field `-e^{tΔ} w` and the
physical profile `t^{-1/2} Ũ(x / √t)` are smooth paths on `(0, 1)` in every `W^{k,∞}` and every
`W^{k,4}`, then the physical correction `t^{-1/2} U_cor(log t, x / √t)` is `Cʲ` on `(0, 1)` with
values in the vector `Hᵐ⁺¹` for every `j` and every `m` with `3 < 2m`, that is `m ≥ 2`, and the
physical velocity is smooth at every point of `(0, 1) × ℝ³`. -/
theorem physical_time_regularity_of_fields (hUc : L.IsCorrection Uc)
    (hcut : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalCutoffSobolev L k le_top) (Ioo 0 1))
    (hcut₄ : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalCutoffSobolev L k le_rfl) (Ioo 0 1))
    (hprof : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalProfileWkTop D k) (Ioo 0 1))
    (hprof₄ : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalProfileWkFour D k) (Ioo 0 1)) :
    (∀ (j m : ℕ) (hm : (3 : ℝ) < 2 * m),
        ContDiffOn ℝ j (physicalCorrection L Uc m hm) (Ioo 0 1)) ∧
      ∀ z ∈ IncompressibleFlow.finiteTimeDomain 3 1,
        ContDiffAt ℝ (⊤ : ℕ∞) (physicalVelocity L Uc) z :=
  ⟨contDiffOn_physicalCorrection_of_fields hUc hcut hcut₄ hprof hprof₄,
    fun _ hz ↦ contDiffAt_physicalVelocity_of_fields hUc hcut hcut₄ hprof hprof₄ hz⟩

end NavierStokes.Nonuniqueness.UnstableProfile.Localization
