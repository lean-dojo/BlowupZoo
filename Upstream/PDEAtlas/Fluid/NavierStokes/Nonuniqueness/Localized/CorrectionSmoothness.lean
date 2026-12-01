/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.CorrectionSmoothness
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.PhysicalVelocity

/-!
# Spatial smoothness of the correction field

## Motivation

Hou, Wang and Yang (arXiv:2509.25116v3, p. 20) bootstrap the correction to all spatial Sobolev
orders and conclude that the solution is smooth at positive times. PDEAtlas draws the spatial
part of this conclusion for its fixed point above its threshold radius: `U_cor(τ, ·)` is a
smooth function for `τ ≤ 0`. Is this true of every correction of every localization?

## The idea

Yes. By `exists_correctionLift` a correction is, on `τ ≤ 0`, a continuous path in vector `Hᵐ⁺¹`
for every `m ≥ 2`. The Sobolev embedding of `Hᵐ(ℝ³)` into `Cʳ` for `3 < 2 (m - r)` gives each
component of such a lift a classical representative. This representative is continuous and
agrees almost everywhere with the component of `U_cor(τ)`, so it is the component of the
correction field. So the correction field is `Cʳ` for every `r`. A lift in vector `H⁴` is
continuous in `τ`, and then its classical representative is continuous in `(τ, ξ)`. This gives
joint continuity on `τ ≤ 0`. The change of variables `τ = log t`, `ξ = x / √t` carries both
statements to `0 < t ≤ 1`.

## Main results

All for **all** localizations `L` of the far field of an unstable profile.

* `correctionField_eq_classicalRepresentative` (**all** paths, all `m` with `3 < 2m`, all lifts
  `V` of the path to vector `Hᵐ⁺¹`, all `τ ≤ 0`): the correction field at `τ` is the classical
  representative of `V(τ)`.
* `contDiff_correctionField` (**all** corrections, all `τ ≤ 0`): `ξ ↦ U_cor(τ, ξ)` is smooth.
* `continuousOn_correctionField` (**all** corrections): `(τ, ξ) ↦ U_cor(τ, ξ)` is continuous on
  `τ ≤ 0`.
* `contDiff_physicalCorrectionField` (**all** corrections, all `0 < t ≤ 1`):
  `x ↦ t^{-1/2} U_cor(log t, x / √t)` is smooth.
* `continuousOn_physicalCorrectionField` (**all** corrections): this function is continuous in
  `(t, x)` on `(0, 1] × ℝ³`.

## Relations

These are the general form of PDEAtlas's `contDiff_correctionField`,
`continuousOn_correctionField` and the other theorems of the same names. The proofs are those
of PDEAtlas, with its remainder replaced by the remainder of `L` and its path replaced by
`U_cor`. PDEAtlas's objects are the case `UnstableProfile.explicitLocalization` and the path
`ancientLift η (ancientCorrection D R s)`. Uses PDEAtlas's `three_lt_two_mul_succ_sub_one`,
`contDiff_classicalRepresentativeCLM` and `continuous_classicalRepresentativeCLM`, and
`exists_correctionLift` of this folder. Used by `CorrectionJointRegularity`,
`PhysicalVelocityParts`, `PhysicalLerayForm`, `PhysicalMomentum` and `PhysicalEnergyClass`.

## What stays open

Regularity in time is not proved here. It starts in `CorrectionTimeRegularity`. A correction is
constrained on `τ ≤ 0` only, so nothing is proved for `τ > 0`, that is for `t > 1`.
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace PDE.Analysis.Evolution
open scoped Sobolev

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true

variable {D : UnstableProfile} {L : D.Localization} {Uc : ℝ → VectorH 3 3}

/-- At a time `τ ≤ 0` the correction field of a path is the classical representative of every
lift of the path. -/
theorem correctionField_eq_classicalRepresentative {m : ℕ} {hm : (3 : ℝ) < 2 * m}
    {V : ℝ → VectorH 3 (m + 1)} (hV : IsCorrectionLift L Uc m hm V) {τ : ℝ} (hτ : τ ≤ 0) :
    correctionField Uc τ = fun ξ ↦ WithLp.toLp 2 fun j ↦
      classicalRepresentativeCLM (three_lt_two_mul_succ_sub_one hm) (V τ j) ξ := by
  refine continuousRepresentative_eq ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ (classicalRepresentativeCLM _ (V τ j)).continuous)) ?_
  have hj : ∀ j : Fin 3, (classicalRepresentativeCLM (three_lt_two_mul_succ_sub_one hm) (V τ j) :
      ℝ^3 → ℝ) =ᵐ[volume]
      baseRepresentative (Uc τ j) := by
    intro j
    rw [← hV.2.1 τ hτ]
    exact (classicalRepresentativeCLM_ae _ (V τ j)).trans
      (by rw [show vectorLowerOrderCLM (three_le_succ_of_three_lt_two_mul hm) (V τ) j =
          lowerOrderCLM (three_le_succ_of_three_lt_two_mul hm) (V τ j) from rfl,
        baseRepresentative_lowerOrderCLM])
  filter_upwards [ae_all_iff.mpr hj] with ξ hξ
  exact congrArg (WithLp.toLp 2) (funext hξ)

/-- **Spatial smoothness of the correction field.** For every correction, at every `τ ≤ 0` the
correction field `ξ ↦ U_cor(τ, ξ)` is smooth. -/
theorem contDiff_correctionField (hUc : L.IsCorrection Uc)
    {τ : ℝ} (hτ : τ ≤ 0) : ContDiff ℝ (⊤ : ℕ∞) (correctionField Uc τ) := by
  refine contDiff_infty.mpr fun r ↦ ?_
  have hm : (3 : ℝ) < 2 * ((r + 3 : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  obtain ⟨V, hV⟩ := exists_correctionLift hUc (r + 3) hm
  rw [correctionField_eq_classicalRepresentative hV hτ]
  refine contDiff_piLp' 2 fun j ↦ ?_
  exact contDiff_classicalRepresentativeCLM _ (by push_cast; linarith) (V τ j)

/-- For every correction, the correction field is jointly continuous in
`(τ, ξ)` on `τ ≤ 0`. -/
theorem continuousOn_correctionField (hUc : L.IsCorrection Uc) :
    ContinuousOn (fun p : ℝ × ℝ^3 ↦ correctionField Uc p.1 p.2) (Iic 0 ×ˢ univ) := by
  have hm : (3 : ℝ) < 2 * ((3 : ℕ) : ℝ) := by norm_num
  have hk := three_lt_two_mul_succ_sub_one hm
  obtain ⟨V, hV⟩ := exists_correctionLift hUc 3 hm
  -- Extend the lift constantly beyond `0`, to a path continuous on the whole line.
  have hV' : Continuous fun τ : ℝ ↦ V (min τ 0) :=
    hV.1.comp_continuous (continuous_id.min continuous_const) fun τ ↦ min_le_right τ 0
  have hj : ∀ j : Fin 3, Continuous fun p : ℝ × ℝ^3 ↦
      classicalRepresentativeCLM hk (V (min p.1 0) j) p.2 := fun j ↦
    continuous_classicalRepresentativeCLM hk (u := fun τ ↦ V (min τ 0) j)
      ((PiLp.continuous_apply 2 _ j).comp hV')
  have hcont : Continuous fun p : ℝ × ℝ^3 ↦ WithLp.toLp 2 fun j ↦
      classicalRepresentativeCLM hk (V (min p.1 0) j) p.2 :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi hj)
  refine hcont.continuousOn.congr fun p hp ↦ ?_
  have hp0 : min p.1 0 = p.1 := min_eq_left hp.1
  simp only [hp0]
  rw [correctionField_eq_classicalRepresentative hV hp.1]

/-- For every correction, in physical variables, at every time `0 < t ≤ 1` the correction part
`x ↦ t^{-1/2} U_cor(log t, x / √t)` of the physical velocity is smooth. -/
theorem contDiff_physicalCorrectionField (hUc : L.IsCorrection Uc)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ^3 ↦
      (Real.sqrt t)⁻¹ • correctionField Uc (Real.log t) ((Real.sqrt t)⁻¹ • x) :=
  ((contDiff_correctionField hUc (Real.log_nonpos ht.le ht1)).comp
    (contDiff_const_smul _)).const_smul _

/-- For every correction, in physical variables the correction part
`t^{-1/2} U_cor(log t, x / √t)` of the physical velocity is jointly continuous on
`(0, 1] × ℝ³`. -/
theorem continuousOn_physicalCorrectionField (hUc : L.IsCorrection Uc) :
    ContinuousOn (fun p : ℝ × ℝ^3 ↦
      (Real.sqrt p.1)⁻¹ • correctionField Uc (Real.log p.1) ((Real.sqrt p.1)⁻¹ • p.2))
      (Ioc 0 1 ×ˢ univ) := by
  have hsqrt : ContinuousOn (fun p : ℝ × ℝ^3 ↦ (Real.sqrt p.1)⁻¹) (Ioc 0 1 ×ˢ univ) :=
    (Real.continuous_sqrt.comp continuous_fst).continuousOn.inv₀ fun p hp ↦
      (Real.sqrt_pos.mpr hp.1.1).ne'
  have hlog : ContinuousOn (fun p : ℝ × ℝ^3 ↦ Real.log p.1) (Ioc 0 1 ×ˢ univ) :=
    Real.continuousOn_log.comp continuousOn_fst fun p hp ↦ hp.1.1.ne'
  have hmap : MapsTo (fun p : ℝ × ℝ^3 ↦ (Real.log p.1, (Real.sqrt p.1)⁻¹ • p.2))
      (Ioc 0 1 ×ˢ univ) (Iic 0 ×ˢ univ) := fun p hp ↦
    ⟨Real.log_nonpos hp.1.1.le hp.1.2, mem_univ _⟩
  have hg : ContinuousOn (fun p : ℝ × ℝ^3 ↦ (Real.log p.1, (Real.sqrt p.1)⁻¹ • p.2))
      (Ioc 0 1 ×ˢ univ) :=
    hlog.prodMk (hsqrt.smul continuousOn_snd)
  have hc := (continuousOn_correctionField hUc).comp hg hmap
  dsimp only [Function.comp_def] at hc
  exact hsqrt.smul hc

end NavierStokes.Nonuniqueness.UnstableProfile.Localization
