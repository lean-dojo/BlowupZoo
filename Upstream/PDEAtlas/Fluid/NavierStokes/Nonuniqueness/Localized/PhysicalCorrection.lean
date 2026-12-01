/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.PhysicalCorrection
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.CorrectionSmoothness

/-!
# A correction in physical variables and its heat Duhamel formula

## Motivation

Hou, Wang and Yang (arXiv:2509.25116v3, p. 17) pose the equation of the correction in physical
variables and solve it in similarity variables, as (2.27). PDEAtlas returns to physical
variables for its fixed point: `u_cor(t) = t^{-1/2} U_cor(log t, · / √t)` solves a heat
equation with a forcing, in Duhamel form. Does every correction of every localization do so?

## The idea

Yes. With `τ = log t` the physical correction is the image of `U_cor(τ)` under PDEAtlas's
`physicalMap`, `P_τ v = e^{-τ/2} v(e^{-τ/2} ·)`. This map turns the free self-similar evolution
into the heat evolution, `P_τ S₀(τ - σ) = e^{(e^τ - e^σ) Δ} P_σ`, and it commutes with the Leray
projection `Π`. Apply it to the free forward mild equation of the correction in vector `Hᵐ⁺²`,
lowered by one order, and substitute `σ = log r` in the integral. For `0 < t₀ ≤ t ≤ 1` this gives

`u_cor(t) = e^{(t - t₀) Δ} u_cor(t₀) + Π ∫_{t₀}^t e^{(t - r) Δ} g(r) dr`,

with `g(r) = r⁻¹ P_{log r} (F(log r) + A(log r) U_cor(log r))`. The forcing `g` has no drift
term. The path in vector `Hᵐ⁺¹` is a chosen lift of `U_cor`. Two lifts of one order agree on
`τ ≤ 0`, because lowering the order is injective.

## Main results

All for **all** localizations `L` of the far field of an unstable profile.

* `correctionLift` (definition): for a path and an `m` with `3 < 2m`, a lift of the path to
  vector `Hᵐ⁺¹` when there is one, and zero otherwise.
* `physicalCorrection`, `physicalForcing` (definitions): `u_cor(t)` and `g(t)` in vector `Hᵐ⁺¹`.
* `isCorrectionLift_correctionLift` (**all** corrections, all `m` with `3 < 2m`): the chosen
  lift is a lift.
* `IsCorrectionLift.eqOn` (**all** paths, all pairs of lifts of one order): they agree on `τ ≤ 0`.
* `leraySobolev_physicalCorrection`, `continuousOn_physicalCorrection` (**all** corrections, all
  `m` with `3 < 2m`): `Π u_cor(t) = u_cor(t)` for `0 < t ≤ 1`, and `u_cor` is continuous on
  `(0, 1]` in vector `Hᵐ⁺¹`.
* `physicalCorrection_eq` (**all** corrections, all `m` with `3 < 2m`, all `0 < t₀ ≤ t ≤ 1`):
  the heat Duhamel formula in vector `Hᵐ⁺¹`.

## Relations

The definitions and proofs are those of PDEAtlas's `correctionLift`, `physicalCorrection`,
`physicalForcing` and `physicalCorrection_eq`, with its remainder replaced by the remainder of
`L` and its path replaced by `U_cor`. PDEAtlas's objects are the case
`UnstableProfile.explicitLocalization` and the path `ancientLift η (ancientCorrection D R s)`,
by `AncientFamily` (`physicalCorrection_explicitLocalization` and two more). Uses PDEAtlas's
`physicalMap_vectorSelfsimilarHeat` and `leraySobolev_physicalMap`, and `exists_correctionLift`
of this folder. Used by `CorrectionTimeRegularity` and most modules after it.

## What stays open

The formula is a mild equation. That `u_cor` is differentiable in time is proved in
`CorrectionTimeRegularity`. Nothing is proved for `t > 1`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open HeatEquation.WholeSpace IncompressibleFlow PDE.Analysis.Evolution
open NavierStokes.SobolevConvection NavierStokes.Selfsimilar
open scoped NNReal ENNReal Sobolev

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true

/-! ### The lifts and the physical correction -/

variable {D : UnstableProfile} (L : D.Localization) (Uc : ℝ → VectorH 3 3)

/-- The lift of the correction to vector `Hᵐ⁺¹`, a path with `IsCorrectionLift`
when one exists (it does for every correction), and zero otherwise. -/
def correctionLift (m : ℕ) (hm : (3 : ℝ) < 2 * m) : ℝ → VectorH 3 (m + 1) := by
  classical
  exact if h : ∃ V, IsCorrectionLift L Uc m hm V then h.choose else 0

/-- The physical correction as a path in vector `Hᵐ⁺¹`: the image under `P_{log t}` of the chosen
lift at `τ = log t`. For a correction and `0 < t ≤ 1` it is
`u_cor(t) = t^{-1/2} U_cor(log t, · / √t)`. For a path without a lift it is zero. -/
def physicalCorrection (m : ℕ) (hm : (3 : ℝ) < 2 * m) (t : ℝ) : VectorH 3 (m + 1) :=
  physicalMap (m + 1) (Real.log t) (correctionLift L Uc m hm (Real.log t))

/-- The physical forcing `g(t) = t⁻¹ P_{log t} (F(log t) + A(log t) U_cor(log t))` of the
correction in vector `Hᵐ⁺¹`: the integrand of the lift equation of order `m + 2` in physical
variables, with the cutoff forcing and the operator family of order `m + 1` frozen at the
correction. -/
def physicalForcing (m : ℕ) (hm : (3 : ℝ) < 2 * m) (t : ℝ) : VectorH 3 (m + 1) :=
  t⁻¹ • physicalMap (m + 1) (Real.log t) (liftForcing L (m + 1) (three_lt_two_mul_succ hm)
    (correctionLift L Uc (m + 1) (three_lt_two_mul_succ hm)) (Real.log t))

variable {L Uc}

/-- For every correction, the chosen lift is a lift. -/
theorem isCorrectionLift_correctionLift (hUc : L.IsCorrection Uc)
    (m : ℕ) (hm : (3 : ℝ) < 2 * m) : IsCorrectionLift L Uc m hm (correctionLift L Uc m hm) := by
  have h := exists_correctionLift hUc m hm
  unfold correctionLift
  split_ifs
  exact h.choose_spec

/-- Two lifts of the same order agree at nonpositive times. -/
theorem IsCorrectionLift.eqOn {m : ℕ} {hm : (3 : ℝ) < 2 * m} {V W : ℝ → VectorH 3 (m + 1)}
    (hV : IsCorrectionLift L Uc m hm V) (hW : IsCorrectionLift L Uc m hm W) :
    EqOn V W (Iic 0) := fun τ hτ ↦
  vectorLowerOrderCLM_injective _ isOpen_univ ((hV.2.1 τ hτ).trans (hW.2.1 τ hτ).symm)

/-- For every correction and `τ ≤ 0`, forgetting the top order of the lift of order `m + 2` gives
the lift of order `m + 1`. -/
theorem vectorLower_correctionLift_succ (hUc : L.IsCorrection Uc)
    {m : ℕ} (hm : (3 : ℝ) < 2 * m) {τ : ℝ} (hτ : τ ≤ 0) :
    vectorLower 3 (m + 1) (correctionLift L Uc (m + 1) (three_lt_two_mul_succ hm) τ) =
      correctionLift L Uc m hm τ := by
  apply vectorLowerOrderCLM_injective (three_le_succ_of_three_lt_two_mul hm) isOpen_univ
  rw [(isCorrectionLift_correctionLift hUc m hm).2.1 τ hτ, vectorLower,
    vectorLowerOrderCLM_trans_apply]
  exact (isCorrectionLift_correctionLift hUc (m + 1) _).2.1 τ hτ

/-- For every correction, every lift of the correction is
divergence-free at nonpositive times. -/
theorem IsCorrectionLift.leraySobolev_eq (hUc : L.IsCorrection Uc)
    {m : ℕ} {hm : (3 : ℝ) < 2 * m} {V : ℝ → VectorH 3 (m + 1)}
    (hV : IsCorrectionLift L Uc m hm V) {τ : ℝ} (hτ : τ ≤ 0) :
    leraySobolev 3 (m + 1) (V τ) = V τ := by
  apply vectorLowerOrderCLM_injective (three_le_succ_of_three_lt_two_mul hm) isOpen_univ
  rw [vectorLowerOrderCLM_leraySobolev, hV.2.1 τ hτ,
    hUc.leraySobolev_eq τ hτ]

/-- For every correction, the physical correction is divergence-free
at every time `0 < t ≤ 1`. -/
theorem leraySobolev_physicalCorrection (hUc : L.IsCorrection Uc)
    {m : ℕ} (hm : (3 : ℝ) < 2 * m) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    leraySobolev 3 (m + 1) (physicalCorrection L Uc m hm t) =
      physicalCorrection L Uc m hm t := by
  rw [physicalCorrection, leraySobolev_physicalMap,
    (isCorrectionLift_correctionLift hUc m hm).leraySobolev_eq hUc
      (Real.log_nonpos ht.le ht1)]

/-- For every correction, the physical correction is continuous on
`(0, 1]` in every vector `Hᵐ⁺¹`. -/
theorem continuousOn_physicalCorrection (hUc : L.IsCorrection Uc)
    (m : ℕ) (hm : (3 : ℝ) < 2 * m) :
    ContinuousOn (physicalCorrection L Uc m hm) (Ioc 0 1) := by
  have hlog : ContinuousOn Real.log (Ioc 0 1) :=
    Real.continuousOn_log.mono fun t ht ↦ ht.1.ne'
  have hmaps : MapsTo Real.log (Ioc 0 1) (Iic 0) := fun t ht ↦ Real.log_nonpos ht.1.le ht.2
  have h := (continuousOn_physicalMap (k := m + 1) subset_rfl
    (isCorrectionLift_correctionLift hUc m hm).1).comp hlog hmaps
  exact h

/-! ### The heat Duhamel formula in physical variables -/

/-- Forgetting the top order of the lift equation of order `m + 2` gives the free mild equation
in vector `Hᵐ⁺¹` with the projected free evolution, which does not gain a derivative. -/
theorem IsCorrectionLift.vectorLower_eq {m : ℕ} {hm : (3 : ℝ) < 2 * m}
    {V : ℝ → VectorH 3 (m + 2)}
    (hV : IsCorrectionLift L Uc (m + 1) (three_lt_two_mul_succ hm) V) {σ τ : ℝ} (hστ : σ ≤ τ)
    (hτ : τ ≤ 0) :
    vectorLower 3 (m + 1) (V τ) =
      vectorSelfsimilarHeat 3 (m + 1) (τ - σ).toNNReal (vectorLower 3 (m + 1) (V σ)) +
        ∫ r in σ..τ, leraySobolev 3 (m + 1) (vectorSelfsimilarHeat 3 (m + 1) (τ - r).toNNReal
          (liftForcing L (m + 1) (three_lt_two_mul_succ hm) V r)) := by
  obtain ⟨hVc, -, hVeq⟩ := hV
  have hsub : Icc σ τ ⊆ Iic 0 := fun r hr ↦ hr.2.trans hτ
  have hGc := continuousOn_liftForcing L (three_lt_two_mul_succ hm) (hVc.mono hsub)
  have hint := intervalIntegrable_forwardIntegrand_of_continuousOn hστ
    (continuousOn_projectedSelfsimilarHeatGainKernel_apply (n := 3) (k := m + 1))
    (fun r hr _ ↦ norm_projectedSelfsimilarHeatGainKernel_le_selfsimilarForwardGainConstant
      (by norm_num) hr) hGc
  have hI : vectorLower 3 (m + 1) (∫ r in σ..τ, projectedSelfsimilarHeatGainKernel 3 (m + 1)
      (τ - r) (liftForcing L (m + 1) (three_lt_two_mul_succ hm) V r)) =
      ∫ r in σ..τ, leraySobolev 3 (m + 1) (vectorSelfsimilarHeat 3 (m + 1) (τ - r).toNNReal
        (liftForcing L (m + 1) (three_lt_two_mul_succ hm) V r)) := by
    rw [← (vectorLower 3 (m + 1)).intervalIntegral_comp_comm hint,
      intervalIntegral.integral_of_le hστ, intervalIntegral.integral_of_le hστ,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦
      vectorLower_projectedSelfsimilarHeatGainKernel (sub_pos.mpr hr.2) _
  rw [hVeq σ τ hστ hτ, map_add, vectorLower_vectorSelfsimilarHeat, hI]

/-- **The heat Duhamel formula of the correction in physical variables.** For every correction, for
`0 < t₀ ≤ t ≤ 1` the physical correction in vector `Hᵐ⁺¹` solves

`u(t) = e^{(t - t₀) Δ} u(t₀) + Π ∫_{t₀}^t e^{(t - r) Δ} g(r) dr`

with the physical forcing `g` (`physicalForcing`). -/
theorem physicalCorrection_eq (hUc : L.IsCorrection Uc)
    {m : ℕ} (hm : (3 : ℝ) < 2 * m) {t₀ t : ℝ} (ht₀ : 0 < t₀) (h : t₀ ≤ t) (ht : t ≤ 1) :
    physicalCorrection L Uc m hm t =
      vectorHeat 3 (m + 1) (t - t₀).toNNReal (physicalCorrection L Uc m hm t₀) +
        leraySobolev 3 (m + 1) (∫ r in t₀..t,
          vectorHeat 3 (m + 1) (t - r).toNNReal (physicalForcing L Uc m hm r)) := by
  have hm' := three_lt_two_mul_succ hm
  have hV := isCorrectionLift_correctionLift hUc (m + 1) hm'
  have ht0 : 0 < t := ht₀.trans_le h
  have hστ : Real.log t₀ ≤ Real.log t := Real.log_le_log ht₀ h
  have hτ : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht
  have hσ : Real.log t₀ ≤ 0 := hστ.trans hτ
  have hexpτ : Real.exp (Real.log t) = t := Real.exp_log ht0
  have hlow := IsCorrectionLift.vectorLower_eq (hm := hm) hV hστ hτ
  rw [vectorLower_correctionLift_succ hUc hm hτ,
    vectorLower_correctionLift_succ hUc hm hσ] at hlow
  have hsub : Icc (Real.log t₀) (Real.log t) ⊆ Iic 0 := fun r hr ↦ hr.2.trans hτ
  have hGc : ContinuousOn (liftForcing L (m + 1) hm' (correctionLift L Uc (m + 1) hm'))
      (Icc (Real.log t₀) (Real.log t)) :=
    (continuousOn_liftForcing L hm' hV.1).mono hsub
  -- The integrand in similarity variables is continuous.
  have hφc : ContinuousOn (fun r ↦ leraySobolev 3 (m + 1)
      (vectorSelfsimilarHeatSemigroup 3 (m + 1) (Real.log t - r).toNNReal
        (liftForcing L (m + 1) hm' (correctionLift L Uc (m + 1) hm') r)))
      (Icc (Real.log t₀) (Real.log t)) := by
    have hpair : ContinuousOn (fun r ↦ ((Real.log t - r).toNNReal,
        liftForcing L (m + 1) hm' (correctionLift L Uc (m + 1) hm') r))
        (Icc (Real.log t₀) (Real.log t)) :=
      ((continuous_real_toNNReal.comp (continuous_const.sub continuous_id)).continuousOn).prodMk
        hGc
    have h' := (vectorSelfsimilarHeatSemigroup 3 (m + 1)).continuous_apply.comp_continuousOn
      hpair
    exact (leraySobolev 3 (m + 1)).continuous.comp_continuousOn h'
  simp only [vectorSelfsimilarHeatSemigroup_apply] at hφc
  -- The integrand in physical variables is continuous.
  have hψc : ContinuousOn (fun r ↦ vectorHeatSemigroup 3 (m + 1) (t - Real.exp r).toNNReal
      (physicalMap (m + 1) r (liftForcing L (m + 1) hm' (correctionLift L Uc (m + 1) hm') r)))
      (Icc (Real.log t₀) (Real.log t)) := by
    have hpair : ContinuousOn (fun r ↦ ((t - Real.exp r).toNNReal, physicalMap (m + 1) r
        (liftForcing L (m + 1) hm' (correctionLift L Uc (m + 1) hm') r)))
        (Icc (Real.log t₀) (Real.log t)) :=
      ((continuous_real_toNNReal.comp
        (continuous_const.sub Real.continuous_exp)).continuousOn).prodMk
        (continuousOn_physicalMap hsub hGc)
    have h' := (vectorHeatSemigroup 3 (m + 1)).continuous_apply.comp_continuousOn hpair
    dsimp only [Function.comp_def] at h'
    exact h'
  simp only [vectorHeatSemigroup_apply] at hψc
  unfold physicalCorrection
  rw [hlow, map_add, physicalMap_vectorSelfsimilarHeat hστ, hexpτ, Real.exp_log ht₀,
    ← (physicalMap (m + 1) (Real.log t)).intervalIntegral_comp_comm
      (hφc.intervalIntegrable_of_Icc hστ)]
  have e1 : (∫ r in Real.log t₀..Real.log t, physicalMap (m + 1) (Real.log t)
      (leraySobolev 3 (m + 1) (vectorSelfsimilarHeat 3 (m + 1) (Real.log t - r).toNNReal
        (liftForcing L (m + 1) hm' (correctionLift L Uc (m + 1) hm') r)))) =
      ∫ r in Real.log t₀..Real.log t, leraySobolev 3 (m + 1)
        (vectorHeat 3 (m + 1) (t - Real.exp r).toNNReal (physicalMap (m + 1) r
          (liftForcing L (m + 1) hm' (correctionLift L Uc (m + 1) hm') r))) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hστ] at hr
    rw [← leraySobolev_physicalMap, physicalMap_vectorSelfsimilarHeat hr.2, hexpτ]
  have e2 : (∫ r in t₀..t, vectorHeat 3 (m + 1) (t - r).toNNReal (physicalForcing L Uc m hm r)) =
      ∫ r in t₀..t, r⁻¹ • ((fun u ↦ vectorHeat 3 (m + 1) (t - Real.exp u).toNNReal
        (physicalMap (m + 1) u (liftForcing L (m + 1) hm'
          (correctionLift L Uc (m + 1) hm') u))) ∘ Real.log) r := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le h] at hr
    have hr0 : 0 < r := ht₀.trans_le hr.1
    simp only [Function.comp_apply, physicalForcing, map_smul, Real.exp_log hr0]
  have hsubst := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := fun u ↦ vectorHeat 3 (m + 1) (t - Real.exp u).toNNReal
      (physicalMap (m + 1) u (liftForcing L (m + 1) hm' (correctionLift L Uc (m + 1) hm') u)))
    (f := Real.log) (f' := fun r ↦ r⁻¹) (a := t₀) (b := t)
    (Real.continuousOn_log.mono fun r hr ↦ by
      rw [uIcc_of_le h] at hr
      exact (ht₀.trans_le hr.1).ne')
    (fun r hr ↦ Real.hasDerivAt_log (by
      rw [min_eq_left h] at hr
      exact (ht₀.trans hr.1).ne'))
    (fun r hr ↦ by
      rw [min_eq_left h] at hr
      exact inv_nonneg.mpr (ht₀.trans hr.1).le)
  rw [e1, (leraySobolev 3 (m + 1)).intervalIntegral_comp_comm (hψc.intervalIntegrable_of_Icc hστ),
    e2, hsubst]

end NavierStokes.Nonuniqueness.UnstableProfile.Localization
