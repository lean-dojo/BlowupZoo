/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.CorrectionTimeRegularity
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.PhysicalCorrection

/-!
# Time regularity of a correction in physical variables

## Motivation

Hou, Wang and Yang (arXiv:2509.25116v3, p. 17) write the equation of the correction as an
evolution equation, `∂ₜ u_cor - Δ u_cor + Π(u·∇u - ũ·∇ũ) = 0`. `PhysicalCorrection` gives a
Duhamel formula for `u_cor`, and PDEAtlas differentiates it in time for its fixed point. Is
every correction differentiable in time?

## The idea

Yes. On `(0, 1]` the physical correction `u_cor` and the physical forcing `g` are continuous in
every vector `Hᵐ⁺¹`, and lowering the order maps the paths of one order to those of the order
below. For `v` in vector `Hᵐ⁺³` the heat flow `t ↦ e^{tΔ} v` is differentiable in vector `Hᵐ⁺¹`,
with derivative `e^{tΔ} Δv`. So both terms of the Duhamel formula are differentiable, and for
`t ∈ (0, 1)`

`∂ₜ u_cor = Δ u_cor + Π g` in vector `Hᵐ⁺¹`, with `u_cor(t)` taken in vector `Hᵐ⁺³`.

The right side is continuous in `t`, so `u_cor` is `C¹`. The equation gains one time derivative
at a time. If `g` is `Cʲ` in every order whenever `u_cor` is, then `u_cor` is `Cʲ` for every
`j`, by induction on `j`.

## Main results

All for **all** localizations `L` of the far field of an unstable profile, **all** corrections
`U_cor` of `L` and all `m` with `3 < 2m`. The paths `u_cor` and `g` are taken in vector `Hᵐ⁺¹`.

* `continuousOn_physicalForcing` (**all** such `m`): `g` is continuous on `(0, 1]`.
* `vectorLower_physicalCorrection_succ`, `vectorLower_physicalForcing_succ` (**all**
  `0 < t ≤ 1`): lowering `u_cor(t)` and `g(t)` by one order gives the paths one order below.
* `hasDerivAt_physicalCorrection` (**all** `t ∈ (0, 1)`): `u_cor` is differentiable at `t` in
  vector `Hᵐ⁺¹`, with derivative `Δ u_cor(t) + Π g(t)`.
* `contDiffOn_one_physicalCorrection` (**all** such `m`): `u_cor` is `C¹` on `(0, 1)`.
* `contDiffOn_physicalCorrection_of_forcing` (**all** `j`): if, for every `j`, the forcings are
  `Cʲ` on `(0, 1)` in every order whenever the corrections are, then `u_cor` is `Cʲ` on `(0, 1)`.

## Relations

These are the general form of PDEAtlas's `hasDerivAt_physicalCorrection`,
`contDiffOn_one_physicalCorrection` and `contDiffOn_physicalCorrection_of_forcing`. The proofs
are those of PDEAtlas, with its remainder replaced by the remainder of `L` and its path
replaced by `U_cor`. PDEAtlas's objects are the case `UnstableProfile.explicitLocalization`
and the path `ancientLift η (ancientCorrection D R s)`. Uses PDEAtlas's
`intervalIntegral_vectorHeat_eq_duhamel`, `vectorLower_physicalMap` and
`hasGeneratorAt_vectorHeatSemigroup`, and `physicalCorrection_eq` of this folder. Used by
`CorrectionJointRegularity` and `PhysicalCoefficients`.

## What stays open

The hypothesis of `contDiffOn_physicalCorrection_of_forcing` on the forcing is not proved here.
`PhysicalCoefficients` reduces it to two coefficient paths, and `PhysicalCutoffSmoothness`
removes it. The one-sided derivative at `t = 1` is not in this folder: it is
`hasDerivWithinAt_physicalCorrection_Ioc` in
`NavierStokes.Nonuniqueness.Exact.Leray.TerminalRegularity`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open HeatEquation.WholeSpace IncompressibleFlow PDE.Analysis.Evolution
open NavierStokes.SobolevConvection NavierStokes.Selfsimilar
open scoped NNReal ENNReal Sobolev

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true

variable {D : UnstableProfile} {L : D.Localization} {Uc : ℝ → VectorH 3 3}

/-! ### Lowering in physical variables -/

variable (L) in
/-- Forgetting the top order of the integrand of order `m + 1` gives the integrand of order `m`
of the lowered path. -/
theorem vectorLower_liftForcing {m : ℕ} (hm : (3 : ℝ) < 2 * m) (V : ℝ → VectorH 3 (m + 2))
    (r : ℝ) :
    vectorLower 3 m (liftForcing L (m + 1) (three_lt_two_mul_succ hm) V r) =
      liftForcing L m hm (fun r ↦ vectorLower 3 (m + 1) (V r)) r := by
  rw [liftForcing, liftForcing, map_add, vectorLower_cutoffForcing,
    vectorLower_correctionOperator L hm]

/-- For every correction and `0 < t ≤ 1`, forgetting the top order of the physical correction of
order `m + 2` gives the physical correction of order `m + 1`. -/
theorem vectorLower_physicalCorrection_succ (hUc : L.IsCorrection Uc) {m : ℕ} (hm :
    (3 : ℝ) < 2 * m) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    vectorLower 3 (m + 1) (physicalCorrection L Uc (m + 1) (three_lt_two_mul_succ hm) t) =
      physicalCorrection L Uc m hm t := by
  rw [physicalCorrection, physicalCorrection, vectorLower_physicalMap,
    vectorLower_correctionLift_succ hUc hm (Real.log_nonpos ht.le ht1)]

/-- For every correction and `0 < t ≤ 1`, forgetting the top order of the physical forcing of
order `m + 2` gives the physical forcing of order `m + 1`. -/
theorem vectorLower_physicalForcing_succ (hUc : L.IsCorrection Uc) {m : ℕ} (hm : (3 : ℝ) < 2 * m)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    vectorLower 3 (m + 1) (physicalForcing L Uc (m + 1) (three_lt_two_mul_succ hm) t) =
      physicalForcing L Uc m hm t := by
  rw [physicalForcing, physicalForcing, map_smul, vectorLower_physicalMap,
    vectorLower_liftForcing L (three_lt_two_mul_succ hm)]
  have hτ := Real.log_nonpos ht.le ht1
  simp only [liftForcing]
  rw [vectorLower_correctionLift_succ hUc (three_lt_two_mul_succ hm) hτ,
    vectorLower_correctionLift_succ hUc hm hτ]

/-- For every correction, the physical forcing is continuous on
`(0, 1]` in every vector `Hᵐ⁺¹`. -/
theorem continuousOn_physicalForcing (hUc : L.IsCorrection Uc)
    (m : ℕ) (hm : (3 : ℝ) < 2 * m) :
    ContinuousOn (physicalForcing L Uc m hm) (Ioc 0 1) := by
  have hlog : ContinuousOn Real.log (Ioc 0 1) :=
    Real.continuousOn_log.mono fun t ht ↦ ht.1.ne'
  have hmaps : MapsTo Real.log (Ioc 0 1) (Iic 0) := fun t ht ↦ Real.log_nonpos ht.1.le ht.2
  have hG := continuousOn_liftForcing L (three_lt_two_mul_succ hm)
    (isCorrectionLift_correctionLift hUc (m + 1) (three_lt_two_mul_succ hm)).1
  have h := (continuousOn_physicalMap (k := m + 1) subset_rfl hG).comp hlog hmaps
  exact (continuousOn_inv₀.mono fun t ht ↦ (And.left ht).ne').smul h

/-! ### The time derivative -/

/-- **The equation of the correction in physical variables.** For every correction, at every `t ∈
(0, 1)` the physical correction in vector `Hᵐ⁺¹` is differentiable, with derivative `Δ u_cor(t) + Π
g(t)`, the Laplacian of the physical correction in vector `Hᵐ⁺³` plus the Leray projection of the
physical forcing. -/
theorem hasDerivAt_physicalCorrection (hUc : L.IsCorrection Uc)
    {m : ℕ} (hm : (3 : ℝ) < 2 * m) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (physicalCorrection L Uc m hm)
      (vectorLaplacian 3 (m + 1) (physicalCorrection L Uc (m + 2)
          (three_lt_two_mul_succ (three_lt_two_mul_succ hm)) t) +
        leraySobolev 3 (m + 1) (physicalForcing L Uc m hm t)) t := by
  have hm₁ := three_lt_two_mul_succ hm
  have hm₂ := three_lt_two_mul_succ hm₁
  have ht0 : 0 < t := ht.1
  set t₀ := t / 2 with ht₀def
  have ht₀ : 0 < t₀ := by positivity
  set b := 1 - t₀ with hbdef
  have hb : 0 < b := by linarith [ht.2]
  set T := vectorHeatSemigroup 3 (m + 1) with hT
  -- lowering two orders in physical variables
  have hlowU : ∀ r, 0 < r → r ≤ 1 → vectorLowerOrderCLM (by omega : m + 1 ≤ m + 1 + 2)
      (physicalCorrection L Uc (m + 2) hm₂ r) = physicalCorrection L Uc m hm r := by
    intro r hr hr1
    rw [vectorLowerOrderCLM_two_eq, vectorLower_physicalCorrection_succ hUc hm₁ hr hr1,
      vectorLower_physicalCorrection_succ hUc hm hr hr1]
  have hlowg : ∀ r, 0 < r → r ≤ 1 → vectorLowerOrderCLM (by omega : m + 1 ≤ m + 1 + 2)
      (physicalForcing L Uc (m + 2) hm₂ r) = physicalForcing L Uc m hm r := by
    intro r hr hr1
    rw [vectorLowerOrderCLM_two_eq, vectorLower_physicalForcing_succ hUc hm₁ hr hr1,
      vectorLower_physicalForcing_succ hUc hm hr hr1]
  -- the clamped time and the forcing paths
  set p : ℝ → ℝ := fun σ ↦ t₀ + max 0 (min σ b) with hp
  have hpc : Continuous p := continuous_const.add (continuous_const.max (continuous_id.min
    continuous_const))
  have hpmem : ∀ σ, p σ ∈ Ioc 0 1 := fun σ ↦ by
    simp only [hp, mem_Ioc]
    exact ⟨by positivity, by linarith [max_le hb.le (min_le_right σ b)]⟩
  set f : ℝ → VectorH 3 (m + 1) := fun σ ↦ physicalForcing L Uc m hm (p σ) with hf
  set Af : ℝ → VectorH 3 (m + 1) := fun σ ↦
    vectorLaplacian 3 (m + 1) (physicalForcing L Uc (m + 2) hm₂ (p σ)) with hAf
  have hfc : Continuous f :=
    (continuousOn_physicalForcing hUc m hm).comp_continuous hpc hpmem
  have hAfc : Continuous Af := (vectorLaplacian 3 (m + 1)).continuous.comp
    ((continuousOn_physicalForcing hUc (m + 2) hm₂).comp_continuous hpc hpmem)
  have hA : ∀ σ, T.HasGeneratorAt (f σ) (Af σ) := fun σ ↦ by
    have h := hasGeneratorAt_vectorHeatSemigroup (n := 3) (k := m + 1)
      (physicalForcing L Uc (m + 2) hm₂ (p σ))
    rwa [hlowg _ (hpmem σ).1 (hpmem σ).2] at h
  set x := physicalCorrection L Uc m hm t₀ with hx
  set Ax := vectorLaplacian 3 (m + 1) (physicalCorrection L Uc (m + 2) hm₂ t₀) with hAx
  have hgen : T.HasGeneratorAt x Ax := by
    have h := hasGeneratorAt_vectorHeatSemigroup (n := 3) (k := m + 1)
      (physicalCorrection L Uc (m + 2) hm₂ t₀)
    rwa [hlowU _ ht₀ (by linarith [ht.2])] at h
  -- the Duhamel formula as a function of the elapsed time
  set F : ℝ → VectorH 3 (m + 1) := fun ρ ↦
    T.realOrbit x ρ + leraySobolev 3 (m + 1) (T.duhamel f ρ) with hF
  have hmild : ∀ ρ ∈ Icc 0 b, physicalCorrection L Uc m hm (t₀ + ρ) = F ρ := by
    intro ρ hρ
    rw [physicalCorrection_eq hUc hm ht₀ (by linarith [hρ.1]) (by linarith [hρ.2]),
      intervalIntegral_vectorHeat_eq_duhamel _ hρ, add_sub_cancel_left]
    rfl
  -- differentiate
  have hρ₁ : t - t₀ ∈ Ioo 0 b := ⟨by linarith, by linarith [ht.2]⟩
  have hd₁ := hgen.hasDerivAt_realOrbit hρ₁.1
  have hd₂ := T.hasDerivAt_duhamel hfc hAfc hρ₁ fun σ _ ↦ hA σ
  have hd₃ := ((leraySobolev 3 (m + 1)).hasFDerivAt.comp_hasDerivAt (t - t₀) hd₂)
  have hdF : HasDerivAt F (T.realOrbit Ax (t - t₀) +
      leraySobolev 3 (m + 1) (T.duhamel Af (t - t₀) + f (t - t₀))) (t - t₀) :=
    hd₁.add hd₃
  have hdu := hdF.comp_sub_const t t₀
  have heq : physicalCorrection L Uc m hm =ᶠ[𝓝 t] fun t' ↦ F (t' - t₀) := by
    filter_upwards [Ioo_mem_nhds (by linarith : t₀ < t) ht.2] with t' ht'
    rw [← hmild (t' - t₀) ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, add_sub_cancel]
  refine (hdu.congr_of_eventuallyEq heq).congr_deriv ?_
  -- identify the derivative
  have hpt : p (t - t₀) = t := by
    simp only [hp]
    rw [min_eq_left hρ₁.2.le, max_eq_right hρ₁.1.le]
    ring
  have hft : f (t - t₀) = physicalForcing L Uc m hm t := by
    simp only [hf, hpt]
  have hU₂ := physicalCorrection_eq hUc hm₂ ht₀ (by linarith : t₀ ≤ t) ht.2.le
  have hint : IntervalIntegrable (fun r ↦ vectorHeat 3 (m + 1 + 1 + 1) (t - r).toNNReal
      (physicalForcing L Uc (m + 1 + 1) hm₂ r)) volume t₀ t := by
    have hpair : ContinuousOn
        (fun r ↦ ((t - r).toNNReal, physicalForcing L Uc (m + 1 + 1) hm₂ r)) (Icc t₀ t) :=
      ((continuous_real_toNNReal.comp (continuous_const.sub continuous_id)).continuousOn).prodMk
        ((continuousOn_physicalForcing hUc (m + 1 + 1) hm₂).mono fun r hr ↦
          ⟨ht₀.trans_le hr.1, hr.2.trans ht.2.le⟩)
    have hc := (vectorHeatSemigroup 3 (m + 1 + 1 + 1)).continuous_apply.comp_continuousOn hpair
    simp only [Function.comp_def, vectorHeatSemigroup_apply] at hc
    exact hc.intervalIntegrable_of_Icc (by linarith)
  have hduh : T.duhamel Af (t - t₀) = ∫ r in t₀..t, vectorLaplacian 3 (m + 1)
      (vectorHeat 3 (m + 1 + 1 + 1) (t - r).toNNReal
        (physicalForcing L Uc (m + 1 + 1) hm₂ r)) := by
    have h := intervalIntegral_vectorHeat_eq_duhamel (K := m + 1) (t₀ := t₀) (ρ := t - t₀)
      (b := b) (fun r ↦ vectorLaplacian 3 (m + 1) (physicalForcing L Uc (m + 1 + 1) hm₂ r))
      ⟨hρ₁.1.le, hρ₁.2.le⟩
    rw [add_sub_cancel] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun r _ ↦ vectorHeat_vectorLaplacian _ _
  have key : vectorLaplacian 3 (m + 1) (physicalCorrection L Uc (m + 1 + 1) hm₂ t) =
      T.realOrbit Ax (t - t₀) + leraySobolev 3 (m + 1) (T.duhamel Af (t - t₀)) := by
    rw [hU₂, map_add, ← vectorHeat_vectorLaplacian, ← leraySobolev_vectorLaplacian,
      ← (vectorLaplacian 3 (m + 1)).intervalIntegral_comp_comm hint, ← hduh]
    rfl
  rw [map_add, ← add_assoc, hft]
  exact congrArg (· + leraySobolev 3 (m + 1) (physicalForcing L Uc m hm t)) key.symm

/-- **Time regularity of the physical correction.** For every correction, the physical correction is
continuously differentiable on `(0, 1)` with values in every vector `Hᵐ⁺¹`. -/
theorem contDiffOn_one_physicalCorrection (hUc : L.IsCorrection Uc)
    (m : ℕ) (hm : (3 : ℝ) < 2 * m) :
    ContDiffOn ℝ 1 (physicalCorrection L Uc m hm) (Ioo 0 1) := by
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (physicalCorrection L Uc m hm)
      (vectorLaplacian 3 (m + 1) (physicalCorrection L Uc (m + 2)
          (three_lt_two_mul_succ (three_lt_two_mul_succ hm)) t) +
        leraySobolev 3 (m + 1) (physicalForcing L Uc m hm t)) t :=
    fun t ht ↦ hasDerivAt_physicalCorrection hUc hm ht
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioc 0 1 := Ioo_subset_Ioc_self
  have hc : ContinuousOn (fun t ↦ vectorLaplacian 3 (m + 1) (physicalCorrection L Uc (m + 2)
      (three_lt_two_mul_succ (three_lt_two_mul_succ hm)) t) +
        leraySobolev 3 (m + 1) (physicalForcing L Uc m hm t)) (Ioo 0 1) :=
    ((vectorLaplacian 3 (m + 1)).continuous.comp_continuousOn
      ((continuousOn_physicalCorrection hUc (m + 2) _).mono hsub)).add
      ((leraySobolev 3 (m + 1)).continuous.comp_continuousOn
        ((continuousOn_physicalForcing hUc m hm).mono hsub))
  refine contDiffOn_zero.mpr (hc.congr fun t ht ↦ (hd t ht).deriv)

/-- **The time bootstrap.** For every correction, if at every
order of time regularity `j` the physical forcings are `Cʲ` on `(0, 1)` in every vector `Hᵐ⁺¹`
whenever the physical corrections are, then the physical corrections are `Cʲ` on `(0, 1)` in
every vector `Hᵐ⁺¹` for every `j`: the equation `∂ₜ u = Δ u + Π g` gains one time derivative from
the corrections two orders higher and from the forcing. -/
theorem contDiffOn_physicalCorrection_of_forcing (hUc : L.IsCorrection Uc)
    (hg : ∀ j : ℕ, (∀ (m : ℕ) (hm : (3 : ℝ) < 2 * m),
        ContDiffOn ℝ j (physicalCorrection L Uc m hm) (Ioo 0 1)) →
      ∀ (m : ℕ) (hm : (3 : ℝ) < 2 * m), ContDiffOn ℝ j (physicalForcing L Uc m hm) (Ioo 0 1)) :
    ∀ (j m : ℕ) (hm : (3 : ℝ) < 2 * m),
      ContDiffOn ℝ j (physicalCorrection L Uc m hm) (Ioo 0 1) := by
  intro j
  induction j with
  | zero =>
    intro m hm
    exact contDiffOn_zero.mpr
      ((continuousOn_physicalCorrection hUc m hm).mono Ioo_subset_Ioc_self)
  | succ j ih =>
    intro m hm
    have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (physicalCorrection L Uc m hm)
        (vectorLaplacian 3 (m + 1) (physicalCorrection L Uc (m + 2)
            (three_lt_two_mul_succ (three_lt_two_mul_succ hm)) t) +
          leraySobolev 3 (m + 1) (physicalForcing L Uc m hm t)) t :=
      fun t ht ↦ hasDerivAt_physicalCorrection hUc hm ht
    rw [show ((j + 1 : ℕ) : WithTop ℕ∞) = (j : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hc : ContDiffOn ℝ j (fun t ↦ vectorLaplacian 3 (m + 1) (physicalCorrection L Uc (m + 2)
        (three_lt_two_mul_succ (three_lt_two_mul_succ hm)) t) +
          leraySobolev 3 (m + 1) (physicalForcing L Uc m hm t)) (Ioo 0 1) :=
      ((vectorLaplacian 3 (m + 1)).contDiff.comp_contDiffOn (ih (m + 2) _)).add
        ((leraySobolev 3 (m + 1)).contDiff.comp_contDiffOn (hg j ih m hm))
    exact hc.congr fun t ht ↦ (hd t ht).deriv

end NavierStokes.Nonuniqueness.UnstableProfile.Localization
