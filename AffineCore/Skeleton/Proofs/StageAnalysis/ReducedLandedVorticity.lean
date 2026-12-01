/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.ReducedAnalysis
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedKickStrength
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The landed vorticity in the reduced model

We prove `ReducedLandedVorticityStatement` from parts (C1), (C11), (C12) and the kick window: for
`v̄ > 3/2`, a steer system with small model error that lands with `v = 0` has
`W ∈ [1/3 - K δ, 1 + v̄ + K δ]` at the landing.
-/

public section

noncomputable section
open Real Set MeasureTheory

namespace AffineCore.StageAnalysis

namespace ReducedLandedVorticityStatement

/-- Along a steer system with `δ < 1` in its data and envelope, `χ₁ > 0` and `χ > 0` on the clock
interval. -/
private theorem chi_pos (M : SteerSystem) {cLam δ : ℝ} (hδ1 : δ < 1)
    (hdat : M.SteerData δ) (henv : M.SteerEnvelope cLam) {τ : ℝ} (hτ : τ ∈ Icc 0 M.tauEnd) :
    0 < M.chi1 ∧ 0 < M.chi τ :=
  have h := StageAnalysis.ReducedKickStrengthStatement.chi_pos M hδ1 hdat henv hτ
  ⟨h.1, h.2.1⟩

/-- `(1 - δ)^2/(3/2 + K δ)` lies in `[0, 2/3]` and above `2/3 - (4K/9 + 4/3) δ`, the arithmetic of
the lower edge. -/
private theorem wlo_window {δ K : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hK : 0 ≤ K) :
    0 ≤ (1 - δ) ^ 2 / (3 / 2 + K * δ) ∧ (1 - δ) ^ 2 / (3 / 2 + K * δ) ≤ 2 / 3 ∧
      2 / 3 - (4 / 9 * K + 4 / 3) * δ ≤ (1 - δ) ^ 2 / (3 / 2 + K * δ) := by
  have hKδ : 0 ≤ K * δ := mul_nonneg hK hδ.le
  have hden : 0 < 3 / 2 + K * δ := by linarith
  refine ⟨div_nonneg (sq_nonneg _) hden.le, ?_, ?_⟩
  · rw [div_le_iff₀ hden]
    have h : δ * δ ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left hδ2 hδ.le
    nlinarith
  · rw [le_div_iff₀ hden]
    have h1 : 0 ≤ K * K * (δ * δ) := mul_nonneg (mul_nonneg hK hK) (mul_nonneg hδ.le hδ.le)
    have h2 : 0 ≤ K * (δ * δ) := mul_nonneg hK (mul_nonneg hδ.le hδ.le)
    nlinarith

end ReducedLandedVorticityStatement

open StageAnalysis.ReducedLandedVorticityStatement in
/-- The landed vorticity window in the reduced model. Derived from (C1), (C11), (C12) and the kick
window. -/
theorem ReducedLandedVorticityStatement.proof (hC1 : ReducedRampVorticityLowerStatement)
    (hC11 : ReducedKickVorticityUpperStatement)
    (hC12 : ReducedKickLengthBoundsStatement) (hmu : ReducedKickStrengthStatement) :
      ReducedLandedVorticityStatement := by
  intro pr cLam vBar hpr hv
  obtain ⟨K1, hK1, d1, hd1, h1⟩ := hC1 pr cLam hpr
  obtain ⟨K11, hK11, d11, hd11, h11⟩ := hC11 pr cLam hpr
  obtain ⟨K12, hK12, d12, hd12, h12⟩ := hC12 pr cLam hpr
  obtain ⟨Kmu, hKmu, dmu, hdmu, hmu'⟩ := hmu pr cLam vBar hpr hv
  refine ⟨K1 + Kmu + K12 + 2 + K11 * (1 + vBar), by positivity,
    min (min (min d1 d11) (min d12 dmu)) (1 / 2),
    lt_min (lt_min (lt_min hd1 hd11) (lt_min hd12 hdmu)) (by norm_num), ?_⟩
  intro δ hδ hδle M hM hend hroot
  have hδ1' : δ ≤ d1 :=
    hδle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ11' : δ ≤ d11 :=
    hδle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ12' : δ ≤ d12 :=
    hδle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδmu' : δ ≤ dmu :=
    hδle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ2 : δ ≤ 1 / 2 := hδle.trans (min_le_right _ _)
  have hδ1 : δ < 1 := hδ2.trans_lt (by norm_num)
  obtain ⟨-, -, hμlo, hμhi⟩ := hmu' δ hδ hδmu' M hM hend hroot
  obtain ⟨hRE, hbox, hdat, -, henv⟩ := id hM
  have hL : 0 < M.Lm := hdat.2.2.2.2.1
  have hLinvle : M.Lm⁻¹ ≤ δ := hdat.2.2.2.2.2.1
  have hmu0 : 0 ≤ M.mu := hdat.2.2.2.2.2.2.1
  rw [← hend] at hroot ⊢
  have hend' : M.tauEnd = 1 + M.Lm⁻¹ := by cas
  have hLinv : 0 < M.Lm⁻¹ := inv_pos.mpr hL
  have h1le : (1 : ℝ) ≤ M.tauEnd := by linarith
  have h1mem : (1 : ℝ) ∈ Icc 0 M.tauEnd := ⟨zero_le_one, h1le⟩
  have hsub : Icc 1 M.tauEnd ⊆ Icc 0 M.tauEnd := Icc_subset_Icc_left zero_le_one
  have hLone : M.Lm * (M.tauEnd - 1) = 1 := by grind
  have hmass : ∫ y in (0 : ℝ)..1, pr.eta2 y = 1 := by
    have h := StageAnalysis.ReducedKickStrengthStatement.integral_bump pr.eta2 1 0 one_pos
        hpr.eta2_support
      hpr.eta2_integral
    simpa using h
  constructor
  swap
  · have hup := (h11 δ hδ hδ11' M hM M.tauEnd ⟨h1le, le_rfl⟩).1
    rw [hLone, hmass, mul_one] at hup
    have hK11δ : 0 ≤ K11 * δ := mul_nonneg hK11 hδ.le
    have hstep : (1 + K11 * δ) * M.mu ≤ (1 + K11 * δ) * vBar :=
      mul_le_mul_of_nonneg_left hμhi (by linarith)
    have hrest : 0 ≤ (K1 + Kmu + K12 + 2) * δ := by positivity
    linarith [hup, hstep, hrest]
  · set wlo : ℝ := (1 - δ) ^ 2 / (3 / 2 + K12 * δ) with hwlo
    obtain ⟨hwlo0, hwlo23, hwloge⟩ :
        0 ≤ wlo ∧ wlo ≤ 2 / 3 ∧ 2 / 3 - (4 / 9 * K12 + 4 / 3) * δ ≤ wlo :=
      wlo_window hδ hδ2 hK12
    have hηcont : Continuous fun τ : ℝ ↦ pr.eta2 (M.Lm * (τ - 1)) :=
      hpr.eta2_smooth.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))
    have hWcont : ContinuousOn M.W (Icc 1 M.tauEnd) := hRE.W_cont.mono hsub
    have hχne : ∀ τ ∈ Icc 1 M.tauEnd, M.chi τ ≠ 0 := fun τ hτ ↦
      (chi_pos M hδ1 hdat henv (hsub hτ)).2.ne'
    have hgcont : ContinuousOn (fun τ ↦ M.gsteerDip pr τ) (Icc 1 M.tauEnd) := by
      change ContinuousOn (fun τ ↦ 1 + M.mu * M.c3 τ * M.Lm * M.chi1 * pr.eta2 (M.Lm * (τ - 1)))
        (Icc 1 M.tauEnd)
      exact continuousOn_const.add
        ((((continuousOn_const.mul (hRE.c2_cont.2.1.mono hsub)).mul continuousOn_const).mul
          continuousOn_const).mul hηcont.continuousOn)
    have hFcont : ContinuousOn (fun τ ↦ M.c2 τ * M.gsteerDip pr τ / M.chi τ + M.d2 τ)
        (Icc 1 M.tauEnd) :=
      (((hRE.c2_cont.1.mono hsub).mul hgcont).div (hRE.chi_cont.mono hsub) hχne).add
        (hRE.c2_cont.2.2.1.mono hsub)
    have hFint : IntervalIntegrable (fun τ ↦ M.c2 τ * M.gsteerDip pr τ / M.chi τ + M.d2 τ)
        volume 1 M.tauEnd :=
      hFcont.intervalIntegrable_of_Icc h1le
    have hFTC : ∫ τ in (1 : ℝ)..M.tauEnd, (M.c2 τ * M.gsteerDip pr τ / M.chi τ + M.d2 τ)
        = M.W M.tauEnd - M.W 1 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1le hWcont hRE.eqM2b hFint
    have hGcont : Continuous fun τ : ℝ ↦ -δ + M.mu * wlo * M.Lm * pr.eta2 (M.Lm * (τ - 1)) :=
      continuous_const.add (continuous_const.mul hηcont)
    have hGint : IntervalIntegrable (fun τ : ℝ ↦ -δ + M.mu * wlo * M.Lm * pr.eta2 (M.Lm * (τ - 1)))
        volume 1 M.tauEnd :=
      hGcont.intervalIntegrable 1 M.tauEnd
    have hGval : ∫ τ in (1 : ℝ)..M.tauEnd, (-δ + M.mu * wlo * M.Lm * pr.eta2 (M.Lm * (τ - 1)))
        = -δ * M.Lm⁻¹ + M.mu * wlo := by
      have hI1 : IntervalIntegrable (fun _ : ℝ ↦ -δ) volume 1 M.tauEnd := intervalIntegrable_const
      have hI2 : IntervalIntegrable (fun τ : ℝ ↦ M.mu * wlo * M.Lm * pr.eta2 (M.Lm * (τ - 1)))
          volume 1 M.tauEnd :=
        (continuous_const.mul hηcont).intervalIntegrable 1 M.tauEnd
      rw [intervalIntegral.integral_add hI1 hI2, intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul, hend',
        StageAnalysis.ReducedKickStrengthStatement.integral_bump pr.eta2 M.Lm 1 hL hpr.eta2_support
          hpr.eta2_integral,
        add_sub_cancel_left, smul_eq_mul, mul_assoc (M.mu * wlo), mul_inv_cancel₀ hL.ne', mul_one]
      ring
    have hpt : ∀ τ ∈ Icc 1 M.tauEnd,
        -δ + M.mu * wlo * M.Lm * pr.eta2 (M.Lm * (τ - 1))
          ≤ M.c2 τ * M.gsteerDip pr τ / M.chi τ + M.d2 τ := by
      intro τ hτ
      obtain ⟨hχ1pos, hχpos⟩ := chi_pos M hδ1 hdat henv (hsub hτ)
      have hb := hbox.2 τ (hsub hτ)
      obtain ⟨-, hc2, hc3, -, hd2, -, -⟩ := hb
      obtain ⟨-, hratio⟩ := h12 δ hδ hδ12' M hM τ hτ
      have hc2lo : 1 - δ ≤ M.c2 τ := by linarith [(abs_le.mp hc2).1]
      have hc3lo : 1 - δ ≤ M.c3 τ := by linarith [(abs_le.mp hc3).1]
      have hd2lo : -δ ≤ M.d2 τ := (abs_le.mp hd2).1
      have hη : 0 ≤ pr.eta2 (M.Lm * (τ - 1)) := hpr.eta2_nonneg _
      have hc2pos : 0 ≤ M.c2 τ := by linarith
      have hA : 0 ≤ M.c2 τ / M.chi τ := div_nonneg hc2pos hχpos.le
      have hden : 0 < 3 / 2 + K12 * δ := by positivity
      have hrpos : 0 < M.chi τ / M.chi1 := div_pos hχpos hχ1pos
      have hB1 : (1 - δ) ^ 2 ≤ M.c2 τ * M.c3 τ := by
        rw [pow_two]
        exact mul_le_mul hc2lo hc3lo (by linarith) hc2pos
      have hB2 : 1 / (3 / 2 + K12 * δ) ≤ M.chi1 / M.chi τ := by
        rw [← one_div_div (M.chi τ) M.chi1]
        exact one_div_le_one_div_of_le hrpos hratio
      have hB : wlo ≤ M.c2 τ * M.c3 τ * M.chi1 / M.chi τ := by
        rw [hwlo, div_eq_mul_one_div, mul_div_assoc]
        exact mul_le_mul hB1 hB2 (div_nonneg zero_le_one hden.le) (mul_nonneg hc2pos (by linarith))
      have hC : M.mu * (M.Lm * pr.eta2 (M.Lm * (τ - 1))) * wlo
          ≤ M.mu * (M.Lm * pr.eta2 (M.Lm * (τ - 1))) * (M.c2 τ * M.c3 τ * M.chi1 / M.chi τ) :=
        mul_le_mul_of_nonneg_left hB (mul_nonneg hmu0 (mul_nonneg hL.le hη))
      have hform : M.c2 τ * M.gsteerDip pr τ / M.chi τ + M.d2 τ
          = M.c2 τ / M.chi τ + M.mu * (M.Lm * pr.eta2 (M.Lm * (τ - 1)))
              * (M.c2 τ * M.c3 τ * M.chi1 / M.chi τ) + M.d2 τ := by
        have hg : M.gsteerDip pr τ
            = 1 + M.mu * M.c3 τ * M.Lm * M.chi1 * pr.eta2 (M.Lm * (τ - 1)) := rfl
        rw [hg]
        ring
      rw [hform]
      linarith [hA, hd2lo, hC]
    have hmono := intervalIntegral.integral_mono_on h1le hGint hFint hpt
    rw [hGval, hFTC] at hmono
    have hW1 : -(K1 * δ) ≤ M.W 1 := h1 δ hδ hδ1' M hM 1 h1mem le_rfl
    have hLδ : δ * M.Lm⁻¹ ≤ δ * δ := mul_le_mul_of_nonneg_left hLinvle hδ.le
    have hμw : (1 / 2 - Kmu * δ) * wlo ≤ M.mu * wlo := mul_le_mul_of_nonneg_right hμlo hwlo0
    have hKw : Kmu * δ * wlo ≤ Kmu * δ * (2 / 3) :=
      mul_le_mul_of_nonneg_left hwlo23 (mul_nonneg hKmu hδ.le)
    have hδsq : δ * δ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ1.le hδ.le
    have hrest : 0 ≤ K11 * (1 + vBar) * δ := by positivity
    have hKmuδ : 0 ≤ Kmu * δ := mul_nonneg hKmu hδ.le
    have hK12δ : 0 ≤ K12 * δ := mul_nonneg hK12 hδ.le
    linarith [hmono, hW1, hLδ, hμw, hKw, hδsq, hrest, hwloge, hKmuδ, hK12δ]

end AffineCore.StageAnalysis
