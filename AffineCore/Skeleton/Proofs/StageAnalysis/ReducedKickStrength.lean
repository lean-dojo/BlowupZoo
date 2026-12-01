/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.ReducedAnalysis
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The kick window in the reduced model

We prove `ReducedKickStrengthStatement` from parts (C6), (C7) and (C13): for `v̄ > 3/2`, a steer
system with small model error that lands with `v = 0` at `1 + 1/Λ` has `v(1) ∈ [1/2 - K δ, v̄]`,
kick strength `μ = v(1) - ∫₁ ksteer v^2`, and `μ ∈ [1/2 - K δ, v̄]`.
-/

public section

noncomputable section
open Real Set MeasureTheory

namespace AffineCore.StageAnalysis

namespace ReducedKickStrengthStatement

/-- A bump of mass `1` supported in `(0, 1)` and rescaled by `c` has integral `1/c` over its
window. -/
theorem integral_bump (eta2 : ℝ → ℝ) (c td : ℝ) (hc : 0 < c)
    (hsupp : tsupport eta2 ⊆ Ioo 0 1) (hmass : ∫ y, eta2 y = 1) :
    ∫ t in td..(td + c⁻¹), eta2 (c * (t - td)) = c⁻¹ := by
  have hc0 : c ≠ 0 := hc.ne'
  have hfun : (fun t ↦ eta2 (c * (t - td))) = fun t ↦ eta2 (c * t - c * td) := by
    funext t
    rw [mul_sub]
  rw [hfun, intervalIntegral.integral_comp_mul_sub (f := eta2) hc0]
  have hlo : c * td - c * td = 0 := sub_self _
  have hhi : c * (td + c⁻¹) - c * td = 1 := by grind
  rw [hlo, hhi, intervalIntegral.integral_eq_integral_of_support_subset, hmass, smul_eq_mul,
    mul_one]
  exact (subset_tsupport eta2).trans (hsupp.trans Ioo_subset_Ioc_self)

/-- Along a steer system with `δ < 1` in its data and envelope, `0 < χ ≤ 2 χ₁` on the clock
interval. -/
theorem chi_pos (M : SteerSystem) {cLam δ : ℝ} (hδ1 : δ < 1)
    (hdat : M.SteerData δ) (henv : M.SteerEnvelope cLam) {τ : ℝ} (hτ : τ ∈ Icc 0 M.tauEnd) :
    0 < M.chi1 ∧ 0 < M.chi τ ∧ M.chi τ ≤ 2 * M.chi1 := by
  obtain ⟨-, hχ1, -⟩ := hdat
  obtain ⟨hlo, hhi, -⟩ := henv τ hτ
  have hχ1pos : 0 < M.chi1 := by linarith [(abs_le.mp hχ1).1]
  rw [le_div_iff₀ hχ1pos] at hlo
  rw [div_le_iff₀ hχ1pos] at hhi
  exact ⟨hχ1pos, by linarith, hhi⟩

/-- For `δ ≤ 1/8` within the coefficient boxes, `ksteer ≥ 0` on the clock interval. -/
theorem ksteer_nonneg (M : SteerSystem) {cLam δ : ℝ} (hδ : 0 < δ)
    (hδ8 : δ ≤ 1 / 8) (hbox : M.CoeffBoxes δ) (hdat : M.SteerData δ) (henv : M.SteerEnvelope cLam)
    {τ : ℝ} (hτ : τ ∈ Icc 0 M.tauEnd) : 0 ≤ M.ksteer τ := by
  obtain ⟨-, hb⟩ := hbox
  obtain ⟨-, hc2, -, -, -, -, hd4⟩ := hb τ hτ
  obtain ⟨-, hχ1, -⟩ := hdat
  obtain ⟨hlo, hhi, -⟩ := henv τ hτ
  exact M.ksteer_nonneg hδ hδ8 hc2 hd4 hχ1 hlo hhi

/-- `ksteer` is continuous on the clock interval. -/
private theorem ksteer_cont (M : SteerSystem) {pr : SteerProfiles} {cLam δ : ℝ}
    (hδ1 : δ < 1) (hRE : M.ReducedEqs pr) (hdat : M.SteerData δ) (henv : M.SteerEnvelope cLam) :
    ContinuousOn M.ksteer (Icc 0 M.tauEnd) := by
  have hne : ∀ τ ∈ Icc 0 M.tauEnd, M.chi τ ^ 2 ≠ 0 := fun τ hτ ↦
    pow_ne_zero 2 (chi_pos M hδ1 hdat henv hτ).2.1.ne'
  have h : ContinuousOn (fun τ ↦ M.c2 τ * M.chi1 / M.chi τ ^ 2 + M.d4 τ) (Icc 0 M.tauEnd) :=
    ((hRE.c2_cont.1.mul continuousOn_const).div (hRE.chi_cont.pow 2) hne).add hRE.d4_cont
  exact h

end ReducedKickStrengthStatement

open StageAnalysis.ReducedKickStrengthStatement in
/-- The kick window in the reduced model. Derived from (C6), (C7) and (C13). -/
theorem ReducedKickStrengthStatement.proof (hC6 : ReducedRampSlopeLowerStatement)
    (hC7 : ReducedRampSlopeUpperStatement)
    (hC13 : ReducedKickSlopeAntitoneStatement) : ReducedKickStrengthStatement := by
  intro pr cLam vBar hpr hv
  obtain ⟨K6, hK6, δ6, hδ6, h6⟩ := hC6 pr cLam hpr
  obtain ⟨δ7, hδ7, h7⟩ := hC7 pr cLam vBar hpr hv
  obtain ⟨K13, hK13, δ13, hδ13, h13⟩ :=
    hC13 pr cLam vBar (max vBar (cLam - 1 / 2) + 1) hpr hv (lt_add_one _)
  refine ⟨K6 + K13, add_nonneg hK6 hK13, min (min (min δ6 δ7) δ13) (1 / 8),
    lt_min (lt_min (lt_min hδ6 hδ7) hδ13) (by norm_num), ?_⟩
  intro δ hδ hδle M hM hend hroot
  have hδ6' : δ ≤ δ6 :=
    hδle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ7' : δ ≤ δ7 :=
    hδle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ13' : δ ≤ δ13 := hδle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ8 : δ ≤ 1 / 8 := hδle.trans (min_le_right _ _)
  have hδ1 : δ < 1 := hδ8.trans_lt (by norm_num)
  obtain ⟨hRE, hbox, hdat, -, henv⟩ := id hM
  have hL : 0 < M.Lm := hdat.2.2.2.2.1
  rw [← hend] at hroot ⊢
  have hend' : M.tauEnd = 1 + M.Lm⁻¹ := by cas
  have hLinv : 0 < M.Lm⁻¹ := inv_pos.mpr hL
  have h1le : (1 : ℝ) ≤ M.tauEnd := by linarith
  have h1mem : (1 : ℝ) ∈ Icc 0 M.tauEnd := ⟨zero_le_one, h1le⟩
  have hsub : Icc 1 M.tauEnd ⊆ Icc 0 M.tauEnd := Icc_subset_Icc_left zero_le_one
  have hv1lo : 1 / 2 - K6 * δ ≤ M.v 1 := (h6 δ hδ hδ6' M hM).2 h1le
  have hv1hi : M.v 1 ≤ vBar := (h7 δ hδ hδ7' M hM).2 1 h1mem le_rfl
  have hkcont : ContinuousOn M.ksteer (Icc 1 M.tauEnd) :=
    (ksteer_cont M hδ1 hRE hdat henv).mono hsub
  have hvcont : ContinuousOn M.v (Icc 1 M.tauEnd) := hRE.v_cont.mono hsub
  have hFcont : Continuous fun τ ↦ M.fsteerDip pr τ := by
    change Continuous fun τ ↦ -(M.mu * M.Lm * pr.eta2 (M.Lm * (τ - 1)))
    exact ((continuous_const.mul (hpr.eta2_smooth.continuous.comp
      (continuous_const.mul (continuous_id.sub continuous_const))))).neg
  have hKVcont : ContinuousOn (fun τ ↦ M.ksteer τ * M.v τ ^ 2) (Icc 1 M.tauEnd) :=
    hkcont.mul (hvcont.pow 2)
  have hintF : IntervalIntegrable (fun τ ↦ M.fsteerDip pr τ) volume 1 M.tauEnd :=
    hFcont.intervalIntegrable 1 M.tauEnd
  have hintKV : IntervalIntegrable (fun τ ↦ M.ksteer τ * M.v τ ^ 2) volume 1 M.tauEnd :=
    hKVcont.intervalIntegrable_of_Icc h1le
  have hFTC : ∫ τ in (1 : ℝ)..M.tauEnd, (M.fsteerDip pr τ - M.ksteer τ * M.v τ ^ 2)
      = M.v M.tauEnd - M.v 1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1le hvcont hRE.eqM3b
      ((hFcont.continuousOn.sub hKVcont).intervalIntegrable_of_Icc h1le)
  have hbump : ∫ τ in (1 : ℝ)..M.tauEnd, M.fsteerDip pr τ = -M.mu := by
    change ∫ τ in (1 : ℝ)..M.tauEnd, -(M.mu * M.Lm * pr.eta2 (M.Lm * (τ - 1))) = -M.mu
    rw [intervalIntegral.integral_neg, hend']
    have h := integral_bump pr.eta2 M.Lm 1 hL hpr.eta2_support
      hpr.eta2_integral
    have hmul : ∫ τ in (1 : ℝ)..(1 + M.Lm⁻¹), M.mu * M.Lm * pr.eta2 (M.Lm * (τ - 1))
        = M.mu * M.Lm * ∫ τ in (1 : ℝ)..(1 + M.Lm⁻¹), pr.eta2 (M.Lm * (τ - 1)) :=
      intervalIntegral.integral_const_mul _ _
    rw [hmul, h, mul_assoc, mul_inv_cancel₀ hL.ne', mul_one]
  have hident : M.mu = M.v 1 - ∫ τ in (1 : ℝ)..M.tauEnd, M.ksteer τ * M.v τ ^ 2 := by
    rw [intervalIntegral.integral_sub hintF hintKV, hbump, hroot] at hFTC
    linarith
  have hKVnonneg : 0 ≤ ∫ τ in (1 : ℝ)..M.tauEnd, M.ksteer τ * M.v τ ^ 2 :=
    intervalIntegral.integral_nonneg h1le fun τ hτ ↦
      mul_nonneg (ksteer_nonneg M hδ hδ8 hbox hdat henv (hsub hτ))
        (sq_nonneg _)
  have h13c := ((h13 δ hδ hδ13' M hM).2.2 M.tauEnd ⟨h1le, le_rfl⟩).1
  have hLone : M.Lm * (M.tauEnd - 1) = 1 := by
    rw [hend', add_sub_cancel_left, mul_inv_cancel₀ hL.ne']
  have hmass : ∫ y in (0 : ℝ)..1, pr.eta2 y = 1 := by
    have h := integral_bump pr.eta2 1 0 one_pos hpr.eta2_support
      hpr.eta2_integral
    simpa using h
  rw [hLone, hmass, mul_one, hroot] at h13c
  refine ⟨⟨by linarith, hv1hi⟩, hident, ?_, ?_⟩
  · rw [hident]
    linarith
  · rw [hident]
    linarith

end AffineCore.StageAnalysis
