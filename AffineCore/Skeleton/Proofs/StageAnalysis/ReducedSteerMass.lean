/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.ReducedAnalysis
import AffineCore.Framework.ODE.ElementaryBounds
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The steer masses in the reduced model

We prove `ReducedSteerMassStatement` from parts (C1), (C3) and (C5): a steer system with small model
error has `∫ |ksteer| ≤ 1 + K δ` and `∫ |W| ≤ 1/2 + K δ` over the clock interval.
-/

public section

namespace AffineCore.StageAnalysis

open Set MeasureTheory

namespace ReducedSteerMassStatement

/-- `∫_a^b |f| ≤ A (b - a)^2/2 + B (b - a)` when `|f(τ)| ≤ A (τ - a) + B` on `[a, b]`. -/
private theorem integral_abs_le_affine {f : ℝ → ℝ} {a b A B : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h : ∀ τ ∈ Icc a b, |f τ| ≤ A * (τ - a) + B) :
    ∫ τ in a..b, |f τ| ≤ A * (b - a) ^ 2 / 2 + B * (b - a) := by
  have hfi : IntervalIntegrable (fun τ ↦ |f τ|) MeasureTheory.volume a b :=
    (hf.abs.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hli : IntervalIntegrable (fun τ : ℝ ↦ A * (τ - a)) MeasureTheory.volume a b :=
    (by fun_prop : Continuous fun τ : ℝ ↦ A * (τ - a)).intervalIntegrable a b
  have hci : IntervalIntegrable (fun _ : ℝ ↦ B) MeasureTheory.volume a b :=
    intervalIntegrable_const
  have hgi : IntervalIntegrable (fun τ : ℝ ↦ A * (τ - a) + B) MeasureTheory.volume a b :=
    hli.add hci
  have hval : ∫ τ in a..b, (A * (τ - a) + B) = A * (b - a) ^ 2 / 2 + B * (b - a) := by cas
  calc ∫ τ in a..b, |f τ| ≤ ∫ τ in a..b, (A * (τ - a) + B) :=
      intervalIntegral.integral_mono_on hab hfi hgi h
    _ = A * (b - a) ^ 2 / 2 + B * (b - a) := hval

/-- `∫_a^b |f| = ∫_a^m |f| + ∫_m^b |f|` for `a ≤ m ≤ b`. -/
private theorem integral_abs_split {f : ℝ → ℝ} {a m b : ℝ} (ham : a ≤ m)
    (hmb : m ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ∫ τ in a..b, |f τ| = (∫ τ in a..m, |f τ|) + ∫ τ in m..b, |f τ| := by
  have h1 : IntervalIntegrable (fun τ ↦ |f τ|) MeasureTheory.volume a m :=
    (hf.abs.mono (by rw [uIcc_of_le ham]; exact Icc_subset_Icc le_rfl hmb)).intervalIntegrable
  have h2 : IntervalIntegrable (fun τ ↦ |f τ|) MeasureTheory.volume m b :=
    (hf.abs.mono (by rw [uIcc_of_le hmb]; exact Icc_subset_Icc ham le_rfl)).intervalIntegrable
  rw [intervalIntegral.integral_add_adjacent_intervals h1 h2]

end ReducedSteerMassStatement

open StageAnalysis.ReducedSteerMassStatement in
/-- The steer masses in the reduced model. Derived from (C1), (C3) and (C5). -/
theorem ReducedSteerMassStatement.proof (h1 : ReducedRampVorticityLowerStatement)
    (h3 : ReducedRampVorticityUpperStatement) (hk : ReducedSteerCoeffBoundsStatement) :
    ReducedSteerMassStatement := by
  intro pr cLam hpr
  obtain ⟨K1, hK1, δ1, hδ1, H1⟩ := h1 pr cLam hpr
  obtain ⟨K3, hK3, δ3, hδ3, H3⟩ := h3 pr cLam hpr
  obtain ⟨Kk, hKk, δk, hδk, Hk⟩ := hk pr cLam hpr
  refine ⟨K1 + 2 * K3 + 2 * Kk + 3 + |cLam|, by positivity, min (min δ1 (min δ3 δk)) (1 / 2),
    lt_min (lt_min hδ1 (lt_min hδ3 hδk)) (by norm_num), ?_⟩
  intro δ hδ hδle M hM
  have hδ1' : δ ≤ δ1 := le_trans hδle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδ3' : δ ≤ δ3 :=
    le_trans hδle (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hδk' : δ ≤ δk :=
    le_trans hδle (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hδhalf : δ ≤ 1 / 2 := le_trans hδle (min_le_right _ _)
  have hEqs := hM.1
  obtain ⟨_, hbox⟩ := hM.2.1
  obtain ⟨_, hchi1, _, _, _, hLmδ, _, hτ0, hτend⟩ := hM.2.2.1
  have hEnv := hM.2.2.2.2
  have hχ1pos : 0 < M.chi1 := by linarith [(abs_sub_le_iff.mp hchi1).2]
  have hτ1δ : M.tauEnd ≤ 1 + δ := by
    have h : M.steerEnd = 1 + M.Lm⁻¹ := rfl
    linarith
  constructor
  · have hpt : ∀ τ ∈ Icc 0 M.tauEnd, |M.ksteer τ| ≤ 1 + (Kk + 1) * δ := by
      intro τ hτ
      obtain ⟨_, hc2, _, _, _, _, hd4⟩ := hbox τ hτ
      have hc2lo : 0 ≤ M.c2 τ := by linarith [(abs_sub_le_iff.mp hc2).2]
      have hd4lo : -δ ≤ M.d4 τ := (abs_le.mp hd4).1
      have hfrac : 0 ≤ M.c2 τ * M.chi1 / M.chi τ ^ 2 :=
        div_nonneg (mul_nonneg hc2lo hχ1pos.le) (sq_nonneg _)
      have hlo : -δ ≤ M.ksteer τ := by
        unfold SteerSystem.ksteer
        linarith
      have hhi : M.ksteer τ ≤ 1 + Kk * δ := by
        rcases le_or_gt τ 1 with hτ1 | hτ1
        · exact ((Hk δ hδ hδk' M hM).1 τ hτ hτ1).1
        · exact (Hk δ hδ hδk' M hM).2 τ ⟨hτ1.le, hτ.2⟩
      have hKkδ : 0 ≤ Kk * δ := mul_nonneg hKk hδ.le
      rw [abs_le]
      constructor
      · linarith
      · linarith
    have hint : (∫ τ in (0 : ℝ)..M.tauEnd, |M.ksteer τ|) ≤ (1 + (Kk + 1) * δ) * (M.tauEnd - 0) :=
      ODE.integral_le_of_abs_le_const hτ0 fun τ hτ ↦ (abs_abs _).trans_le (hpt τ hτ)
    rw [sub_zero] at hint
    have hC : 0 ≤ 1 + (Kk + 1) * δ := by positivity
    have h2 : (1 + (Kk + 1) * δ) * M.tauEnd ≤ (1 + (Kk + 1) * δ) * (1 + δ) :=
      mul_le_mul_of_nonneg_left hτ1δ hC
    have h4 : (Kk + 1) * δ * δ ≤ (Kk + 1) * δ :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    have hrest : 0 ≤ (K1 + 2 * K3 + |cLam|) * δ := by positivity
    linarith
  · have hWc : ContinuousOn M.W (Icc 0 M.tauEnd) := hEqs.W_cont
    have hm0 : 0 ≤ min 1 M.tauEnd := le_min zero_le_one hτ0
    have hmτ : min 1 M.tauEnd ≤ M.tauEnd := min_le_right _ _
    have hm1 : min 1 M.tauEnd ≤ 1 := min_le_left _ _
    have hgap : M.tauEnd - min 1 M.tauEnd ≤ δ := by
      rcases le_total M.tauEnd 1 with h | h
      · rw [min_eq_right h]; linarith
      · rw [min_eq_left h]
        have : M.steerEnd = 1 + M.Lm⁻¹ := rfl
        linarith
    have hptA : ∀ τ ∈ Icc 0 (min 1 M.tauEnd),
        |M.W τ| ≤ (1 + K3 * δ) * (τ - 0) + (K1 + K3) * δ := by
      intro τ hτ
      have hτ' : τ ∈ Icc 0 M.tauEnd := ⟨hτ.1, le_trans hτ.2 hmτ⟩
      have hτ1 : τ ≤ 1 := le_trans hτ.2 hm1
      have hlo := H1 δ hδ hδ1' M hM τ hτ' hτ1
      have hhi := (H3 δ hδ hδ3' M hM τ hτ' hτ1).1
      have hK1δ : 0 ≤ K1 * δ := mul_nonneg hK1 hδ.le
      have hK3δ : 0 ≤ K3 * δ := mul_nonneg hK3 hδ.le
      have hpos : 0 ≤ (1 + K3 * δ) * τ := mul_nonneg (by linarith) hτ.1
      rw [sub_zero, abs_le]
      constructor
      · linarith
      · linarith
    have hintA := integral_abs_le_affine hm0
      (hWc.mono (Icc_subset_Icc le_rfl hmτ)) hptA
    rw [sub_zero] at hintA
    have hptB : ∀ τ ∈ Icc (min 1 M.tauEnd) M.tauEnd, |M.W τ| ≤ 3 + |cLam| := by
      intro τ hτ
      obtain ⟨_, _, hlo, hhi⟩ := hEnv τ ⟨le_trans hm0 hτ.1, hτ.2⟩
      have hc : cLam ≤ |cLam| := le_abs_self cLam
      have hc0 : 0 ≤ |cLam| := abs_nonneg cLam
      rw [abs_le]
      constructor
      · linarith
      · linarith
    have hintB : (∫ τ in (min 1 M.tauEnd)..M.tauEnd, |M.W τ|) ≤
        (3 + |cLam|) * (M.tauEnd - min 1 M.tauEnd) :=
      ODE.integral_le_of_abs_le_const hmτ fun τ hτ ↦ (abs_abs _).trans_le (hptB τ hτ)
    rw [integral_abs_split hm0 hmτ hWc]
    have hmsq : min 1 M.tauEnd ^ 2 ≤ 1 := pow_le_one₀ hm0 hm1
    have hK3δ : 0 ≤ K3 * δ := mul_nonneg hK3 hδ.le
    have hKkδ : 0 ≤ Kk * δ := mul_nonneg hKk hδ.le
    have hA1 : (1 + K3 * δ) * min 1 M.tauEnd ^ 2 ≤ 1 + K3 * δ :=
      mul_le_of_le_one_right (by positivity) hmsq
    have hA2 : (K1 + K3) * δ * min 1 M.tauEnd ≤ (K1 + K3) * δ :=
      mul_le_of_le_one_right (by positivity) hm1
    have hB1 : (3 + |cLam|) * (M.tauEnd - min 1 M.tauEnd) ≤ (3 + |cLam|) * δ :=
      mul_le_mul_of_nonneg_left hgap (by positivity)
    linarith

end AffineCore.StageAnalysis
