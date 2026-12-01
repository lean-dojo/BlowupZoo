/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.ReducedAnalysis
import AffineCore.Skeleton.Framework.StageAux.RecoverS

/-!
# Lemma 4.15 (C3)

We prove `ReducedRampVorticityUpperStatement`: every steer system with small model error has
`W ≤ (1 + K δ) τ + K δ` and `W ≤ 1 + K δ` in the first unit of clock. The helpers place `η` and the
coefficients in their ranges and do the arithmetic of the constant.
-/

public section

noncomputable section
open Set

namespace AffineCore.StageAnalysis

namespace ReducedRampVorticityUpperStatement

open Skeleton.StageAux.RecoverS

/-- The smooth step of admissible steer profiles takes values in `[0, 1]`. -/
theorem eta_mem {pr : SteerProfiles} (hpr : ProfileConditions pr) (t : ℝ) :
    pr.eta t ∈ Icc (0 : ℝ) 1 := by
  have h0 : pr.eta 0 = 0 := hpr.eta_zero 0 le_rfl
  have h1 : pr.eta 1 = 1 := hpr.eta_one 1 le_rfl
  constructor
  · by_cases ht : t ≤ 0
    · exact (hpr.eta_zero t ht).symm.le
    · rw [← h0]; exact hpr.eta_mono (le_of_not_ge ht)
  · by_cases ht : 1 ≤ t
    · exact (hpr.eta_one t ht).le
    · rw [← h1]; exact hpr.eta_mono (le_of_not_ge ht)

/-- A coefficient within `δ ≤ 1` of `1` lies in `[0, 1 + δ]`. -/
theorem box_mem {c δ : ℝ} (hc : |c - 1| ≤ δ) (hδ : δ ≤ 1) : c ∈ Icc 0 (1 + δ) := by
  grind

/-- For `δ ≤ 1/64` and `χ₁ ≥ 1 - δ`, the error `(1 + δ) δ / (χ₁/2) + δ` is at most `4δ`. -/
private theorem e1_le {δ χ₁ : ℝ} (hδ : 0 < δ) (hδ₀ : δ ≤ 1 / 64) (hχ₁ : 1 - δ ≤ χ₁) :
    (1 + δ) * δ / (χ₁ / 2) + δ ≤ 4 * δ := by
  have hχpos : 0 < χ₁ / 2 := by linarith
  have h : (1 + δ) * δ / (χ₁ / 2) ≤ 3 * δ := by
    rw [div_le_iff₀ hχpos]
    nlinarith
  linarith

/-- For `δ ≤ 1/64`, `(1 + δ)^2 / (1 - 8δ) + δ ≤ 1 + 13δ`. -/
private theorem A_le {δ : ℝ} (hδ : 0 < δ) (hδ₀ : δ ≤ 1 / 64) :
    (1 + δ) * (1 + δ) / (1 - 8 * δ) + δ ≤ 1 + 13 * δ := by
  have hpos : 0 < 1 - 8 * δ := by linarith
  have h : (1 + δ) * (1 + δ) / (1 - 8 * δ) ≤ 1 + 12 * δ := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith

end ReducedRampVorticityUpperStatement

open StageAnalysis.ReducedRampVorticityUpperStatement Skeleton.StageAux.RecoverS in
/-- Lemma 4.15 (C3): the two upper bounds on `W` in the first unit of clock. -/
theorem ReducedRampVorticityUpperStatement.proof : ReducedRampVorticityUpperStatement := by
  intro pr cLam hpr
  refine ⟨14, by norm_num, 1 / 64, by norm_num, fun δ hδ hδ₀ M hM ↦ ?_⟩
  obtain ⟨hEq, hCo, hDa, -, hEnv⟩ := hM
  obtain ⟨-, hbox⟩ := hCo
  obtain ⟨hχ0, hχ₁, hW0, -, -, -, -, _, -⟩ := hDa
  have hδ1 : δ ≤ 1 := by linarith
  set b : ℝ := min 1 M.tauEnd
  have hb1 : b ≤ 1 := min_le_left _ _
  have hbτ : b ≤ M.tauEnd := min_le_right _ _
  have hsub : Icc 0 b ⊆ Icc 0 M.tauEnd := Icc_subset_Icc le_rfl hbτ
  have hsubo : Ioo 0 b ⊆ Icc 0 M.tauEnd := fun τ hτ ↦ ⟨hτ.1.le, hτ.2.le.trans hbτ⟩
  have hχc : ContinuousOn M.chi (Icc 0 b) := hEq.chi_cont.mono hsub
  have hWc : ContinuousOn M.W (Icc 0 b) := hEq.W_cont.mono hsub
  have hχd : ∀ τ ∈ Ioo 0 b, HasDerivAt M.chi (M.c1 τ * M.W τ + M.d1 τ) τ :=
    fun τ hτ ↦ hEq.eqM1 τ ⟨hτ.1, hτ.2.trans_le hbτ⟩
  have hWd : ∀ τ ∈ Ioo 0 b,
      HasDerivAt M.W (M.c2 τ * M.gsteerFirst pr τ / M.chi τ + M.d2 τ) τ :=
    fun τ hτ ↦ hEq.eqM2a τ hτ
  have hM1 : ∀ τ ∈ Ioo 0 b, M.c1 τ * M.W τ + M.d1 τ = M.c1 τ * M.W τ + M.d1 τ := fun _ _ ↦ rfl
  have hM2 : ∀ τ ∈ Ioo 0 b, M.c2 τ * M.gsteerFirst pr τ / M.chi τ + M.d2 τ =
      M.c2 τ * (pr.eta τ + M.d3 τ * (1 - pr.eta τ)) / M.chi τ + M.d2 τ := fun _ _ ↦ rfl
  have hc₁ : ∀ τ ∈ Ioo 0 b, M.c1 τ ∈ Icc 0 (1 + δ) :=
    fun τ hτ ↦ box_mem (hbox τ (hsubo hτ)).1 hδ1
  have hc₂ : ∀ τ ∈ Ioo 0 b, M.c2 τ ∈ Icc 0 (1 + δ) :=
    fun τ hτ ↦ box_mem (hbox τ (hsubo hτ)).2.1 hδ1
  have hd₁ : ∀ τ ∈ Ioo 0 b, |M.d1 τ| ≤ δ := fun τ hτ ↦ (hbox τ (hsubo hτ)).2.2.2.1
  have hd₂ : ∀ τ ∈ Ioo 0 b, |M.d2 τ| ≤ δ := fun τ hτ ↦ (hbox τ (hsubo hτ)).2.2.2.2.1
  have hd₃ : ∀ τ ∈ Ioo 0 b, |M.d3 τ| ≤ δ := fun τ hτ ↦ (hbox τ (hsubo hτ)).2.2.2.2.2.1
  have hη : ∀ τ ∈ Ioo 0 b, pr.eta τ ∈ Icc (0 : ℝ) 1 := fun τ _ ↦ eta_mem hpr τ
  obtain ⟨hχ₁lo, _⟩ := abs_le.1 hχ₁
  obtain ⟨hW0lo, hW0hi⟩ := abs_le.1 hW0
  have hχ₁pos : 0 < M.chi1 := by linarith
  have hχlo : 0 < M.chi1 / 2 := by linarith
  have hχenv : ∀ τ ∈ Ioo 0 b, M.chi1 / 2 ≤ M.chi τ := by
    intro τ hτ
    have h := (hEnv τ (hsubo hτ)).1
    rw [le_div_iff₀ hχ₁pos] at h
    linarith
  have hC1 := W_lower_ramp hWc hWd hM2 hη hd₃ hc₂ hd₂ hχlo hχenv
  have hχ₁lo' : 1 - δ ≤ M.chi1 := by linarith
  have he₁ := e1_le hδ hδ₀ hχ₁lo'
  have hWlo : ∀ τ ∈ Ioo 0 b, -(5 * δ) ≤ M.W τ := by
    intro τ hτ
    have h := hC1 τ (Ioo_subset_Icc_self hτ)
    have hτ1 : τ - 0 ≤ 1 := by linarith [hτ.2, hb1]
    have hτ0 : 0 ≤ τ - 0 := by linarith [hτ.1]
    nlinarith
  have hC2 := chi_lower hχc hχd hM1 hc₁ hd₁ (wlo := 5 * δ) (by positivity) hWlo
  have hχT : ∀ τ ∈ Ioo 0 b, 1 - 8 * δ ≤ M.chi τ := by
    intro τ hτ
    have h := hC2 τ (Ioo_subset_Icc_self hτ)
    rw [hχ0] at h
    have hτ1 : τ - 0 ≤ 1 := by linarith [hτ.2, hb1]
    have h1 : ((1 + δ) * (5 * δ) + δ) * (τ - 0) ≤ (1 + δ) * (5 * δ) + δ :=
      mul_le_of_le_one_right (by positivity) hτ1
    have h2 : δ * δ ≤ δ * (1 / 64) := mul_le_mul_of_nonneg_left hδ₀ hδ.le
    nlinarith
  have hχTlo : 0 < 1 - 8 * δ := by linarith
  have hC3 := W_upper_ramp hWc hWd hM2 hη hd₃ hc₂ hd₂ hχTlo hχT
  have hA := A_le hδ hδ₀
  intro τ hτ hτ1
  have hτb : τ ∈ Icc 0 b := ⟨hτ.1, le_min hτ1 hτ.2⟩
  have h := hC3 τ hτb
  have hτ0 : 0 ≤ τ - 0 := by linarith [hτ.1]
  have hstep : M.W τ ≤ δ + (1 + 13 * δ) * τ := by nlinarith
  constructor
  · nlinarith
  · nlinarith

end AffineCore.StageAnalysis

end
