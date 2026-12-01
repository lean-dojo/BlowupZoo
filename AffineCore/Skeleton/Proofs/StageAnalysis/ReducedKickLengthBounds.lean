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
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedRampVorticityUpper

/-!
# Lemma 4.15 (C12)

We prove `ReducedKickLengthBoundsStatement`: every steer system with small model error keeps `χ/χ₁`
in `[1 - K δ, 3/2 + K δ]` during the kick (`core`).
-/

public section

noncomputable section
open Set

namespace AffineCore.StageAnalysis

namespace ReducedKickLengthBoundsStatement

open AffineCore.Skeleton.StageAux.RecoverS

/-- `(1 + d)^3 ≤ (u - 9d)(u + 44d)` for `0 < d ≤ 1/30` and `u ≥ 1 - d`, the arithmetic behind the
ceiling `χ(1) ≤ (3/2) χ₁ + 26δ`. -/
private theorem cubic {d u : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 30) (hu1 : 1 - d ≤ u) :
    (1 + d) ^ 3 ≤ (u - 9 * d) * (u + 44 * d) := by
  nlinarith [mul_pos hd hd, hu1, hd', mul_le_mul_of_nonneg_left hd' hd.le,
    mul_nonneg (sub_nonneg.2 hu1) hd.le, mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hu1)]

/-- For `δ ≤ 1/30`, during the kick `χ₁ - 11δ ≤ χ ≤ (3/2) χ₁ + (31 + 2 c_Λ) δ`. -/
private theorem core {pr : SteerProfiles} (hpr : ProfileConditions pr) {cLam δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 30) {M : SteerSystem} (hM : M.ModelHyp pr cLam δ)
    {τ : ℝ} (hτ : τ ∈ Icc 1 M.tauEnd) :
    M.chi1 - 11 * δ ≤ M.chi τ ∧ M.chi τ ≤ 3 / 2 * M.chi1 + (31 + 2 * cLam) * δ := by
  obtain ⟨hEq, hCo, hDa, hmu, hEnv⟩ := hM
  obtain ⟨hχ0, hu, hW0, -, _, hLδ, hμ0, -, hτ'⟩ := hDa
  obtain ⟨-, hbox⟩ := hCo
  have h1τ : (1 : ℝ) ≤ M.tauEnd := hτ.1.trans hτ.2
  have hcLam : 0 ≤ cLam := hμ0.trans hmu
  obtain ⟨hu1, _⟩ := abs_le.1 hu
  have hu1' : 1 - δ ≤ M.chi1 := by linarith
  have hupos : 0 < M.chi1 := by linarith
  have hdip : M.tauEnd - 1 ≤ δ := by
    have : M.tauEnd ≤ 1 + M.Lm⁻¹ := hτ'
    linarith
  have hc1 : ∀ s ∈ Icc 0 M.tauEnd, M.c1 s ∈ Icc 0 (1 + δ) := fun s hs ↦ by grind
  have hc2 : ∀ s ∈ Icc 0 M.tauEnd, M.c2 s ∈ Icc 0 (1 + δ) := fun s hs ↦ by grind
  have hd1 : ∀ s ∈ Icc 0 M.tauEnd, |M.d1 s| ≤ δ := fun s hs ↦ (hbox s hs).2.2.2.1
  have hd2 : ∀ s ∈ Icc 0 M.tauEnd, |M.d2 s| ≤ δ := fun s hs ↦ (hbox s hs).2.2.2.2.1
  have hd3 : ∀ s ∈ Icc 0 M.tauEnd, |M.d3 s| ≤ δ := fun s hs ↦ (hbox s hs).2.2.2.2.2.1
  have hχlo : ∀ s ∈ Icc 0 M.tauEnd, M.chi1 / 2 ≤ M.chi s := fun s hs ↦ by
    have h := (hEnv s hs).1
    rw [le_div_iff₀ hupos] at h
    linarith
  have hWlo : ∀ s ∈ Icc 0 M.tauEnd, -1 ≤ M.W s := fun s hs ↦ (hEnv s hs).2.2.1
  have hWhi : ∀ s ∈ Icc 0 M.tauEnd, M.W s ≤ 2 + cLam := fun s hs ↦ (hEnv s hs).2.2.2
  have hI01 : Icc (0 : ℝ) 1 ⊆ Icc 0 M.tauEnd := Icc_subset_Icc_right h1τ
  have hIoo01 : Ioo (0 : ℝ) 1 ⊆ Icc 0 M.tauEnd := Ioo_subset_Icc_self.trans hI01
  have hIoo01' : Ioo (0 : ℝ) 1 ⊆ Ioo 0 M.tauEnd := Ioo_subset_Ioo_right h1τ
  have hI1 : Icc 1 M.tauEnd ⊆ Icc 0 M.tauEnd := Icc_subset_Icc_left zero_le_one
  have hIoo1 : Ioo 1 M.tauEnd ⊆ Icc 0 M.tauEnd := Ioo_subset_Icc_self.trans hI1
  have hIoo1' : Ioo 1 M.tauEnd ⊆ Ioo 0 M.tauEnd := Ioo_subset_Ioo_left zero_le_one
  have hmin : min 1 M.tauEnd = 1 := min_eq_left h1τ
  have hM1 : ∀ s ∈ Ioo 0 M.tauEnd,
      HasDerivAt M.chi ((fun s ↦ M.c1 s * M.W s + M.d1 s) s) s := hEq.eqM1
  have hM2 : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt M.W ((fun s ↦ M.c2 s * M.gsteerFirst pr s / M.chi s + M.d2 s) s) s := by
    intro s hs
    have h := hEq.eqM2a s (by rw [hmin]; exact hs)
    exact h
  have hM2' : ∀ s ∈ Ioo (0 : ℝ) 1, (fun s ↦ M.c2 s * M.gsteerFirst pr s / M.chi s + M.d2 s) s
      = M.c2 s * (pr.eta s + M.d3 s * (1 - pr.eta s)) / M.chi s + M.d2 s := fun s _ ↦ rfl
  have hχlo2 : 0 < M.chi1 / 2 := by positivity
  have hC1 := W_lower_ramp (a := 0) (b := 1) (C₂ := 1 + δ) (δ₂ := δ) (δ₃ := δ)
    (χlo := M.chi1 / 2) (hEq.W_cont.mono hI01) hM2 hM2'
    (fun s _ ↦ StageAnalysis.ReducedRampVorticityUpperStatement.eta_mem hpr s)
      (fun s hs ↦ hd3 s (hIoo01 hs))
    (fun s hs ↦ hc2 s (hIoo01 hs)) (fun s hs ↦ hd2 s (hIoo01 hs)) hχlo2
    (fun s hs ↦ hχlo s (hIoo01 hs))
  have hwlo : ∀ s ∈ Icc (0 : ℝ) 1, -(7 * δ) ≤ M.W s := by
    intro s hs
    have h := hC1 s hs
    obtain ⟨hW0lo, -⟩ := abs_le.1 hW0
    have hfrac : (1 + δ) * δ / (M.chi1 / 2) ≤ 5 * δ := by
      rw [div_le_iff₀ hχlo2]
      nlinarith
    have hcoef : 0 ≤ (1 + δ) * δ / (M.chi1 / 2) + δ := by positivity
    have : ((1 + δ) * δ / (M.chi1 / 2) + δ) * (s - 0) ≤ ((1 + δ) * δ / (M.chi1 / 2) + δ) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [hs.2]) hcoef
    linarith
  have hC2 := chi_lower (a := 0) (b := 1) (C₁ := 1 + δ) (δ₁ := δ) (wlo := 7 * δ)
    (hEq.chi_cont.mono hI01) (fun s hs ↦ hM1 s (hIoo01' hs)) (fun s _ ↦ rfl)
    (fun s hs ↦ hc1 s (hIoo01 hs)) (fun s hs ↦ hd1 s (hIoo01 hs)) (by positivity)
    (fun s hs ↦ hwlo s (Ioo_subset_Icc_self hs))
  have hχfloor : ∀ s ∈ Icc (0 : ℝ) 1, M.chi1 - 9 * δ ≤ M.chi s := by
    intro s hs
    have h := hC2 s hs
    rw [hχ0] at h
    have hcoef : 0 ≤ (1 + δ) * (7 * δ) + δ := by positivity
    have : ((1 + δ) * (7 * δ) + δ) * (s - 0) ≤ ((1 + δ) * (7 * δ) + δ) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [hs.2]) hcoef
    nlinarith
  have hfloorpos : 0 < M.chi1 - 9 * δ := by linarith
  have hC3 := W_upper_ramp (a := 0) (b := 1) (C₂ := 1 + δ) (δ₂ := δ) (δ₃ := δ)
    (χlo := M.chi1 - 9 * δ) (hEq.W_cont.mono hI01) hM2 hM2'
    (fun s _ ↦ StageAnalysis.ReducedRampVorticityUpperStatement.eta_mem hpr s)
      (fun s hs ↦ hd3 s (hIoo01 hs))
    (fun s hs ↦ hc2 s (hIoo01 hs)) (fun s hs ↦ hd2 s (hIoo01 hs)) hfloorpos
    (fun s hs ↦ hχfloor s (Ioo_subset_Icc_self hs))
  have hA0 : 0 ≤ (1 + δ) * (1 + δ) / (M.chi1 - 9 * δ) + δ := by positivity
  have hWup : ∀ s ∈ Ioo (0 : ℝ) 1,
      M.W s ≤ δ + ((1 + δ) * (1 + δ) / (M.chi1 - 9 * δ) + δ) * (s - 0) := by
    intro s hs
    have h := hC3 s (Ioo_subset_Icc_self hs)
    obtain ⟨-, hW0hi⟩ := abs_le.1 hW0
    linarith
  have hC4 := chi_upper_ramp (a := 0) (b := 1) (C₁ := 1 + δ) (δ₁ := δ) (w₀ := δ)
    (A := (1 + δ) * (1 + δ) / (M.chi1 - 9 * δ) + δ)
    (hEq.chi_cont.mono hI01) (fun s hs ↦ hM1 s (hIoo01' hs)) (fun s _ ↦ rfl)
    (fun s hs ↦ hc1 s (hIoo01 hs)) (fun s hs ↦ hd1 s (hIoo01 hs)) hδ.le hA0 hWup
  have hχ1up : M.chi 1 ≤ 3 / 2 * M.chi1 + 26 * δ := by
    have h := hC4 1 ⟨zero_le_one, le_rfl⟩
    rw [hχ0] at h
    have hcub := cubic hδ hδ' hu1'
    have hkey : (1 + δ) ^ 3 / (M.chi1 - 9 * δ) ≤ M.chi1 + 44 * δ := by
      rw [div_le_iff₀ hfloorpos]
      nlinarith
    have hexp : (1 + δ) * ((1 + δ) * (1 + δ) / (M.chi1 - 9 * δ) + δ)
        = (1 + δ) ^ 3 / (M.chi1 - 9 * δ) + (1 + δ) * δ := by ring
    nlinarith
  have hχ1lo : M.chi1 - 9 * δ ≤ M.chi 1 := hχfloor 1 ⟨zero_le_one, le_rfl⟩
  have hD1 := chi_lower (a := 1) (b := M.tauEnd) (C₁ := 1 + δ) (δ₁ := δ) (wlo := 1)
    (hEq.chi_cont.mono hI1) (fun s hs ↦ hM1 s (hIoo1' hs)) (fun s _ ↦ rfl)
    (fun s hs ↦ hc1 s (hIoo1 hs)) (fun s hs ↦ hd1 s (hIoo1 hs)) zero_le_one
    (fun s hs ↦ by have := hWlo s (hIoo1 hs); linarith)
  have hD2 := chi_upper_linear (a := 1) (b := M.tauEnd) (C₁ := 1 + δ) (δ₁ := δ)
    (Whi := 2 + cLam) (hEq.chi_cont.mono hI1) (fun s hs ↦ hM1 s (hIoo1' hs))
    (fun s _ ↦ rfl) (fun s hs ↦ hc1 s (hIoo1 hs)) (fun s hs ↦ hd1 s (hIoo1 hs))
    (by linarith) (fun s hs ↦ hWhi s (hIoo1 hs))
  have hτ1' : τ - 1 ≤ δ := by linarith [hτ.2]
  constructor
  · have h := hD1 τ hτ
    have : ((1 + δ) * 1 + δ) * (τ - 1) ≤ ((1 + δ) * 1 + δ) * δ :=
      mul_le_mul_of_nonneg_left hτ1' (by positivity)
    nlinarith
  · have h := hD2 τ hτ
    have h2 : ((1 + δ) * (2 + cLam) + δ) * (τ - 1) ≤ ((1 + δ) * (2 + cLam) + δ) * δ :=
      mul_le_mul_of_nonneg_left hτ1' (by positivity)
    have h3 : (1 + δ) * (2 + cLam) ≤ 2 * (2 + cLam) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : ((1 + δ) * (2 + cLam) + δ) * δ ≤ (5 + 2 * cLam) * δ :=
      mul_le_mul_of_nonneg_right (by linarith) hδ.le
    linarith

end ReducedKickLengthBoundsStatement

open StageAnalysis.ReducedKickLengthBoundsStatement in
/-- Lemma 4.15 (C12): `χ/χ₁` stays in `[1 - K δ, 3/2 + K δ]` during the kick. -/
theorem ReducedKickLengthBoundsStatement.proof : ReducedKickLengthBoundsStatement := by
  intro pr cLam hpr
  refine ⟨62 + 4 * |cLam|, by positivity, 1 / 30, by norm_num, ?_⟩
  intro δ hδ hδ' M hM τ hτ
  have hcLam : 0 ≤ cLam := hM.2.2.1.2.2.2.2.2.2.1.trans hM.2.2.2.1
  have habs : |cLam| = cLam := abs_of_nonneg hcLam
  obtain ⟨hlo, hhi⟩ := core hpr hδ hδ' hM hτ
  obtain ⟨hu1, _⟩ := abs_le.1 hM.2.2.1.2.1
  have hupos : 0 < M.chi1 := by linarith
  have hhalf : (1 : ℝ) / 2 ≤ M.chi1 := by linarith
  have hK0 : 0 ≤ (62 + 4 * cLam) * δ := by positivity
  have hscale : (62 + 4 * cLam) * δ * (1 / 2) ≤ (62 + 4 * cLam) * δ * M.chi1 :=
    mul_le_mul_of_nonneg_left hhalf hK0
  rw [habs]
  constructor
  · rw [le_div_iff₀ hupos]
    nlinarith
  · rw [div_le_iff₀ hupos]
    nlinarith

end AffineCore.StageAnalysis
