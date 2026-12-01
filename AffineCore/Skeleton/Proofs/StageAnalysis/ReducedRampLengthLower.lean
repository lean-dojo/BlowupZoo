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
# Lemma 4.15 (C2)

We prove `ReducedRampLengthLowerStatement`: every steer system with small model error keeps the
covector ratio `χ/χ₁ ≥ 1 - K δ` in the first unit of clock. The floors of `W` and `χ` come together
from `floors`.
-/

public section

open Set

namespace AffineCore.StageAnalysis

namespace ReducedRampLengthLowerStatement

open Skeleton.StageAux.RecoverS

/-- On the first unit of clock `W` is at least `-(δ + e₁)` and `χ` at least `χ₁` minus a multiple of
`δ`, where `e₁ = (1 + δ) δ / (χ₁/2) + δ`. -/
theorem floors {pr : SteerProfiles} {cLam δ : ℝ} {M : SteerSystem}
    (hP : ProfileConditions pr) (hM : M.ModelHyp pr cLam δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    0 < M.chi1 ∧ 1 - δ ≤ M.chi1 ∧
    ∀ τ ∈ Icc 0 (min 1 M.tauEnd),
      -(δ + ((1 + δ) * δ / (M.chi1 / 2) + δ)) ≤ M.W τ ∧
      M.chi1 - ((1 + δ) * (δ + ((1 + δ) * δ / (M.chi1 / 2) + δ)) + δ) ≤ M.chi τ := by
  obtain ⟨hEq, hBox, hDat, _, hEnv⟩ := hM
  have hχ₁lo : 1 - δ ≤ M.chi1 := by linarith [(abs_le.1 hDat.2.1).1]
  have hχ₁ : 0 < M.chi1 := by linarith
  set b : ℝ := min 1 M.tauEnd
  have hsub : Icc 0 b ⊆ Icc 0 M.tauEnd := Icc_subset_Icc le_rfl (min_le_right _ _)
  have hsubo : Ioo 0 b ⊆ Ioo 0 M.tauEnd := Ioo_subset_Ioo le_rfl (min_le_right _ _)
  have hI : ∀ s ∈ Ioo 0 b, s ∈ Icc 0 M.tauEnd := fun s hs ↦ hsub (Ioo_subset_Icc_self hs)
  set e₁ : ℝ := (1 + δ) * δ / (M.chi1 / 2) + δ
  have he₁0 : 0 ≤ e₁ := by positivity
  have hW : ∀ s ∈ Icc 0 b, M.W 0 - e₁ * (s - 0) ≤ M.W s :=
    W_lower_ramp (a := 0) (b := b) (W := M.W)
      (W' := fun s ↦ M.c2 s * M.gsteerFirst pr s / M.chi s + M.d2 s) (χ := M.chi)
      (c₂ := M.c2) (d₂ := M.d2) (d₃ := M.d3) (η := pr.eta) (C₂ := 1 + δ) (δ₂ := δ) (δ₃ := δ)
      (χlo := M.chi1 / 2) (hEq.W_cont.mono hsub) (fun s hs ↦ hEq.eqM2a s hs)
      (fun _ _ ↦ rfl)
      (fun s _ ↦ StageAnalysis.ReducedRampVorticityUpperStatement.eta_mem hP s) (fun s hs ↦
        (hBox.2 s (hI s hs)).2.2.2.2.2.1)
      (fun s hs ↦ StageAnalysis.ReducedRampVorticityUpperStatement.box_mem
        (hBox.2 s (hI s hs)).2.1 (by linarith))
      (fun s hs ↦ (hBox.2 s (hI s hs)).2.2.2.2.1) (by positivity)
      (fun s hs ↦ by
        have h := (hEnv s (hI s hs)).1
        rw [le_div_iff₀ hχ₁] at h
        linarith)
  have hW0 : -δ ≤ M.W 0 := (abs_le.1 hDat.2.2.1).1
  have hC1 : ∀ s ∈ Icc 0 b, -(δ + e₁) ≤ M.W s := by
    intro s hs
    have hs1 : s - 0 ≤ 1 := by have := (le_min_iff.1 hs.2).1; linarith
    have := mul_le_mul_of_nonneg_left hs1 he₁0
    linarith [hW s hs]
  have hχ : ∀ s ∈ Icc 0 b, M.chi 0 - ((1 + δ) * (δ + e₁) + δ) * (s - 0) ≤ M.chi s :=
    chi_lower (a := 0) (b := b) (χ := M.chi) (χ' := fun s ↦ M.c1 s * M.W s + M.d1 s)
      (W := M.W) (c₁ := M.c1) (d₁ := M.d1) (C₁ := 1 + δ) (δ₁ := δ) (wlo := δ + e₁)
      (hEq.chi_cont.mono hsub) (fun s hs ↦ hEq.eqM1 s (hsubo hs)) (fun _ _ ↦ rfl)
      (fun s hs ↦ StageAnalysis.ReducedRampVorticityUpperStatement.box_mem
        (hBox.2 s (hI s hs)).1 (by linarith))
      (fun s hs ↦ (hBox.2 s (hI s hs)).2.2.2.1) (by positivity)
      (fun s hs ↦ hC1 s (Ioo_subset_Icc_self hs))
  refine ⟨hχ₁, hχ₁lo, fun τ hτ ↦ ⟨hC1 τ hτ, ?_⟩⟩
  have hτ1 : τ - 0 ≤ 1 := by have := (le_min_iff.1 hτ.2).1; linarith
  have hX0 : 0 ≤ (1 + δ) * (δ + e₁) + δ := by positivity
  have := mul_le_mul_of_nonneg_left hτ1 hX0
  rw [hDat.1] at hχ
  linarith [hχ τ hτ]

end ReducedRampLengthLowerStatement

open StageAnalysis.ReducedRampLengthLowerStatement in
/-- Lemma 4.15 (C2): `χ/χ₁ ≥ 1 - K δ` on the first unit of clock. -/
theorem ReducedRampLengthLowerStatement.proof : ReducedRampLengthLowerStatement := by
  intro pr cLam hP
  refine ⟨26, by norm_num, 1 / 2, by norm_num, ?_⟩
  intro δ hδ0 hδ M hM τ hτ hτ1
  obtain ⟨hχ₁, hχ₁lo, hfl⟩ := floors hP hM hδ0 hδ
  have hτb : τ ∈ Icc 0 (min 1 M.tauEnd) := ⟨hτ.1, le_min hτ1 hτ.2⟩
  obtain ⟨_, hχ⟩ := hfl τ hτb
  have hχhalf : 1 / 2 ≤ M.chi1 := by linarith
  have hp : 0 ≤ (1 + δ) * δ := by positivity
  have he : (1 + δ) * δ / (M.chi1 / 2) ≤ 4 * ((1 + δ) * δ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hχhalf hp]
  have he' : (1 + δ) * δ / (M.chi1 / 2) ≤ 6 * δ := by nlinarith
  have hsum : δ + ((1 + δ) * δ / (M.chi1 / 2) + δ) ≤ 8 * δ := by linarith
  have hprod : (1 + δ) * (δ + ((1 + δ) * δ / (M.chi1 / 2) + δ)) ≤ (3 / 2) * (8 * δ) :=
    mul_le_mul (by linarith) hsum (by positivity) (by norm_num)
  have h26 : 13 * δ ≤ 26 * δ * M.chi1 := by nlinarith
  rw [le_div_iff₀ hχ₁]
  nlinarith

end AffineCore.StageAnalysis
