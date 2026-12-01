/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.GrowthSlotsOfLetters

public import AffineCore.Skeleton.Statement.StageAnalysis.ReducedAnalysis
import AffineCore.Skeleton.Framework.StageAux.RecoverS
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedRampLengthLower
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedRampVorticityUpper

/-!
# Lemma 4.15 (C5)

We prove `ReducedSteerCoeffBoundsStatement`: every steer system with small model error has `ksteer`
between `(1 - K δ)/(1 + τ^2/2)^2` and `1 + K δ` in the first unit of clock and at most `1 + K δ`
after it. The proof bounds `χ` from both sides on the ramp and during the dip, then the expression
`c χ₁/χ^2 + d` that defines `ksteer`.
-/

public section

open Set

namespace AffineCore.StageAnalysis

namespace ReducedSteerCoeffBoundsStatement

open Skeleton.StageAux.RecoverS

/-- `1 - x ≤ 1/(1 + x)` for `x ≥ 0`. -/
private theorem one_sub_le_inv {x : ℝ} (hx : 0 ≤ x) : 1 - x ≤ 1 / (1 + x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- On the first unit of clock `W ≥ -8δ` and `χ ≥ χ₁ - 13δ`. -/
private theorem ramp_floors {pr : SteerProfiles} {cLam δ : ℝ} {M : SteerSystem}
    (hP : ProfileConditions pr) (hM : M.ModelHyp pr cLam δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    ∀ τ ∈ Icc 0 (min 1 M.tauEnd), -(8 * δ) ≤ M.W τ ∧ M.chi1 - 13 * δ ≤ M.chi τ := by
  obtain ⟨-, hχ₁lo, hfl⟩ := StageAnalysis.ReducedRampLengthLowerStatement.floors hP hM hδ0 hδ
  have hχhalf : 1 / 2 ≤ M.chi1 := by linarith
  have hp : 0 ≤ (1 + δ) * δ := by positivity
  have he₁7 : (1 + δ) * δ / (M.chi1 / 2) + δ ≤ 7 * δ := by
    have : (1 + δ) * δ / (M.chi1 / 2) ≤ 4 * ((1 + δ) * δ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hχhalf hp]
    nlinarith
  intro τ hτ
  obtain ⟨hWτ, hχτ⟩ := hfl τ hτ
  refine ⟨by linarith, ?_⟩
  have := mul_le_mul_of_nonneg_left (show δ + ((1 + δ) * δ / (M.chi1 / 2) + δ) ≤ 8 * δ by linarith)
    (by linarith : 0 ≤ 1 + δ)
  linarith [mul_le_mul_of_nonneg_left hδ hδ0.le]

/-- On the first unit of clock `χ` grows at most like `X (1 + τ^2/2)` with `X ≤ 1 + 39δ`. -/
private theorem ramp_ceilings {pr : SteerProfiles} {cLam δ : ℝ} {M : SteerSystem}
    (hP : ProfileConditions pr) (hM : M.ModelHyp pr cLam δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 64) :
    3 * δ + (1 + δ) * ((1 + δ) * (1 + δ) / (M.chi1 - 13 * δ) + δ) ≤ 1 + 39 * δ ∧
    ∀ τ ∈ Icc 0 (min 1 M.tauEnd),
      M.chi τ ≤ (3 * δ + (1 + δ) * ((1 + δ) * (1 + δ) / (M.chi1 - 13 * δ) + δ)) *
        (1 + τ ^ 2 / 2) := by
  have hfl := ramp_floors hP hM hδ0 (by linarith)
  obtain ⟨hEq, hBox, hDat, _, _⟩ := hM
  have hχ₁lo : 1 - δ ≤ M.chi1 := by linarith [(abs_le.1 hDat.2.1).1]
  have hχ₁hi : M.chi1 ≤ 1 + δ := by linarith [(abs_le.1 hDat.2.1).2]
  set χT : ℝ := M.chi1 - 13 * δ with hχT
  have hχT0 : 0 < χT := by simp only [hχT]; linarith
  set b : ℝ := min 1 M.tauEnd
  have hsub : Icc 0 b ⊆ Icc 0 M.tauEnd := Icc_subset_Icc le_rfl (min_le_right _ _)
  have hsubo : Ioo 0 b ⊆ Ioo 0 M.tauEnd := Ioo_subset_Ioo le_rfl (min_le_right _ _)
  have hI : ∀ s ∈ Ioo 0 b, s ∈ Icc 0 M.tauEnd := fun s hs ↦ hsub (Ioo_subset_Icc_self hs)
  set A : ℝ := (1 + δ) * (1 + δ) / χT + δ with hA
  have hA0 : 0 ≤ A := by positivity
  have hW : ∀ s ∈ Icc 0 b, M.W s ≤ M.W 0 + A * (s - 0) :=
    W_upper_ramp (a := 0) (b := b) (W := M.W)
      (W' := fun s ↦ M.c2 s * M.gsteerFirst pr s / M.chi s + M.d2 s) (χ := M.chi)
      (c₂ := M.c2) (d₂ := M.d2) (d₃ := M.d3) (η := pr.eta) (C₂ := 1 + δ) (δ₂ := δ) (δ₃ := δ)
      (χlo := χT) (hEq.W_cont.mono hsub) (fun s hs ↦ hEq.eqM2a s hs)
      (fun _ _ ↦ rfl)
      (fun s _ ↦ StageAnalysis.ReducedRampVorticityUpperStatement.eta_mem hP s) (fun s hs ↦
        (hBox.2 s (hI s hs)).2.2.2.2.2.1)
      (fun s hs ↦ StageAnalysis.ReducedRampVorticityUpperStatement.box_mem
        (hBox.2 s (hI s hs)).2.1 (by linarith))
      (fun s hs ↦ (hBox.2 s (hI s hs)).2.2.2.2.1) hχT0
      (fun s hs ↦ (hfl s (Ioo_subset_Icc_self hs)).2)
  have hW0 : M.W 0 ≤ δ := (abs_le.1 hDat.2.2.1).2
  have hC3 : ∀ s ∈ Ioo 0 b, M.W s ≤ δ + A * (s - 0) := by grind
  have hχ := chi_upper_ramp (a := 0) (b := b) (χ := M.chi)
    (χ' := fun s ↦ M.c1 s * M.W s + M.d1 s) (W := M.W) (c₁ := M.c1) (d₁ := M.d1)
    (C₁ := 1 + δ) (δ₁ := δ) (w₀ := δ) (A := A)
    (hEq.chi_cont.mono hsub) (fun s hs ↦ hEq.eqM1 s (hsubo hs)) (fun _ _ ↦ rfl)
    (fun s hs ↦ StageAnalysis.ReducedRampVorticityUpperStatement.box_mem
      (hBox.2 s (hI s hs)).1 (by linarith))
    (fun s hs ↦ (hBox.2 s (hI s hs)).2.2.2.1) hδ0.le hA0 hC3
  rw [hDat.1] at hχ
  have hMq : M.chi1 ≤ (1 + δ) * A := by
    have h1 : (1 + δ) ≤ (1 + δ) * (1 + δ) / χT := by
      rw [le_div_iff₀ hχT0]; simp only [hχT]; nlinarith
    nlinarith
  have hXbd : 3 * δ + (1 + δ) * A ≤ 1 + 39 * δ := by
    have hinv : 1 / χT ≤ 1 + 2 * (14 * δ) := by
      have h14 : 1 - 14 * δ ≤ χT := by simp only [hχT]; linarith
      calc 1 / χT ≤ 1 / (1 - 14 * δ) := one_div_le_one_div_of_le (by linarith) h14
        _ ≤ 1 + 2 * (14 * δ) := Skeleton.StageAux.GrowthSlotsOfLetters.one_div_one_sub_le
            (by positivity) (by linarith)
    have hsq : (1 + δ) * (1 + δ) ≤ 1 + 3 * δ := by nlinarith
    have hA1 : A ≤ (1 + 3 * δ) * (1 + 28 * δ) + δ := by
      have : (1 + δ) * (1 + δ) / χT = (1 + δ) * (1 + δ) * (1 / χT) := by ring
      have := mul_le_mul hsq hinv (by positivity) (by positivity)
      simp only [hA]; linarith
    nlinarith
  refine ⟨hXbd, fun τ hτ ↦ ?_⟩
  have h := hχ τ hτ
  simp only [sub_zero] at h
  have := quadratic_under_model (χ₁ := M.chi1) (B := (1 + δ) * δ + δ) (M := (1 + δ) * A)
    (X := 3 * δ + (1 + δ) * A) (τ := τ) (by positivity) (by nlinarith) (by nlinarith)
  nlinarith

/-- During the kick `W ≥ -8δ` and `χ ≥ χ₁ - 26δ`. -/
private theorem dip_floor {pr : SteerProfiles} {cLam δ : ℝ} {M : SteerSystem}
    (hP : ProfileConditions pr) (hM : M.ModelHyp pr cLam δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 64) :
    ∀ τ ∈ Icc 1 M.tauEnd, -(8 * δ) ≤ M.W τ ∧ M.chi1 - 26 * δ ≤ M.chi τ := by
  intro τ hτ
  have h1 : 1 ≤ M.tauEnd := hτ.1.trans hτ.2
  have hfl := ramp_floors hP hM hδ0 (by linarith)
  obtain ⟨hEq, hBox, hDat, _, hEnv⟩ := hM
  have hχ₁lo : 1 - δ ≤ M.chi1 := by linarith [(abs_le.1 hDat.2.1).1]
  have hχ₁hi : M.chi1 ≤ 1 + δ := by linarith [(abs_le.1 hDat.2.1).2]
  have hχ₁ : 0 < M.chi1 := by linarith
  have hone : (1 : ℝ) ∈ Icc 0 (min 1 M.tauEnd) := ⟨zero_le_one, le_min le_rfl h1⟩
  obtain ⟨hW1, hχ1⟩ := hfl 1 hone
  have hsub : Icc 1 M.tauEnd ⊆ Icc 0 M.tauEnd := Icc_subset_Icc zero_le_one le_rfl
  have hI : ∀ s ∈ Ioo 1 M.tauEnd, s ∈ Icc 0 M.tauEnd := fun s hs ↦ hsub (Ioo_subset_Icc_self hs)
  have hmono := W_monotone_dip (a := 1) (b := M.tauEnd) (W := M.W)
    (W' := fun s ↦ M.c2 s * M.gsteerDip pr s / M.chi s + M.d2 s) (χ := M.chi) (c₂ := M.c2)
    (c₃ := M.c3) (d₂ := M.d2) (e := fun s ↦ pr.eta2 (M.Lm * (s - 1))) (μ := M.mu) (L := M.Lm)
    (χ₁ := M.chi1) (c₂lo := 1 - δ) (χhi := 2 * M.chi1) (δ₂ := δ)
    (hEq.W_cont.mono hsub) (fun s hs ↦ hEq.eqM2b s hs)
    (fun _ _ ↦ rfl) hDat.2.2.2.2.2.2.1 hDat.2.2.2.2.1.le hχ₁.le
    (fun s hs ↦
      (StageAnalysis.ReducedRampVorticityUpperStatement.box_mem
        (hBox.2 s (hI s hs)).2.2.1 (by linarith)).1)
    (fun s _ ↦ hP.eta2_nonneg _) (by linarith)
    (fun s hs ↦ by linarith [(abs_le.1 (hBox.2 s (hI s hs)).2.1).1])
    (fun s hs ↦ by
      obtain ⟨hlo, hhi, _⟩ := hEnv s (hI s hs)
      rw [le_div_iff₀ hχ₁] at hlo
      rw [div_le_iff₀ hχ₁] at hhi
      exact ⟨by linarith, by linarith⟩)
    (fun s hs ↦ (hBox.2 s (hI s hs)).2.2.2.2.1)
    (by rw [le_div_iff₀ (by linarith)]; nlinarith)
  have hWd : ∀ s ∈ Icc 1 M.tauEnd, -(8 * δ) ≤ M.W s := fun s hs ↦ hW1.trans (hmono.2 s hs)
  have hχ := chi_lower (a := 1) (b := M.tauEnd) (χ := M.chi)
    (χ' := fun s ↦ M.c1 s * M.W s + M.d1 s) (W := M.W) (c₁ := M.c1) (d₁ := M.d1)
    (C₁ := 1 + δ) (δ₁ := δ) (wlo := 8 * δ) (hEq.chi_cont.mono hsub)
    (fun s hs ↦ hEq.eqM1 s ⟨zero_lt_one.trans hs.1, hs.2⟩) (fun _ _ ↦ rfl)
    (fun s hs ↦ StageAnalysis.ReducedRampVorticityUpperStatement.box_mem
      (hBox.2 s (hI s hs)).1 (by linarith))
    (fun s hs ↦ (hBox.2 s (hI s hs)).2.2.2.1) (by positivity)
    (fun s hs ↦ hWd s (Ioo_subset_Icc_self hs)) τ hτ
  refine ⟨hWd τ hτ, ?_⟩
  have hlen : τ - 1 ≤ 1 := by
    have h2 := hDat.2.2.2.2.2.2.2.2
    change M.tauEnd ≤ 1 + M.Lm⁻¹ at h2
    have := hDat.2.2.2.2.2.1
    linarith [hτ.2]
  have hX0 : 0 ≤ (1 + δ) * (8 * δ) + δ := by positivity
  have := mul_le_mul_of_nonneg_left hlen hX0
  nlinarith

/-- `c χ₁/χ^2 + d ≤ 1 + 200δ` when `c`, `χ₁` are within `δ` of `1`, `|d| ≤ δ` and `χ ≥ χ₁ - 26δ`. -/
private theorem ceiling {c d χ χ₁ δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 128)
    (hχ₁lo : 1 - δ ≤ χ₁) (hχ₁hi : χ₁ ≤ 1 + δ) (hc : |c - 1| ≤ δ) (hd : |d| ≤ δ)
    (hχ : χ₁ - 26 * δ ≤ χ) : c * χ₁ / χ ^ 2 + d ≤ 1 + 200 * δ := by
  have hχ₁ : 0 < χ₁ := by linarith
  have hχD0 : 0 < χ₁ - 26 * δ := by linarith
  have hk := ktilde_upper (c₅ := c) (χ₁ := χ₁) (χ := χ) (d₄ := d) (C₅ := 1 + δ) (δ₄ := δ)
    (χlo := χ₁ - 26 * δ) (StageAnalysis.ReducedRampVorticityUpperStatement.box_mem hc (by linarith))
      hχ₁.le hχD0 hχ hd
  have hinv : 1 / (χ₁ - 26 * δ) ≤ 1 + 2 * (27 * δ) := by
    calc 1 / (χ₁ - 26 * δ) ≤ 1 / (1 - 27 * δ) :=
          one_div_le_one_div_of_le (by linarith) (by linarith)
      _ ≤ 1 + 2 * (27 * δ) := Skeleton.StageAux.GrowthSlotsOfLetters.one_div_one_sub_le
          (by positivity) (by linarith)
  have hinv0 : 0 ≤ 1 / (χ₁ - 26 * δ) := by positivity
  have hsq : (1 / (χ₁ - 26 * δ)) ^ 2 ≤ (1 + 54 * δ) ^ 2 :=
    pow_le_pow_left₀ hinv0 (by linarith) 2
  have hsq' : (1 + 54 * δ) ^ 2 ≤ 1 + 131 * δ := by nlinarith
  have hnum : (1 + δ) * χ₁ ≤ 1 + 3 * δ := by nlinarith
  have heq : (1 + δ) * χ₁ / (χ₁ - 26 * δ) ^ 2 = (1 + δ) * χ₁ * (1 / (χ₁ - 26 * δ)) ^ 2 := by grind
  have hprod : (1 + δ) * χ₁ * (1 / (χ₁ - 26 * δ)) ^ 2 ≤ (1 + 3 * δ) * (1 + 131 * δ) :=
    mul_le_mul hnum (hsq.trans hsq') (sq_nonneg _) (by positivity)
  have hfin : (1 + 3 * δ) * (1 + 131 * δ) ≤ 1 + 199 * δ := by nlinarith
  rw [heq] at hk
  linarith

/-- `c χ₁/χ^2 + d ≥ (1 - 200δ)/(1 + τ^2/2)^2` when `χ ≤ X (1 + τ^2/2)` with `X ≤ 1 + 39δ` and
`τ ∈ [0, 1]`. -/
private theorem floor {c d χ χ₁ δ X τ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 128)
    (hχ₁lo : 1 - δ ≤ χ₁) (hc : |c - 1| ≤ δ) (hd : |d| ≤ δ) (hχpos : 0 < χ) (hXpos : 0 < X)
    (hXbd : X ≤ 1 + 39 * δ) (hχX : χ ≤ X * (1 + τ ^ 2 / 2)) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    (1 - 200 * δ) / (1 + τ ^ 2 / 2) ^ 2 ≤ c * χ₁ / χ ^ 2 + d := by
  have hχ₁ : 0 < χ₁ := by linarith
  have hk := ktilde_floor_model (c₅ := c) (χ₁ := χ₁) (χ := χ) (d₄ := d) (c₅lo := 1 - δ)
    (δ₄ := δ) (X := X) (τ := τ) (by linarith [(abs_le.1 hc).1]) (by linarith) hχ₁.le hχpos hχX hd
  have hinvX : 1 - 39 * δ ≤ 1 / X := by
    calc 1 - 39 * δ ≤ 1 / (1 + 39 * δ) := one_sub_le_inv (by positivity)
      _ ≤ 1 / X := one_div_le_one_div_of_le hXpos hXbd
  have hsqX : (1 - 39 * δ) ^ 2 ≤ (1 / X) ^ 2 := pow_le_pow_left₀ (by linarith) hinvX 2
  have hnum : (1 - δ) * (1 - δ) ≤ (1 - δ) * χ₁ := mul_le_mul_of_nonneg_left hχ₁lo (by linarith)
  have hprod : (1 - δ) * (1 - δ) * (1 - 39 * δ) ^ 2 ≤ (1 - δ) * χ₁ * (1 / X) ^ 2 :=
    mul_le_mul hnum hsqX (sq_nonneg _) (mul_nonneg (by linarith) hχ₁.le)
  have h1 : 1 - 2 * δ ≤ (1 - δ) * (1 - δ) := by nlinarith
  have h2 : 1 - 78 * δ ≤ (1 - 39 * δ) ^ 2 := by nlinarith
  have h3 : (1 - 2 * δ) * (1 - 78 * δ) ≤ (1 - δ) * (1 - δ) * (1 - 39 * δ) ^ 2 :=
    mul_le_mul h1 h2 (by linarith) (mul_self_nonneg _)
  have h4 : 1 - 80 * δ ≤ (1 - 2 * δ) * (1 - 78 * δ) := by nlinarith
  have hlow : 1 - 80 * δ ≤ (1 - δ) * χ₁ * (1 / X) ^ 2 := by linarith
  have heq : (1 - δ) * χ₁ / X ^ 2 = (1 - δ) * χ₁ * (1 / X) ^ 2 := by field_simp
  have hq1 : 1 ≤ (1 + τ ^ 2 / 2) ^ 2 := by nlinarith [sq_nonneg τ]
  have hτsq : τ ^ 2 ≤ 1 := by nlinarith
  have hq2 : (1 + τ ^ 2 / 2) ^ 2 ≤ 9 / 4 := by nlinarith
  have hq : 0 < (1 + τ ^ 2 / 2) ^ 2 := by positivity
  rw [heq] at hk
  have hδq : δ * (1 + τ ^ 2 / 2) ^ 2 ≤ 120 * δ := by nlinarith
  have hstep : (1 - 200 * δ) / (1 + τ ^ 2 / 2) ^ 2 ≤
      (1 - δ) * χ₁ * (1 / X) ^ 2 / (1 + τ ^ 2 / 2) ^ 2 - δ := by
    rw [div_le_iff₀ hq, sub_mul, div_mul_cancel₀ _ hq.ne']
    linarith
  linarith

end ReducedSteerCoeffBoundsStatement

open StageAnalysis.ReducedSteerCoeffBoundsStatement Skeleton.StageAux.RecoverS in
/-- Lemma 4.15 (C5): the two-sided bounds on `ksteer`. -/
theorem ReducedSteerCoeffBoundsStatement.proof : ReducedSteerCoeffBoundsStatement := by
  intro pr cLam hP
  refine ⟨200, by norm_num, 1 / 128, by norm_num, ?_⟩
  intro δ hδ0 hδ M hM
  have hδ' : δ ≤ 1 / 64 := by linarith
  have hfl := ramp_floors hP hM hδ0 (by linarith)
  obtain ⟨hXbd, hceil⟩ := ramp_ceilings hP hM hδ0 hδ'
  have hdip := dip_floor hP hM hδ0 hδ'
  obtain ⟨_, hBox, hDat, _, _⟩ := hM
  have hχ₁lo : 1 - δ ≤ M.chi1 := by linarith [(abs_le.1 hDat.2.1).1]
  have hχ₁hi : M.chi1 ≤ 1 + δ := by linarith [(abs_le.1 hDat.2.1).2]
  constructor
  · intro τ hτ hτ1
    have hτb : τ ∈ Icc 0 (min 1 M.tauEnd) := ⟨hτ.1, le_min hτ1 hτ.2⟩
    obtain ⟨_, hχlo⟩ := hfl τ hτb
    obtain ⟨_, hc2, _, _, _, _, hd4⟩ := hBox.2 τ hτ
    have hXpos : 0 < 3 * δ + (1 + δ) * ((1 + δ) * (1 + δ) / (M.chi1 - 13 * δ) + δ) := by
      have : 0 < M.chi1 - 13 * δ := by linarith
      positivity
    exact ⟨ceiling hδ0 hδ hχ₁lo hχ₁hi hc2 hd4 (by linarith),
      floor hδ0 hδ hχ₁lo hc2 hd4 (by linarith) hXpos hXbd (hceil τ hτb) hτ.1 hτ1⟩
  · intro τ hτ
    obtain ⟨_, hχlo⟩ := hdip τ hτ
    obtain ⟨_, hc2, _, _, _, _, hd4⟩ := hBox.2 τ ⟨zero_le_one.trans hτ.1, hτ.2⟩
    exact ceiling hδ0 hδ hχ₁lo hχ₁hi hc2 hd4 hχlo

end AffineCore.StageAnalysis
