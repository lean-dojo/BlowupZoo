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
import AffineCore.Skeleton.Framework.StageAux.SteerAlong
import AffineCore.Skeleton.Framework.StageAux.GrowthSlotsOfLetters
import AffineCore.Skeleton.Proofs.StageAnalysis.ReducedRampVorticityUpper

/-!
# Lemma 4.15 (C11)

We prove `ReducedKickVorticityUpperStatement`: every steer system with small model error has, during
the kick, `W ≤ 1 + K δ + (1 + K δ) μ ∫ η₂` with the mass of `η₂` used so far, and
`W ≤ 1 + c_Λ + K δ`.
-/

public section

open Set MeasureTheory intervalIntegral
open AffineCore.Skeleton.StageAux.RecoverS

namespace AffineCore.StageAnalysis

namespace ReducedKickVorticityUpperStatement

/-- The arithmetic of part (C11): for `0 < δ ≤ 1/32` and `|χ₁ - 1| ≤ δ`, the floor `-w_T` of `W` on
the first unit of clock has `w_T ≤ 5δ`, the floors of `χ` before and during the kick are at least
`1 - 8δ` and `1 - 10δ`, and the resulting bound on `W(1)` and the factor in front of `μ ∫ η₂` are
at most `1 + 32δ`. -/
private theorem arith {δ χ₁ : ℝ} (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 32) (hχ₁ : |χ₁ - 1| ≤ δ) :
    let wT := 2 * δ + 2 * (1 + δ) * δ / χ₁
    let χTlo := χ₁ - ((1 + δ) * wT + δ)
    let χlod := χTlo - ((1 + δ) * 1 + δ) * δ
    let WT := 2 * δ + (1 + δ) ^ 2 / χTlo
    0 < χ₁ ∧ 0 ≤ wT ∧ wT ≤ 5 * δ ∧ 1 - 8 * δ ≤ χTlo ∧ 0 < χTlo ∧ 1 - 10 * δ ≤ χlod ∧
      0 < χlod ∧ WT + ((1 + δ) / χlod + δ) * δ ≤ 1 + 32 * δ ∧
      (1 + δ) * (1 + δ) * χ₁ / χlod ≤ 1 + 32 * δ := by
  intro wT χTlo χlod WT
  obtain ⟨hlo, hhi⟩ := abs_le.1 hχ₁
  have hχ₁pos : 0 < χ₁ := by linarith
  have hwT0 : 0 ≤ wT := by positivity
  have hfrac : 2 * (1 + δ) * δ / χ₁ ≤ 3 * δ := by
    rw [div_le_iff₀ hχ₁pos]
    nlinarith
  have hwT5 : wT ≤ 5 * δ := by linarith
  have hTlo : 1 - 8 * δ ≤ χTlo := by nlinarith
  have hTlo0 : 0 < χTlo := by linarith
  have hlod : 1 - 10 * δ ≤ χlod := by nlinarith
  have hlod0 : 0 < χlod := by linarith
  have hinvT : 1 / χTlo ≤ 1 + 16 * δ := by
    have h := Skeleton.StageAux.GrowthSlotsOfLetters.one_div_one_sub_le (y := 8 * δ)
        (by linarith) (by linarith)
    have h' : 1 / χTlo ≤ 1 / (1 - 8 * δ) :=
      one_div_le_one_div_of_le (by linarith) hTlo
    linarith
  have hinvd : 1 / χlod ≤ 1 + 20 * δ := by
    have h := Skeleton.StageAux.GrowthSlotsOfLetters.one_div_one_sub_le (y := 10 * δ)
        (by linarith) (by linarith)
    have h' : 1 / χlod ≤ 1 / (1 - 10 * δ) :=
      one_div_le_one_div_of_le (by linarith) hlod
    linarith
  have hsq : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith
  have hWT : WT ≤ 1 + 23 * δ := by
    change 2 * δ + (1 + δ) ^ 2 / χTlo ≤ 1 + 23 * δ
    have h1 : (1 + δ) ^ 2 / χTlo = (1 + δ) ^ 2 * (1 / χTlo) := by ring
    rw [h1]
    have h2 : (1 + δ) ^ 2 * (1 / χTlo) ≤ (1 + 3 * δ) * (1 + 16 * δ) :=
      mul_le_mul hsq hinvT (by positivity) (by positivity)
    nlinarith
  have hlin : ((1 + δ) / χlod + δ) * δ ≤ 2 * δ := by
    have h1 : (1 + δ) / χlod = (1 + δ) * (1 / χlod) := by ring
    have h2 : (1 + δ) * (1 / χlod) ≤ (1 + δ) * (1 + 20 * δ) :=
      mul_le_mul_of_nonneg_left hinvd (by linarith)
    rw [h1]
    nlinarith
  have hcube : (1 + δ) * (1 + δ) * χ₁ ≤ 1 + 4 * δ := by nlinarith
  have hcoef : (1 + δ) * (1 + δ) * χ₁ / χlod ≤ 1 + 32 * δ := by
    have h1 : (1 + δ) * (1 + δ) * χ₁ / χlod = (1 + δ) * (1 + δ) * χ₁ * (1 / χlod) := by ring
    rw [h1]
    have h2 : (1 + δ) * (1 + δ) * χ₁ * (1 / χlod) ≤ (1 + 4 * δ) * (1 + 20 * δ) :=
      mul_le_mul hcube hinvd (by positivity) (by positivity)
    nlinarith
  exact ⟨hχ₁pos, hwT0, hwT5, hTlo, hTlo0, hlod, hlod0, by linarith, hcoef⟩

/-- The mass `dipPrim` of a nonnegative integrable bump used up to clock `τ ≥ 1` lies between `0`
and its total mass. -/
private theorem dipPrim_mem {eta2 : ℝ → ℝ} (hnn : ∀ y, 0 ≤ eta2 y) (hint : Integrable eta2)
    {L τ : ℝ} (hL : 0 ≤ L) (hτ : 1 ≤ τ) :
    0 ≤ Skeleton.StageAux.SteerAlong.dipPrim eta2 L τ ∧
    Skeleton.StageAux.SteerAlong.dipPrim eta2 L τ ≤ ∫ y, eta2 y := by
  have hu : 0 ≤ L * (τ - 1) := mul_nonneg hL (by linarith)
  unfold Skeleton.StageAux.SteerAlong.dipPrim
  rw [integral_of_le hu]
  refine ⟨setIntegral_nonneg measurableSet_Ioc (fun y _ ↦ hnn y), ?_⟩
  exact setIntegral_le_integral hint (Filter.Eventually.of_forall hnn)

/-- The kick bump `η₂` of admissible steer profiles is integrable. -/
private theorem eta2_integrable {pr : SteerProfiles} (hpr : ProfileConditions pr) :
    Integrable pr.eta2 := by
  have hc : Continuous pr.eta2 := hpr.eta2_smooth.continuous
  have hK : HasCompactSupport pr.eta2 :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
      (hpr.eta2_support.trans Ioo_subset_Icc_self)
  exact hc.integrable_of_hasCompactSupport hK

end ReducedKickVorticityUpperStatement

open StageAnalysis.ReducedKickVorticityUpperStatement

/-- Lemma 4.15 (C11): the upper bounds on `W` during the kick. -/
theorem ReducedKickVorticityUpperStatement.proof : ReducedKickVorticityUpperStatement := by
  intro pr cLam hpr
  refine ⟨32 * (2 + |cLam|), by positivity, 1 / 32, by norm_num, ?_⟩
  intro δ hδ hδ0 M hM τ hτ
  obtain ⟨hEq, hBox, hDat, hμc, hEnv⟩ := hM
  obtain ⟨-, hbox⟩ := hBox
  obtain ⟨hχ0, hχ₁abs, hW0abs, -, hLpos, hLinv, hμ0, -, hτEnd⟩ := hDat
  have h1τ : (1 : ℝ) ≤ M.tauEnd := hτ.1.trans hτ.2
  obtain ⟨hχ₁pos, hwT0, hwT5, hTlo, hTlo0, hlod, hlod0, hsum, hcoef⟩ :=
    arith hδ hδ0 hχ₁abs
  set wT : ℝ := 2 * δ + 2 * (1 + δ) * δ / M.chi1
  set χTlo : ℝ := M.chi1 - ((1 + δ) * wT + δ)
  set χlod : ℝ := χTlo - ((1 + δ) * 1 + δ) * δ
  set WT : ℝ := 2 * δ + (1 + δ) ^ 2 / χTlo
  have hηc : Continuous pr.eta2 := hpr.eta2_smooth.continuous
  have hint := eta2_integrable hpr
  have hc1 : ∀ s ∈ Icc 0 M.tauEnd, M.c1 s ∈ Icc 0 (1 + δ) := fun s hs ↦ by grind
  have hc2 : ∀ s ∈ Icc 0 M.tauEnd, M.c2 s ∈ Icc 0 (1 + δ) := fun s hs ↦ by grind
  have hc3 : ∀ s ∈ Icc 0 M.tauEnd, M.c3 s ∈ Icc 0 (1 + δ) := fun s hs ↦ by grind
  have hd1 : ∀ s ∈ Icc 0 M.tauEnd, |M.d1 s| ≤ δ := fun s hs ↦ (hbox s hs).2.2.2.1
  have hd2 : ∀ s ∈ Icc 0 M.tauEnd, |M.d2 s| ≤ δ := fun s hs ↦ (hbox s hs).2.2.2.2.1
  have hd3 : ∀ s ∈ Icc 0 M.tauEnd, |M.d3 s| ≤ δ := fun s hs ↦ (hbox s hs).2.2.2.2.2.1
  have hχhalf : ∀ s ∈ Icc 0 M.tauEnd, M.chi1 / 2 ≤ M.chi s := fun s hs ↦ by
    have := (hEnv s hs).1
    rw [le_div_iff₀ hχ₁pos] at this
    linarith
  have hWenv : ∀ s ∈ Icc 0 M.tauEnd, -1 ≤ M.W s := fun s hs ↦ (hEnv s hs).2.2.1
  have hsub1 : Icc (0 : ℝ) 1 ⊆ Icc 0 M.tauEnd := Icc_subset_Icc le_rfl h1τ
  have hsub1o : Ioo (0 : ℝ) 1 ⊆ Icc 0 M.tauEnd := Ioo_subset_Icc_self.trans hsub1
  have hmin : min 1 M.tauEnd = 1 := min_eq_left h1τ
  have hWd1 : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt M.W (M.c2 s * M.gsteerFirst pr s / M.chi s + M.d2 s) s := fun s hs ↦
    hEq.eqM2a s (by rw [hmin]; exact hs)
  have hM2r : ∀ s ∈ Ioo (0 : ℝ) 1, M.c2 s * M.gsteerFirst pr s / M.chi s + M.d2 s =
      M.c2 s * (pr.eta s + M.d3 s * (1 - pr.eta s)) / M.chi s + M.d2 s := fun s _ ↦ rfl
  have hη : ∀ s ∈ Ioo (0 : ℝ) 1, pr.eta s ∈ Icc (0 : ℝ) 1 := fun s hs ↦
    StageAnalysis.ReducedRampVorticityUpperStatement.eta_mem hpr _
  have hWc1 : ContinuousOn M.W (Icc 0 1) := hEq.W_cont.mono hsub1
  have hχc1 : ContinuousOn M.chi (Icc 0 1) := hEq.chi_cont.mono hsub1
  have hχd1 : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt M.chi (M.c1 s * M.W s + M.d1 s) s := fun s hs ↦
    hEq.eqM1 s ⟨hs.1, hs.2.trans_le h1τ⟩
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hC1 := W_lower_ramp (a := 0) (b := 1) (C₂ := 1 + δ) (δ₂ := δ) (δ₃ := δ)
    (χlo := M.chi1 / 2) hWc1 hWd1 hM2r hη (fun s hs ↦ hd3 s (hsub1o hs))
    (fun s hs ↦ hc2 s (hsub1o hs)) (fun s hs ↦ hd2 s (hsub1o hs)) (by positivity)
    (fun s hs ↦ hχhalf s (hsub1o hs))
  have hC2 := chi_lower (a := 0) (b := 1) (C₁ := 1 + δ) (δ₁ := δ) (wlo := wT) hχc1 hχd1
    (fun _ _ ↦ rfl) (fun s hs ↦ hc1 s (hsub1o hs)) (fun s hs ↦ hd1 s (hsub1o hs)) hwT0
    (fun s hs ↦ by
      have h := hC1 s (Ioo_subset_Icc_self hs)
      have hW0 := (abs_le.1 hW0abs).1
      have heq : (1 + δ) * δ / (M.chi1 / 2) = 2 * (1 + δ) * δ / M.chi1 := by ring
      rw [heq] at h
      have hcoef0 : 0 ≤ 2 * (1 + δ) * δ / M.chi1 + δ := by positivity
      have hs1 : (2 * (1 + δ) * δ / M.chi1 + δ) * (s - 0) ≤ (2 * (1 + δ) * δ / M.chi1 + δ) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [hs.2]) hcoef0
      change -(2 * δ + 2 * (1 + δ) * δ / M.chi1) ≤ M.W s
      linarith)
  have hχfloor1 : ∀ s ∈ Icc (0 : ℝ) 1, χTlo ≤ M.chi s := fun s hs ↦ by
    have h := hC2 s hs
    rw [hχ0] at h
    have hcoef0 : 0 ≤ (1 + δ) * wT + δ := by positivity
    have : ((1 + δ) * wT + δ) * (s - 0) ≤ ((1 + δ) * wT + δ) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [hs.2]) hcoef0
    change M.chi1 - ((1 + δ) * wT + δ) ≤ M.chi s
    linarith
  have hC3 := W_upper_ramp (a := 0) (b := 1) (C₂ := 1 + δ) (δ₂ := δ) (δ₃ := δ) (χlo := χTlo)
    hWc1 hWd1 hM2r hη (fun s hs ↦ hd3 s (hsub1o hs)) (fun s hs ↦ hc2 s (hsub1o hs))
    (fun s hs ↦ hd2 s (hsub1o hs)) hTlo0 (fun s hs ↦ hχfloor1 s (Ioo_subset_Icc_self hs))
  have hW1hi : M.W 1 ≤ WT := by
    have h := hC3 1 hone
    have hW0 := (abs_le.1 hW0abs).2
    simp only [sub_zero, mul_one] at h
    have heq : (1 + δ) * (1 + δ) / χTlo = (1 + δ) ^ 2 / χTlo := by ring
    change M.W 1 ≤ 2 * δ + (1 + δ) ^ 2 / χTlo
    linarith
  have hsub2 : Icc 1 M.tauEnd ⊆ Icc 0 M.tauEnd := Icc_subset_Icc zero_le_one le_rfl
  have hsub2o : Ioo 1 M.tauEnd ⊆ Icc 0 M.tauEnd := Ioo_subset_Icc_self.trans hsub2
  have hWc2 : ContinuousOn M.W (Icc 1 M.tauEnd) := hEq.W_cont.mono hsub2
  have hχc2 : ContinuousOn M.chi (Icc 1 M.tauEnd) := hEq.chi_cont.mono hsub2
  have hχd2 : ∀ s ∈ Ioo 1 M.tauEnd, HasDerivAt M.chi (M.c1 s * M.W s + M.d1 s) s := fun s hs ↦
    hEq.eqM1 s ⟨zero_lt_one.trans hs.1, hs.2⟩
  have hWd2 : ∀ s ∈ Ioo 1 M.tauEnd,
      HasDerivAt M.W (M.c2 s * M.gsteerDip pr s / M.chi s + M.d2 s) s := hEq.eqM2b
  have hM2d : ∀ s ∈ Ioo 1 M.tauEnd, M.c2 s * M.gsteerDip pr s / M.chi s + M.d2 s =
      M.c2 s * (1 + M.mu * M.c3 s * M.Lm * M.chi1 * pr.eta2 (M.Lm * (s - 1))) / M.chi s +
        M.d2 s := fun s _ ↦ rfl
  have hlen : M.tauEnd - 1 ≤ δ := by
    have : M.tauEnd ≤ 1 + M.Lm⁻¹ := hτEnd
    linarith
  have hC12 := chi_lower (a := 1) (b := M.tauEnd) (C₁ := 1 + δ) (δ₁ := δ) (wlo := 1) hχc2 hχd2
    (fun _ _ ↦ rfl) (fun s hs ↦ hc1 s (hsub2o hs)) (fun s hs ↦ hd1 s (hsub2o hs)) zero_le_one
    (fun s hs ↦ hWenv s (hsub2o hs))
  have hχfloor2 : ∀ s ∈ Ioo 1 M.tauEnd, χlod ≤ M.chi s := fun s hs ↦ by
    have h := hC12 s (Ioo_subset_Icc_self hs)
    have h1 := hχfloor1 1 hone
    have hcoef0 : 0 ≤ (1 + δ) * 1 + δ := by positivity
    have : ((1 + δ) * 1 + δ) * (s - 1) ≤ ((1 + δ) * 1 + δ) * δ :=
      mul_le_mul_of_nonneg_left (by linarith [hs.2]) hcoef0
    change χTlo - ((1 + δ) * 1 + δ) * δ ≤ M.chi s
    linarith
  have hE : ∀ s ∈ Ioo 1 M.tauEnd, HasDerivAt (Skeleton.StageAux.SteerAlong.dipPrim pr.eta2 M.Lm)
      (M.Lm * pr.eta2 (M.Lm * (s - 1))) s := fun s _ ↦
    Skeleton.StageAux.SteerAlong.hasDerivAt_dipPrim hηc M.Lm s
  have hC11 := W_upper_dip (a := 1) (b := M.tauEnd) (μ := M.mu) (L := M.Lm) (χ₁ := M.chi1)
    (C₂ := 1 + δ) (C₃ := 1 + δ) (χlo := χlod) (δ₂ := δ)
    (e := fun s ↦ pr.eta2 (M.Lm * (s - 1))) (E := Skeleton.StageAux.SteerAlong.dipPrim pr.eta2 M.Lm)
    hWc2 hWd2 hM2d hμ0 hLpos.le hχ₁pos.le (fun s hs ↦ hc2 s (hsub2o hs))
    (fun s hs ↦ hc3 s (hsub2o hs)) (fun s _ ↦ hpr.eta2_nonneg _)
    (Skeleton.StageAux.SteerAlong.continuous_dipPrim hηc M.Lm).continuousOn hE hlod0 hχfloor2
    (fun s hs ↦ hd2 s (hsub2o hs)) τ hτ
  rw [Skeleton.StageAux.SteerAlong.dipPrim_one, sub_zero] at hC11
  set I : ℝ := Skeleton.StageAux.SteerAlong.dipPrim pr.eta2 M.Lm τ
  have hIdef : I = ∫ y in (0 : ℝ)..(M.Lm * (τ - 1)), pr.eta2 y := rfl
  obtain ⟨hI0, hI1⟩ : 0 ≤ I ∧ I ≤ 1 := by
    have h := dipPrim_mem hpr.eta2_nonneg hint hLpos.le hτ.1
    rw [hpr.eta2_integral] at h
    exact h
  have hμI : 0 ≤ M.mu * I := mul_nonneg hμ0 hI0
  have hstep : M.W τ ≤ 1 + 32 * δ + (1 + 32 * δ) * (M.mu * I) := by
    have hlinc : 0 ≤ (1 + δ) / χlod + δ := by positivity
    have h1 : ((1 + δ) / χlod + δ) * (τ - 1) ≤ ((1 + δ) / χlod + δ) * δ :=
      mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hlinc
    have h2 : (1 + δ) * (1 + δ) * M.mu * M.chi1 / χlod * I =
        (1 + δ) * (1 + δ) * M.chi1 / χlod * (M.mu * I) := by ring
    have h3 : (1 + δ) * (1 + δ) * M.chi1 / χlod * (M.mu * I) ≤ (1 + 32 * δ) * (M.mu * I) :=
      mul_le_mul_of_nonneg_right hcoef hμI
    linarith [hC11, hW1hi, h1, h2, h3, hsum]
  have hK32 : (32 : ℝ) ≤ 32 * (2 + |cLam|) := by
    have := abs_nonneg cLam; nlinarith
  have hKc : 32 * (1 + cLam) ≤ 32 * (2 + |cLam|) := by
    have := le_abs_self cLam; nlinarith
  refine ⟨?_, ?_⟩
  · rw [← hIdef]
    have h1 : 32 * δ ≤ 32 * (2 + |cLam|) * δ := by nlinarith
    have h2 : (1 + 32 * δ) * (M.mu * I) ≤ (1 + 32 * (2 + |cLam|) * δ) * (M.mu * I) :=
      mul_le_mul_of_nonneg_right (by linarith) hμI
    calc M.W τ ≤ 1 + 32 * δ + (1 + 32 * δ) * (M.mu * I) := hstep
      _ ≤ 1 + 32 * (2 + |cLam|) * δ + (1 + 32 * (2 + |cLam|) * δ) * M.mu * I := by linarith
  · have hμI1 : M.mu * I ≤ cLam := by
      have : M.mu * I ≤ M.mu * 1 := mul_le_mul_of_nonneg_left hI1 hμ0
      linarith
    have h2 : (1 + 32 * δ) * (M.mu * I) ≤ (1 + 32 * δ) * cLam :=
      mul_le_mul_of_nonneg_left hμI1 (by positivity)
    have h3 : 32 * (1 + cLam) * δ ≤ 32 * (2 + |cLam|) * δ :=
      mul_le_mul_of_nonneg_right hKc hδ.le
    have h4 : (1 + 32 * δ) * cLam = cLam + 32 * (δ * cLam) := by ring
    have h5 : 32 * (1 + cLam) * δ = 32 * δ + 32 * (δ * cLam) := by ring
    linarith [hstep, h2, h3, h4, h5]

end AffineCore.StageAnalysis
