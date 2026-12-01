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
# Lemma 4.15 (C6)

We prove `ReducedRampSlopeLowerStatement` with the constant `K = 66` and range `δ₀ = 1/32`: every
steer system with small model error has `v > 0` and `v ≥ (1 - K δ)/(1 + τ)` in the first unit of
clock, and `v(1) ≥ 1/2 - K δ`. The floor compares `v` with the solution `v₀/(1 + k v₀ τ)` of the
Riccati equation with constant coefficient.
-/

public section

noncomputable section

open Set
open AffineCore.Skeleton.StageAux.RecoverS

namespace AffineCore.StageAnalysis

namespace ReducedRampSlopeLowerStatement

/-- The constant `K = 66` of part (C6). -/
private def K : ℝ := 66

/-- The range `δ₀ = 1/32` of part (C6). -/
private def d0 : ℝ := 1 / 32

/-- A number within `δ ≤ 1/32` of `1` is positive and lies in `[1 - δ, 1 + δ] ⊆ [0, 1 + δ]`. -/
private theorem box {x δ : ℝ} (hx : |x - 1| ≤ δ) (hδ0 : δ ≤ 1 / 32) :
    x ∈ Icc 0 (1 + δ) ∧ 0 < x ∧ 1 - δ ≤ x ∧ x ≤ 1 + δ := by grind

/-- The ceiling of `ksteer` in the first unit of clock: `(1 + δ) χ₁/(χ₁ - E)^2 + δ ≤ 1 + 65δ`, with
`E ≤ 9δ` the error of `χ`. -/
private theorem khi_bound {δ χ₁ e₁ E : ℝ} (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 32)
    (hχ₁ : |χ₁ - 1| ≤ δ) (he₁ : e₁ = (1 + δ) * δ / (χ₁ / 2) + δ)
    (hE : E = (1 + δ) * (δ + e₁) + δ) :
    0 ≤ E ∧ E ≤ 9 * δ ∧ 0 < χ₁ - E ∧
      (1 + δ) * χ₁ / (χ₁ - E) ^ 2 + δ ≤ 1 + 65 * δ := by
  obtain ⟨-, hχpos, hχlo, hχhi⟩ := box hχ₁ hδ0
  have hχ2 : 0 < χ₁ / 2 := by linarith
  have he₁le : e₁ ≤ 5 * δ := by
    have h : (1 + δ) * δ / (χ₁ / 2) ≤ 4 * δ := by
      rw [div_le_iff₀ hχ2]
      nlinarith
    rw [he₁]
    linarith
  have he₁nn : 0 ≤ e₁ := by
    rw [he₁]
    have : 0 ≤ (1 + δ) * δ / (χ₁ / 2) := by positivity
    linarith
  have hEle : E ≤ 9 * δ := by nlinarith
  have hEnn : 0 ≤ E := by nlinarith
  have hfloor : 0 < χ₁ - E := by linarith
  refine ⟨hEnn, hEle, hfloor, ?_⟩
  have hsq : (χ₁ - 9 * δ) ^ 2 ≤ (χ₁ - E) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hkey : (1 + δ) * χ₁ ≤ (1 + 64 * δ) * (χ₁ - 9 * δ) ^ 2 := by
    set w : ℝ := χ₁ - 9 * δ with hw
    have hχw : χ₁ = w + 9 * δ := by rw [hw]; ring
    rw [hχw]
    nlinarith [mul_nonneg hδ.le (by linarith : (0 : ℝ) ≤ w - 11 / 16),
      mul_nonneg hδ.le (mul_nonneg (by linarith : (0 : ℝ) ≤ w - 11 / 16)
        (by linarith : (0 : ℝ) ≤ w - 11 / 16)),
      mul_nonneg hδ.le (by linarith : (0 : ℝ) ≤ 1 - w), mul_nonneg hδ.le hδ.le]
  have hdiv : (1 + δ) * χ₁ / (χ₁ - E) ^ 2 ≤ 1 + 64 * δ := by
    rw [div_le_iff₀ (by positivity)]
    calc (1 + δ) * χ₁ ≤ (1 + 64 * δ) * (χ₁ - 9 * δ) ^ 2 := hkey
      _ ≤ (1 + 64 * δ) * (χ₁ - E) ^ 2 := mul_le_mul_of_nonneg_left hsq (by linarith)
  linarith

/-- If `w ≥ v₀/(1 + k v₀ τ)` with `k ≤ 1 + K₁ δ` and `v₀` within `δ` of `1`, then
`w ≥ (1 - (K₁ + 1) δ)/(1 + τ)`. -/
private theorem floor {v₀ w khi δ K₁ τ : ℝ} (hv₀ : |v₀ - 1| ≤ δ) (hδ : 0 ≤ δ)
    (hδ0 : δ ≤ 1 / 32) (hkhi0 : 0 ≤ khi) (hkhi : khi ≤ 1 + K₁ * δ) (hK₁ : 0 ≤ K₁) (hτ : 0 ≤ τ)
    (hw : 0 < w) (hfl : v₀ / (1 + khi * v₀ * τ) ≤ w) :
    (1 - (K₁ + 1) * δ) / (1 + τ) ≤ w := by
  obtain ⟨-, hvpos, hvlo, -⟩ := box hv₀ hδ0
  have hden : 0 < 1 + khi * v₀ * τ := by positivity
  have hτ1 : 0 < 1 + τ := by linarith
  rcases le_or_gt (1 - (K₁ + 1) * δ) 0 with hneg | hpos
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg hneg hτ1.le) hw.le
  · refine le_trans ?_ hfl
    rw [div_le_div_iff₀ hτ1 hden]
    have h1 : (1 - (K₁ + 1) * δ) * khi ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hkhi hpos.le
      nlinarith [mul_nonneg hK₁ (mul_nonneg (by linarith : (0 : ℝ) ≤ K₁ + 1) (mul_nonneg hδ hδ))]
    have h2 : (1 - (K₁ + 1) * δ) * khi * (v₀ * τ) ≤ 1 * (v₀ * τ) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith

end ReducedRampSlopeLowerStatement

open StageAnalysis.ReducedRampSlopeLowerStatement SteerSystem in
/-- Lemma 4.15 (C6): the floor of `v` in the first unit of clock. -/
theorem ReducedRampSlopeLowerStatement.proof : ReducedRampSlopeLowerStatement := by
  intro pr cLam hpc
  refine ⟨K, by norm_num [K], d0,
    by norm_num [d0], ?_⟩
  intro δ hδ hδ0 M hM
  have hδ0' : δ ≤ 1 / 32 := by simpa [d0] using hδ0
  obtain ⟨hEq, hBox, hData, -, hEnv⟩ := hM
  obtain ⟨hc4, hcoef⟩ := hBox
  obtain ⟨hchi0, hchi1, hW0, hv0, -, -, -, _, -⟩ := hData
  obtain ⟨-, hχpos, hχlo, _⟩ := box hchi1 hδ0'
  set b : ℝ := min 1 M.tauEnd
  have hbsub : Icc 0 b ⊆ Icc 0 M.tauEnd := Icc_subset_Icc le_rfl (min_le_right _ _)
  have hbsub' : Ioo 0 b ⊆ Ioo 0 M.tauEnd := Ioo_subset_Ioo le_rfl (min_le_right _ _)
  have hIcc : ∀ τ ∈ Ioo 0 b, τ ∈ Icc 0 M.tauEnd := fun τ hτ ↦ hbsub (Ioo_subset_Icc_self hτ)
  have hc1 : ∀ τ ∈ Ioo 0 b, M.c1 τ ∈ Icc 0 (1 + δ) := fun τ hτ ↦
    (box (hcoef τ (hIcc τ hτ)).1 hδ0').1
  have hc2 : ∀ τ ∈ Ioo 0 b, M.c2 τ ∈ Icc 0 (1 + δ) := fun τ hτ ↦
    (box (hcoef τ (hIcc τ hτ)).2.1 hδ0').1
  have hd1 : ∀ τ ∈ Ioo 0 b, |M.d1 τ| ≤ δ := fun τ hτ ↦ (hcoef τ (hIcc τ hτ)).2.2.2.1
  have hd2 : ∀ τ ∈ Ioo 0 b, |M.d2 τ| ≤ δ := fun τ hτ ↦ (hcoef τ (hIcc τ hτ)).2.2.2.2.1
  have hd3 : ∀ τ ∈ Ioo 0 b, |M.d3 τ| ≤ δ := fun τ hτ ↦ (hcoef τ (hIcc τ hτ)).2.2.2.2.2.1
  have hd4 : ∀ τ ∈ Ioo 0 b, |M.d4 τ| ≤ δ := fun τ hτ ↦ (hcoef τ (hIcc τ hτ)).2.2.2.2.2.2
  have hη : ∀ τ ∈ Ioo 0 b, pr.eta τ ∈ Icc (0 : ℝ) 1 :=
    fun τ _ ↦ StageAnalysis.ReducedRampVorticityUpperStatement.eta_mem hpc τ
  have hχenv : ∀ τ ∈ Ioo 0 b, M.chi1 / 2 ≤ M.chi τ := fun τ hτ ↦ by
    have h := (hEnv τ (hIcc τ hτ)).1
    rw [le_div_iff₀ hχpos] at h
    linarith
  have hχc : ContinuousOn M.chi (Icc 0 b) := hEq.chi_cont.mono hbsub
  have hWc : ContinuousOn M.W (Icc 0 b) := hEq.W_cont.mono hbsub
  have hvc : ContinuousOn M.v (Icc 0 b) := hEq.v_cont.mono hbsub
  have hχd : ∀ τ ∈ Ioo 0 b, HasDerivAt M.chi (M.c1 τ * M.W τ + M.d1 τ) τ := fun τ hτ ↦
    hEq.eqM1 τ (hbsub' hτ)
  have hWd : ∀ τ ∈ Ioo 0 b,
      HasDerivAt M.W (M.c2 τ * (pr.eta τ + M.d3 τ * (1 - pr.eta τ)) / M.chi τ + M.d2 τ) τ :=
    fun τ hτ ↦ hEq.eqM2a τ hτ
  have hvd : ∀ τ ∈ Ioo 0 b,
      HasDerivAt M.v (M.fsteerFirst pr τ - M.ksteer τ * M.v τ ^ 2) τ := fun τ hτ ↦ hEq.eqM3a τ hτ
  set e₁ : ℝ := (1 + δ) * δ / (M.chi1 / 2) + δ with he₁
  set E : ℝ := (1 + δ) * (δ + e₁) + δ with hE
  obtain ⟨hEnn, -, hfloor, hkhi⟩ := khi_bound hδ hδ0' hchi1 he₁ hE
  have hW : ∀ τ ∈ Ioo 0 b, -(δ + e₁) ≤ M.W τ := by
    intro τ hτ
    have h := W_lower_ramp (a := 0) (b := b) hWc hWd (fun _ _ ↦ rfl) hη hd3 hc2 hd2
      (by linarith : 0 < M.chi1 / 2) hχenv τ (Ioo_subset_Icc_self hτ)
    have hW0' := (abs_le.1 hW0).1
    have he₁0 : 0 ≤ (1 + δ) * δ / (M.chi1 / 2) + δ := by positivity
    have hτ1 : τ - 0 ≤ 1 := by linarith [hτ.2, min_le_left 1 M.tauEnd]
    have : ((1 + δ) * δ / (M.chi1 / 2) + δ) * (τ - 0) ≤ (1 + δ) * δ / (M.chi1 / 2) + δ := by
      nlinarith [hτ.1]
    rw [he₁]
    linarith
  have hχfl : ∀ τ ∈ Ioo 0 b, M.chi1 - E ≤ M.chi τ := by
    intro τ hτ
    have h := chi_lower (a := 0) (b := b) hχc hχd (fun _ _ ↦ rfl) hc1 hd1
      (wlo := δ + e₁) (by positivity) hW τ (Ioo_subset_Icc_self hτ)
    rw [hchi0] at h
    have hτ1 : τ - 0 ≤ 1 := by linarith [hτ.2, min_le_left 1 M.tauEnd]
    have : ((1 + δ) * (δ + e₁) + δ) * (τ - 0) ≤ (1 + δ) * (δ + e₁) + δ := by
      nlinarith [hτ.1]
    rw [hE]
    linarith
  set khi : ℝ := (1 + δ) * M.chi1 / (M.chi1 - E) ^ 2 + δ with hkhi_def
  have hkhi0 : 0 ≤ khi := by rw [hkhi_def]; positivity
  have hk : ∀ τ ∈ Ioo 0 b, M.ksteer τ ≤ khi := fun τ hτ ↦
    ktilde_upper (hc2 τ hτ) hχpos.le hfloor (hχfl τ hτ) (hd4 τ hτ)
  have hc4' : 0 ≤ M.c4 := (box hc4 hδ0').2.1.le
  have hsrc : ∀ τ ∈ Ioo 0 b, 0 ≤ M.fsteerFirst pr τ := fun τ hτ ↦
    srcRamp_nonneg hc4' (hη τ hτ) hχpos
  have hv0pos : 0 < M.v 0 := (box hv0 hδ0').2.1
  have hC6 := v_pos_lower_ramp (a := 0) (b := b) (src := M.fsteerFirst pr) (k := M.ksteer)
    hvc hvd (fun _ _ ↦ rfl) hsrc hkhi0 hk hv0pos
  have hfirst : ∀ τ ∈ Icc 0 M.tauEnd, τ ≤ 1 →
      0 < M.v τ ∧ (1 - K * δ) / (1 + τ) ≤ M.v τ := by
    intro τ hτ hτ1
    have hτb : τ ∈ Icc 0 b := ⟨hτ.1, le_min hτ1 hτ.2⟩
    obtain ⟨hpos, -, hfl⟩ := hC6 τ hτb
    refine ⟨hpos, ?_⟩
    have h := floor (K₁ := 65) hv0 hδ.le hδ0' hkhi0 hkhi (by norm_num) hτ.1 hpos
      (by simpa using hfl)
    have hK : K = 65 + 1 := by norm_num [K]
    rw [hK]
    exact h
  refine ⟨hfirst, fun h1 ↦ ?_⟩
  have h := (hfirst 1 ⟨zero_le_one, h1⟩ le_rfl).2
  have hKδ : 0 ≤ K * δ := by
    have : (0 : ℝ) ≤ K := by norm_num [K]
    positivity
  have : 1 / 2 - K * δ ≤ (1 - K * δ) / (1 + 1) := by linarith
  exact this.trans h

end AffineCore.StageAnalysis
