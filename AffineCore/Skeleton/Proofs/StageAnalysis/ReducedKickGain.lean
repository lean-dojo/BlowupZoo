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
# Lemma 4.15 (C14)

We prove `ReducedKickGainStatement` from part (C13): for `v̄ > 3/2` every steer system with small
model error keeps `log P` within `K δ` of its value at clock `1` during the kick.
-/

public section

open Set
open AffineCore.Skeleton.StageAux.RecoverS

namespace AffineCore.StageAnalysis

namespace ReducedKickGainStatement

/-- `|c₂ χ₁/χ^2 + d₄| ≤ 13` when the coefficients are within `δ ≤ 1/2` of their model values and
`χ ≥ χ₁/2`. -/
private theorem abs_ksteer_le {c2 chi1 chi d4 δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hc2 : |c2 - 1| ≤ δ) (hchi1 : |chi1 - 1| ≤ δ) (hchi : chi1 / 2 ≤ chi) (hd4 : |d4| ≤ δ) :
    |c2 * chi1 / chi ^ 2 + d4| ≤ 13 := by
  obtain ⟨hc2lo, hc2hi⟩ := abs_le.1 hc2
  obtain ⟨h1lo, _⟩ := abs_le.1 hchi1
  obtain ⟨hd4lo, hd4hi⟩ := abs_le.1 hd4
  have hchi1pos : 0 < chi1 := by linarith
  have hchipos : 0 < chi := by linarith
  have hc2nn : 0 ≤ c2 := by linarith
  have hfrac : c2 * chi1 / chi ^ 2 ≤ 12 := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : (chi1 / 2) ^ 2 ≤ chi ^ 2 := pow_le_pow_left₀ (by linarith) hchi 2
    nlinarith
  have hfrac0 : 0 ≤ c2 * chi1 / chi ^ 2 := by positivity
  rw [abs_le]
  constructor <;> linarith

end ReducedKickGainStatement

open StageAnalysis.ReducedKickGainStatement

/-- Lemma 4.15 (C14): `log P` moves by at most `K δ` during the kick. Derived from (C13). -/
theorem ReducedKickGainStatement.proof (h13 : ReducedKickSlopeAntitoneStatement) :
    ReducedKickGainStatement := by
  intro pr cLam vBar hpr hv
  obtain ⟨K13, hK13, δ13, hδ13, hC13⟩ :=
    h13 pr cLam vBar (max vBar (cLam - 1 / 2) + 1) hpr hv (by linarith)
  set V : ℝ := max vBar (cLam - 1 / 2) + K13 * δ13
  refine ⟨13 * V, by positivity, min δ13 (1 / 2), lt_min hδ13 (by norm_num), ?_⟩
  intro δ hδ hδ0 M hM τ hτ
  have hδ13' : δ ≤ δ13 := hδ0.trans (min_le_left _ _)
  have hδ2 : δ ≤ 1 / 2 := hδ0.trans (min_le_right _ _)
  obtain ⟨-, -, hv13⟩ := hC13 δ hδ hδ13' M hM
  obtain ⟨hEq, hBox, hDat, -, hEnv⟩ := hM
  obtain ⟨-, hbox⟩ := hBox
  obtain ⟨-, hχ₁abs, -, -, _, hLinv, -, -, hτEnd⟩ := hDat
  have hsub : Icc 1 M.tauEnd ⊆ Icc 0 M.tauEnd := Icc_subset_Icc zero_le_one le_rfl
  have hχ₁pos : 0 < M.chi1 := by
    have := (abs_le.1 hχ₁abs).1; linarith
  have hvV : ∀ s ∈ Icc 1 M.tauEnd, |M.v s| ≤ V := fun s hs ↦ by
    have h := (hv13 s hs).2.1
    have : K13 * δ ≤ K13 * δ13 := mul_le_mul_of_nonneg_left hδ13' hK13
    change |M.v s| ≤ max vBar (cLam - 1 / 2) + K13 * δ13
    linarith
  have hk : ∀ s ∈ Icc 1 M.tauEnd, |M.ksteer s| ≤ 13 := fun s hs ↦ by
    obtain ⟨-, hc2, -, -, -, -, hd4⟩ := hbox s (hsub hs)
    have hχ : M.chi1 / 2 ≤ M.chi s := by
      have := (hEnv s (hsub hs)).1
      rw [le_div_iff₀ hχ₁pos] at this
      linarith
    exact abs_ksteer_le hδ hδ2 hc2 hχ₁abs hχ hd4
  have hrate : ∀ s ∈ Ioo 1 M.tauEnd, |M.ksteer s * M.v s| ≤ 13 * V := fun s hs ↦ by
    rw [abs_mul]
    exact mul_le_mul (hk s (Ioo_subset_Icc_self hs)) (hvV s (Ioo_subset_Icc_self hs))
      (abs_nonneg _) (by norm_num)
  have hpc : ContinuousOn M.logP (Icc 1 M.tauEnd) := hEq.logP_cont.mono hsub
  have hpd : ∀ s ∈ Ioo 1 M.tauEnd, HasDerivAt M.logP (M.ksteer s * M.v s) s := fun s hs ↦
    hEq.eqM4 s ⟨zero_lt_one.trans hs.1, hs.2⟩
  have hup := le_linear_of_deriv_le hpc hpd (fun s hs ↦ (abs_le.1 (hrate s hs)).2) τ hτ
  have hlo := linear_le_of_le_deriv hpc hpd (fun s hs ↦ (abs_le.1 (hrate s hs)).1) τ hτ
  have hlen : τ - 1 ≤ δ := by
    have : M.tauEnd ≤ 1 + M.Lm⁻¹ := hτEnd
    linarith [hτ.2]
  have h13V : 13 * V * (τ - 1) ≤ 13 * V * δ := mul_le_mul_of_nonneg_left hlen (by positivity)
  rw [abs_le]
  constructor <;> linarith

end AffineCore.StageAnalysis
