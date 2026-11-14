/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Tower.BaseRun.Drive.Estimates

/-!
# The slot box of the base stage

Proves that on the base stage the realised dressing errors lie in the Big box bounds
(`base_slotbox`), using the coordinate formulas `base_slotbox_aux_coords`. The drive estimates
`BaseDrive` (`base_drive`) are in `BoussinesqBlowup.Tower.BaseRun.Drive.Estimates`.
-/

public section

noncomputable section
open Real Set MeasureTheory Metric
open scoped ContDiff Topology
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- On the base stage the realised dressing errors lie in the Big box bounds. -/
theorem base_slotbox {κ : ℝ} {Pr : Profiles} (T₀ T : TowerData κ Pr) (hB₀ : T₀.BaseOK)
    (hb : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀.base =
      baseParamsOf κ hκ hκ' L (by linarith))
    (c : ControlMember flatScheme) (hrun : T₀.IsStageRun flatScheme T 0 c (1 / 80))
    (hB : T.BaseOK) :
    ∀ s ∈ Icc 0 (T.slow 0 (T.t 1)), |T.realEps1 0 s| ≤ 0.0015 ∧ |T.realEps2 0 s| ≤ 0.0015 ∧
      |T.realEps3 0 s| ≤ 0.0015 ∧ |T.realLam 0 s| ≤ 3.2e-4 ∧ |T.realEta 0 s| ≤ 1e-10 := by
  obtain ⟨hκ, -, -, -, -⟩ := hb
  have ht₀ : T₀.t 0 = 0 := hB₀.t_zero
  have ht0 : T.t 0 = 0 := hB.t_zero
  have htIn : T.tIn 1 = 0 := by change T.t 0 = 0; exact ht0
  have hms : 0 < T.manStart 1 ∧ T.manStart 1 < T.t 1 := by
    have h := hrun.tD_gt; rw [ht₀] at h; exact h
  have ht1 : 0 < T.t 1 := hms.1.trans hms.2
  have hpr : IsPartialRun T₀ T 0 c (1 / 80) (T.t 1) :=
    isPartialRun_of_isStageRun T₀ T 0 c (1 / 80) hrun (by rw [ht₀]) (T.t 1)
      ⟨by rw [ht₀]; exact ht1.le, le_rfl⟩
  have hlevel := base_drive_level T₀ T c (1 / 80) (T.t 1) hpr hB
  rw [ht₀] at hlevel
  have hwin := (base_drive_window T₀ T c (1 / 80) (T.t 1) hpr hB).1
  rw [ht₀] at hwin
  obtain ⟨hin, hP, hJ, hS, hf⟩ := base_slotbox_aux_coords
  have hκA : κ * T.base.A0 = 1e5 := hB.normalisation
  have hA0pos : 0 < T.base.A0 := lt_of_lt_of_le one_pos T.base.A0_ge
  obtain ⟨hψ₀', -, -, -, -, -⟩ := base_drive_aux_scalars T hB
  have hψpos : 0 < T.psi0 1 := by rw [hψ₀']; positivity
  have hAg0 : ∀ t, T.Agrad 0 t = T.base.A0 := chain_drive_man_budget_aux_Agrad0 T
  set σ₀ := Real.sqrt (κ * T.base.A0) with hσ₀
  have hσpos : 0 < σ₀ := Real.sqrt_pos.2 (by rw [hκA]; norm_num)
  have hϖ : T.varpiS 0 = T.psi0 1 * σ₀ := by unfold TowerData.varpiS; rw [hAg0]
  have hϖpos : 0 < T.varpiS 0 := by rw [hϖ]; exact mul_pos hψpos hσpos
  have hA4 : T.Aflat4 1 = T.base.A0 := by
    unfold TowerData.Aflat4 TowerData.Glt
    rw [htIn, (base_reduced_aux_site T hB 0 0 le_rfl le_rfl).2.2.1, norm_neg, norm_smul,
      Real.norm_of_nonneg hA0pos.le,
        BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2,
        mul_one]
  intro s hs
  set u := T.ofSlow 0 s with hu
  have hums : T.manStart 1 ≤ u := by
    rw [hu]; unfold TowerData.ofSlow; have : 0 ≤ s / T.varpiS 0 :=
      div_nonneg hs.1 hϖpos.le; linarith
  have hut : u ≤ T.t 1 := by
    rw [hu]; unfold TowerData.ofSlow
    have h2 := hs.2; unfold TowerData.slow at h2
    have hϖ' : T.psi0 (0 + 1) * Real.sqrt (κ * T.Agrad 0 (T.manStart (0 + 1))) = T.varpiS 0 := rfl
    rw [hϖ'] at h2
    have : s / T.varpiS 0 ≤ T.t 1 - T.manStart 1 := by
      rw [div_le_iff₀ hϖpos]; linarith [mul_comm (T.varpiS 0) (T.t 1 - T.manStart (0 + 1))]
    linarith
  have hu0 : 0 ≤ u := hms.1.le.trans hums
  obtain ⟨hxi0, hn0, hG, -⟩ := base_reduced_aux_site T hB u u hu0 le_rfl
  have hlev : inner ℝ (perp (T.xiN 1 u)) (frameE2 (T.ψ u)) = 1 := by
    rw [← hxi0]; exact hlevel u ⟨hu0, hut⟩
  have hkhat : inner ℝ (perp (T.xiN 1 u)) ((‖T.xiN 0 u‖)⁻¹ • T.xiN 0 u) = 1 := by
    rw [hn0, inv_one, one_smul, hxi0]; exact hlev
  have hkhat_ms : inner ℝ (perp (T.xiN 1 (T.manStart 1)))
      ((‖T.xiN 0 (T.manStart 1)‖)⁻¹ • T.xiN 0 (T.manStart 1)) = 1 := by
    obtain ⟨hx, hn, -, -⟩ := base_reduced_aux_site T hB (T.manStart 1) (T.manStart 1)
        hms.1.le le_rfl
    rw [hn, inv_one, one_smul, hx, ← hx]; rw [hx]; rw [← hx]; exact hlevel (T.manStart 1)
        ⟨hms.1.le, hms.2.le⟩
  have hlam : T.levelScale 0 = 1 := by
    unfold TowerData.levelScale
    rw [show (0 : ℕ) + 1 = 1 from rfl, hkhat_ms, mul_one, hAg0, hA4]; exact div_self hσpos.ne'
  have hε1 : T.realEps1 0 s = 0 := by
    unfold TowerData.realEps1; rw [hAg0, hAg0, div_self hA0pos.ne', sub_self]
  have hε3 : T.realEps3 0 s = 0 := by
    unfold TowerData.realEps3
    rw [show (0 : ℕ) + 1 = 1 from rfl, ← hu, hlam, hA4, hkhat, hϖ]; field_simp; ring
  have hC : T.childC 0 u = T.psi0 1 * inner ℝ (T.xiN 1 u) (frameE2 (T.ψ u)) := by
    unfold TowerData.childC; rw [show (0 : ℕ) + 1 = 1 from rfl, hkhat, div_one, hn0,
        inv_one, one_smul, hxi0]
  obtain ⟨-, -, hnsq, -⟩ :=
    base_reduced_aux_coords (T.xiN 1 u) (T.ψ u) (T.psi0 1) (T.childC 0 u) hψpos.ne' hlev hC
  have hε2 : T.realEps2 0 s = 0 := by
    unfold TowerData.realEps2 feedDen
    rw [show (0 : ℕ) + 1 = 1 from rfl, ← hu, hlam, hA4, hϖ]
    unfold TowerData.Glt; rw [hG, inner_neg_right, real_inner_smul_right, hlev, hnsq]
    field_simp
    ring
  have hD1 : T.Dlt 1 u = (deriv T.ψ u) • Jop +
      (T.Om0 u) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T.ψ u)))
        (perp (frameE2 (T.ψ u))) := by
    unfold TowerData.Dlt; exact base_drive_level_aux_D T hB u u hu0 le_rfl
  have hD0 : T.Dlt 0 u = (deriv T.ψ u) • Jop := base_drive_Strue_zero_aux_Dlt T u
  have hff : inner ℝ (frameE2 (T.ψ u)) (frameE2 (T.ψ u)) = 1 := by
    rw [real_inner_self_eq_norm_sq,
        BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2];
        norm_num
  have hfp : inner ℝ (frameE2 (T.ψ u)) (perp (frameE2 (T.ψ u))) = 0 := by cas
  have hfJ : ∀ v : R2, inner ℝ v (Jop v) = 0 := fun v ↦ by rw [hin, (hJ _).1, (hJ _).2]; ring
  have hSf : (ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T.ψ u))) (perp (frameE2 (T.ψ u))))
      (frameE2 (T.ψ u)) =
      perp (frameE2 (T.ψ u)) := by rw [hS, hff, one_smul]
  have hSp : (ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T.ψ u))) (perp (frameE2 (T.ψ u))))
      (perp (frameE2 (T.ψ u))) = 0 := by rw [hS, hfp, zero_smul]
  have hΛ : T.realLam 0 s = 0 := by
    unfold TowerData.realLam
    rw [show (0 : ℕ) + 1 = 1 from rfl, ← hu, hD1, hD0, add_sub_cancel_left, hxi0]
    simp only [smul_apply, hSf, hSp, real_inner_smul_right, hfp, hfJ, smul_zero, inner_zero_right,
      mul_zero, sub_self, add_zero, neg_zero, zero_div]
  have hlevc : (T.xiN 1 u) 0 * Real.cos (T.ψ u) + (T.xiN 1 u) 1 * Real.sin (T.ψ u) = 1 := by
    have h := hlev; rw [hin, (hP _).1, (hP _).2, (hf _).1, (hf _).2] at h; linarith
  have hraw : T.realRaw 0 s = T.Om0 u := by
    unfold TowerData.realRaw
    rw [show (0 : ℕ) + 1 = 1 from rfl, ← hu, hD1, hD0, hxi0, hlev]
    simp only [add_apply, smul_apply, hSf, hSp, smul_zero, add_zero,
      hin, hP, hJ, hf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (T.Om0 u) * hlevc
  have hΩms : T.Om0 (T.manStart 1) = 0 := by
    unfold TowerData.Om0
    have : ∫ τ in (0 : ℝ)..T.manStart 1, Real.sin (T.ψ τ) =
        ∫ _ in (0 : ℝ)..T.manStart 1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro τ hτ; rw [uIcc_of_le hms.1.le] at hτ
      change Real.sin (T.ψ τ) = 0
      rw [(hwin τ ⟨hτ.1, le_min (hτ.2.trans hms.2.le) hτ.2⟩).1, Real.sin_zero]
    rw [this, intervalIntegral.integral_zero, mul_zero]
  have hη : T.realEta 0 s = 0 := by
    unfold TowerData.realEta
    rw [hΛ, zero_mul, sub_zero, hraw, show (0 : ℕ) + 1 = 1 from rfl, ← hu]
    unfold TowerData.Omega; simp only [ite_true]
    rw [hΩms, sub_zero, hAg0, ← hσ₀]
    unfold TowerData.varpiS; rw [hAg0, ← hσ₀]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hε1, abs_zero]; norm_num
  · rw [hε2, abs_zero]; norm_num
  · rw [hε3, abs_zero]; norm_num
  · rw [hΛ, abs_zero]; norm_num
  · rw [hη, abs_zero]; norm_num

end Tower
end BoussinesqBlowup
