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
# The signs of the landing function in the reduced model

We prove `ReducedLandingSignsStatement` from parts (C6), (C7) and (C13): for `3/2 < v̄ < c_Λ`, a
steer system with small model error that runs to the landing has `v ≥ 1/2 - K δ > 0` at the landing
with no kick, and `v ≤ v̄ - c_Λ + K δ < 0` with the largest kick `μ = c_Λ`.
-/

public section

noncomputable section
open Set MeasureTheory

namespace AffineCore.StageAnalysis

namespace ReducedLandingSignsStatement

/-- The kick bump `η₂` has mass `1` on `[0, 1]`. -/
private theorem integral_eta2 {pr : SteerProfiles} (hpr : ProfileConditions pr) :
    ∫ y in (0 : ℝ)..1, pr.eta2 y = 1 := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset, hpr.eta2_integral]
  exact (subset_tsupport pr.eta2).trans (hpr.eta2_support.trans Ioo_subset_Ioc_self)

/-- The function `σ ↦ c ∫_0^{L(σ - 1)} η₂` has derivative `c L η₂(L(τ - 1))` at `τ`. -/
private theorem hasDerivAt_prim {pr : SteerProfiles} (hpr : ProfileConditions pr)
    (c L τ : ℝ) :
    HasDerivAt (fun σ ↦ c * ∫ y in (0 : ℝ)..(L * (σ - 1)), pr.eta2 y)
      (c * (pr.eta2 (L * (τ - 1)) * (L * 1))) τ := by
  have hE : HasDerivAt (fun u ↦ ∫ y in (0 : ℝ)..u, pr.eta2 y) (pr.eta2 (L * (τ - 1)))
      (L * (τ - 1)) :=
    (hpr.eta2_smooth.continuous.integral_hasStrictDerivAt 0 (L * (τ - 1))).hasDerivAt
  have hinner : HasDerivAt (fun σ : ℝ ↦ L * (σ - 1)) (L * 1) τ :=
    ((hasDerivAt_id τ).sub_const 1).const_mul L
  exact (hE.comp τ hinner).const_mul c

end ReducedLandingSignsStatement

open StageAnalysis.ReducedLandingSignsStatement Skeleton.StageAux.RecoverS in
/-- The end signs of the landing function in the reduced model. Derived from (C6), (C7) and
(C13). -/
theorem ReducedLandingSignsStatement.proof (hCsix : ReducedRampSlopeLowerStatement)
    (hCbar : ReducedRampSlopeUpperStatement) (hCdip : ReducedKickSlopeAntitoneStatement) :
    ReducedLandingSignsStatement := by
  intro pr cLam vBar hpr hvBar hvc
  obtain ⟨Ka, hKa, δa, hδa, Ha⟩ := hCsix pr cLam hpr
  obtain ⟨δb, hδb, Hb⟩ := hCbar pr cLam vBar hpr hvBar
  obtain ⟨Kb, hKb, δc, hδc, Hc⟩ :=
    hCdip pr cLam vBar (max vBar (cLam - 1 / 2) + 1) hpr hvBar (by linarith)
  refine ⟨Ka + Kb, by positivity, min (min δa δb) (min δc (1 / (8 * (Ka + Kb + 1)))),
    lt_min (lt_min hδa hδb) (lt_min hδc (by positivity)), ?_⟩
  intro δ hδ hδ₀ M hM hτ
  have hδa' : δ ≤ δa := hδ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδb' : δ ≤ δb := hδ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδc' : δ ≤ δc := hδ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδK : δ ≤ 1 / (8 * (Ka + Kb + 1)) :=
    hδ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have HaM := Ha δ hδ hδa' M hM
  have HbM := Hb δ hδ hδb' M hM
  have HcM := Hc δ hδ hδc' M hM
  obtain ⟨hEq, hCo, hDa, -, hEnv⟩ := hM
  obtain ⟨-, hbox⟩ := hCo
  obtain ⟨-, hχ₁, -, -, hL, -, -, -, -⟩ := hDa
  have hL' : 0 < M.Lm⁻¹ := inv_pos.2 hL
  have h1b : 1 ≤ M.steerEnd := by
    change 1 ≤ 1 + M.Lm⁻¹
    linarith
  have h1τ : (1 : ℝ) ∈ Icc 0 M.tauEnd := ⟨zero_le_one, by rw [hτ]; exact h1b⟩
  have hbτ : M.steerEnd ∈ Icc 1 M.tauEnd := ⟨h1b, by rw [hτ]⟩
  have hδ8K : δ * (8 * (Ka + Kb + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (Ka + Kb + 1))).1 hδK
  have hδ8 : δ ≤ 1 / 8 := by nlinarith
  constructor
  · intro hmu
    have hlow := (HcM.2.2 M.steerEnd hbτ).1
    rw [hmu, zero_mul, sub_zero] at hlow
    have hv1 := HaM.2 (by rw [hτ]; exact h1b)
    constructor
    · linarith
    · linarith
  · intro hmu
    have hv1 : M.v 1 ≤ vBar := HbM.2 1 h1τ le_rfl
    set G : ℝ → ℝ := fun σ ↦ cLam * ∫ y in (0 : ℝ)..(M.Lm * (σ - 1)), pr.eta2 y with hG
    have hGd : ∀ σ : ℝ, HasDerivAt G (cLam * (pr.eta2 (M.Lm * (σ - 1)) * (M.Lm * 1))) σ :=
      fun σ ↦ hasDerivAt_prim hpr cLam M.Lm σ
    have hGc : Continuous G := continuous_iff_continuousAt.2 fun σ ↦ (hGd σ).continuousAt
    have hΦc : ContinuousOn (fun σ ↦ M.v σ + G σ) (Icc 1 M.steerEnd) :=
      (hEq.v_cont.mono (by rw [hτ]; exact Icc_subset_Icc zero_le_one le_rfl)).add hGc.continuousOn
    have hΦd : ∀ σ ∈ Ioo 1 M.steerEnd, HasDerivAt (fun σ ↦ M.v σ + G σ)
        (M.fsteerDip pr σ - M.ksteer σ * M.v σ ^ 2 +
          cLam * (pr.eta2 (M.Lm * (σ - 1)) * (M.Lm * 1))) σ := by
      intro σ hσ
      exact (hEq.eqM3b σ (by rw [hτ]; exact hσ)).add (hGd σ)
    have hk : ∀ σ ∈ Ioo 1 M.steerEnd, 0 ≤ M.ksteer σ := by
      intro σ hσ
      have hσ' : σ ∈ Icc 0 M.tauEnd := ⟨zero_le_one.trans hσ.1.le, by rw [hτ]; exact hσ.2.le⟩
      obtain ⟨-, hc₂, -, -, -, -, hd₄⟩ := hbox σ hσ'
      obtain ⟨hlo, hhi, -, -⟩ := hEnv σ hσ'
      exact M.ksteer_nonneg hδ hδ8 hc₂ hd₄ hχ₁ hlo hhi
    have hΦ' : ∀ σ ∈ Ioo 1 M.steerEnd,
        M.fsteerDip pr σ - M.ksteer σ * M.v σ ^ 2 +
          cLam * (pr.eta2 (M.Lm * (σ - 1)) * (M.Lm * 1)) ≤ 0 := by
      intro σ hσ
      unfold SteerSystem.fsteerDip
      rw [hmu]
      have := mul_nonneg (hk σ hσ) (sq_nonneg (M.v σ))
      nlinarith
    have hcmp := le_linear_of_deriv_le hΦc hΦd hΦ' M.steerEnd ⟨h1b, le_rfl⟩
    have hG1 : G 1 = 0 := by simp [hG]
    have hGb : G M.steerEnd = cLam := by
      have : M.Lm * (M.steerEnd - 1) = 1 := by
        change M.Lm * (1 + M.Lm⁻¹ - 1) = 1
        rw [add_sub_cancel_left, mul_inv_cancel₀ hL.ne']
      simp only [hG, this, integral_eta2 hpr, mul_one]
    rw [hG1, hGb, zero_mul, add_zero] at hcmp
    have hKδ0 : 0 ≤ (Ka + Kb) * δ := by positivity
    constructor
    · linarith
    · linarith

end AffineCore.StageAnalysis

end
