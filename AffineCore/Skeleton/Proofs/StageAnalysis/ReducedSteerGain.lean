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
import AffineCore.Design.Proofs.DesignParams.CompatibleInhabited

/-!
# The gain of the steer in the reduced model

We prove `ReducedSteerGainStatement` from parts (C5) to (C8) and (C14): for `v̄ > 3/2`, a steer
system with small model error has `log P - log P(0)` in `[-K δ, v̄ + K δ]` on the whole clock
interval and at least `I₀ - K δ` from clock `1` on.
-/

public section

namespace AffineCore.StageAnalysis

namespace ReducedSteerGainStatement

open Set

/-- A continuous function with derivative in `[0, B]` on `(0, τ)` increases by between `0` and
`B τ`. -/
private theorem increment {p p' : ℝ → ℝ} {τ B : ℝ} (hτ : 0 ≤ τ)
    (hpc : ContinuousOn p (Icc 0 τ)) (hp : ∀ s ∈ Ioo 0 τ, HasDerivAt p (p' s) s)
    (hlo : ∀ s ∈ Ioo 0 τ, 0 ≤ p' s) (hhi : ∀ s ∈ Ioo 0 τ, p' s ≤ B) :
    0 ≤ p τ - p 0 ∧ p τ - p 0 ≤ B * τ := by
  have h1 := Skeleton.StageAux.RecoverS.linear_le_of_le_deriv hpc hp hlo τ ⟨hτ, le_rfl⟩
  have h2 := Skeleton.StageAux.RecoverS.le_linear_of_deriv_le hpc hp hhi τ ⟨hτ, le_rfl⟩
  constructor <;> linarith

end ReducedSteerGainStatement

open Set in
/-- The gain window of the steer in the reduced model. Derived from (C5), (C6), (C7), (C8) and
(C14). -/
theorem ReducedSteerGainStatement.proof (h5 : ReducedSteerCoeffBoundsStatement)
    (h6 : ReducedRampSlopeLowerStatement) (h7 : ReducedRampSlopeUpperStatement)
    (h8 : ReducedRampGainStatement) (h14 : ReducedKickGainStatement) :
      ReducedSteerGainStatement := by
  intro pr cLam vBar hpr hv
  obtain ⟨K5, hK5, δ5, hδ5, H5⟩ := h5 pr cLam hpr
  obtain ⟨K6, -, δ6, hδ6, H6⟩ := h6 pr cLam hpr
  obtain ⟨δ7, hδ7, H7⟩ := h7 pr cLam vBar hpr hv
  obtain ⟨K8, hK8, δ8, hδ8, H8⟩ := h8 pr cLam vBar hpr hv
  obtain ⟨K14, hK14, δ14, hδ14, H14⟩ := h14 pr cLam vBar hpr hv
  have hI0 : 0 ≤ I0 := AffineCore.DesignParams.CompatibleInhabited.I0_nonneg
  refine ⟨K5 * vBar + K8 * vBar + K8 * I0 + K14, by positivity,
    min (min (min δ5 δ6) (min δ7 δ8)) (min δ14 (1 / (K5 + 1))), ?_, ?_⟩
  · refine lt_min (lt_min (lt_min hδ5 hδ6) (lt_min hδ7 hδ8)) (lt_min hδ14 ?_)
    positivity
  intro δ hδ hδle M hM
  have hδ5' : δ ≤ δ5 :=
    hδle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ6' : δ ≤ δ6 :=
    hδle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ7' : δ ≤ δ7 :=
    hδle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ8' : δ ≤ δ8 :=
    hδle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ14' : δ ≤ δ14 := hδle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδK : δ ≤ 1 / (K5 + 1) := hδle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hK5δ : K5 * δ ≤ 1 := by
    have h1 : K5 * δ ≤ K5 * (1 / (K5 + 1)) := mul_le_mul_of_nonneg_left hδK hK5
    have h2 : K5 * (1 / (K5 + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    exact h1.trans h2
  have H5M := H5 δ hδ hδ5' M hM
  have H6M := H6 δ hδ hδ6' M hM
  have H7M := H7 δ hδ hδ7' M hM
  have H14M := H14 δ hδ hδ14' M hM
  have hRE : M.ReducedEqs pr := hM.1
  have hfirst : ∀ τ ∈ Icc 0 M.tauEnd, τ ≤ 1 →
      0 ≤ M.logP τ - M.logP 0 ∧ M.logP τ - M.logP 0 ≤ (1 + K5 * δ) * vBar * τ := by
    intro τ hτ hτ1
    have hsub : Ioo 0 τ ⊆ Ioo 0 M.tauEnd := fun s hs ↦ ⟨hs.1, hs.2.trans_le hτ.2⟩
    have hmem : ∀ s ∈ Ioo 0 τ, s ∈ Icc 0 M.tauEnd ∧ s ≤ 1 := fun s hs ↦
      ⟨⟨hs.1.le, hs.2.le.trans hτ.2⟩, hs.2.le.trans hτ1⟩
    refine StageAnalysis.ReducedSteerGainStatement.increment hτ.1
      (hRE.logP_cont.mono (Icc_subset_Icc le_rfl hτ.2)) (fun s hs ↦ hRE.eqM4 s (hsub hs)) ?_ ?_
    · intro s hs
      obtain ⟨hs', hs1⟩ := hmem s hs
      have hk : 0 ≤ M.ksteer s := by
        refine le_trans ?_ ((H5M.1 s hs' hs1).2)
        exact div_nonneg (by linarith) (by positivity)
      exact mul_nonneg hk (H6M.1 s hs' hs1).1.le
    · intro s hs
      obtain ⟨hs', hs1⟩ := hmem s hs
      have hk1 : M.ksteer s ≤ 1 + K5 * δ := (H5M.1 s hs' hs1).1
      exact mul_le_mul hk1 (H7M.2 s hs' hs1) (H6M.1 s hs' hs1).1.le (by positivity)
  have hdip : ∀ τ ∈ Icc 1 M.tauEnd,
      I0 - (K8 * I0 + K14) * δ ≤ M.logP τ - M.logP 0 ∧
        M.logP τ - M.logP 0 ≤ vBar + (K8 * vBar + K14) * δ := by
    intro τ hτ
    have h1τ : 1 ≤ M.tauEnd := hτ.1.trans hτ.2
    obtain ⟨h8lo, h8hi⟩ := H8 δ hδ hδ8' M hM h1τ
    have h14τ := abs_le.1 (H14M τ hτ)
    constructor
    · linarith [h14τ.1, h8lo]
    · linarith [h14τ.2, h8hi]
  have p1 : 0 ≤ K5 * vBar * δ := by positivity
  have p2 : 0 ≤ K8 * vBar * δ := by positivity
  have p3 : 0 ≤ K8 * I0 * δ := by positivity
  have p4 : 0 ≤ K14 * δ := by positivity
  refine ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · rcases le_or_gt τ 1 with hτ1 | hτ1
    · obtain ⟨hlo, hhi⟩ := hfirst τ hτ hτ1
      have hτle : (1 + K5 * δ) * vBar * τ ≤ (1 + K5 * δ) * vBar * 1 :=
        mul_le_mul_of_nonneg_left hτ1 (by positivity)
      constructor
      · linarith
      · linarith
    · obtain ⟨hlo, hhi⟩ := hdip τ ⟨hτ1.le, hτ.2⟩
      constructor
      · linarith
      · linarith
  · obtain ⟨hlo, -⟩ := hdip τ hτ
    linarith

end AffineCore.StageAnalysis
