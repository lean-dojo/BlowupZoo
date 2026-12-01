/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.ReducedAnalysis
import BoussinesqBlowup.ReducedSystem.Prufer

/-!
# Lemma 4.15 (C10)

We prove `ReducedKickVorticityMonoStatement`: every steer system with small model error has a
positive rate of `W` during the kick, so `W` is strictly increasing there.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace StageAnalysis

namespace ReducedKickVorticityMonoStatement

/-- For `δ ≤ 1/4`, the rate `c₂ gsteerDip / χ + d₂` of `W` is positive on the open kick interval. -/
private theorem rate_pos {pr : SteerProfiles} {cLam δ : ℝ} (hpr : ProfileConditions pr)
    (hδ0 : δ ≤ 1 / 4) {M : SteerSystem} (hM : M.ModelHyp pr cLam δ) :
    ∀ τ ∈ Ioo 1 M.tauEnd, 0 < M.c2 τ * M.gsteerDip pr τ / M.chi τ + M.d2 τ := by
  intro τ hτ
  obtain ⟨-, hBox, hData, -, hEnv⟩ := hM
  have hτ' : τ ∈ Icc 0 M.tauEnd := ⟨by linarith [hτ.1], hτ.2.le⟩
  obtain ⟨-, hc2, hc3, -, hd2, -, -⟩ := hBox.2 τ hτ'
  obtain ⟨-, hchi1, -, -, hL, -, hmu0, -, -⟩ := hData
  obtain ⟨henv1, henv2, -, -⟩ := hEnv τ hτ'
  have hc2' : 3 / 4 ≤ M.c2 τ := by
    have h := (abs_le.1 hc2).1
    linarith
  have hc3' : 0 ≤ M.c3 τ := by
    have h := (abs_le.1 hc3).1
    linarith
  have hchi1pos : 0 < M.chi1 := by
    have h := (abs_le.1 hchi1).1
    linarith
  have hchi1le : M.chi1 ≤ 5 / 4 := by
    have h := (abs_le.1 hchi1).2
    linarith
  have hchipos : 0 < M.chi τ := by
    have h : 1 / 2 * M.chi1 ≤ M.chi τ := (le_div_iff₀ hchi1pos).1 henv1
    linarith
  have hchile : M.chi τ ≤ 5 / 2 := by
    have h : M.chi τ ≤ 2 * M.chi1 := (div_le_iff₀ hchi1pos).1 henv2
    linarith
  have hg : 1 ≤ M.gsteerDip pr τ := by
    unfold SteerSystem.gsteerDip
    have h : 0 ≤ M.mu * M.c3 τ * M.Lm * M.chi1 * pr.eta2 (M.Lm * (τ - 1)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hmu0 hc3') hL.le) hchi1pos.le)
        (hpr.eta2_nonneg _)
    linarith
  have hnum : 3 / 4 ≤ M.c2 τ * M.gsteerDip pr τ := by nlinarith
  have hquot : 3 / 10 ≤ M.c2 τ * M.gsteerDip pr τ / M.chi τ := by
    rw [le_div_iff₀ hchipos]
    nlinarith
  have hd2' : -(1 / 4 : ℝ) ≤ M.d2 τ := by
    have h := (abs_le.1 hd2).1
    linarith
  linarith

end ReducedKickVorticityMonoStatement

open StageAnalysis.ReducedKickVorticityMonoStatement in
/-- Lemma 4.15 (C10): `W` is strictly increasing during the kick. -/
theorem ReducedKickVorticityMonoStatement.proof : ReducedKickVorticityMonoStatement := by
  intro pr cLam hpr
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro δ _ hδ0 M hM
  have hrate := rate_pos hpr hδ0 hM
  refine ⟨hrate, ?_⟩
  obtain ⟨hEq, -, -, -, -⟩ := hM
  exact BoussinesqBlowup.ReducedSystem.strictMonoOn_of_hasDerivAt_pos
      (hEq.W_cont.mono (Icc_subset_Icc_left zero_le_one))
    (fun τ hτ ↦ hEq.eqM2b τ hτ) hrate

end StageAnalysis
end AffineCore
