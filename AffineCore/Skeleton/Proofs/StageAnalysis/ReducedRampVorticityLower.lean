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
# Lemma 4.15 (C1)

We prove `ReducedRampVorticityLowerStatement`: every steer system that satisfies `ModelHyp` with a
small error `δ` keeps the normalised vorticity `W` of the layer below at least `-K δ` in the first
unit of clock.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace StageAnalysis

open Skeleton.StageAux in
/-- Lemma 4.15 (C1): `W ≥ -K δ` on the first unit of clock for every steer system with small model
error. -/
theorem ReducedRampVorticityLowerStatement.proof : ReducedRampVorticityLowerStatement := by
  intro pr cLam hpr
  refine ⟨5, by norm_num, 1 / 34, by norm_num, ?_⟩
  intro δ hδ hδ0 M hM τ hτ hτ1
  obtain ⟨hEq, ⟨_, hbox⟩, ⟨_, hchi1, hW0, _, _, _, _, _, _⟩, _, hEnv⟩ := hM
  have hχ₁ : 1 - δ ≤ M.chi1 := by linarith [(abs_le.1 hchi1).1]
  have hχ₁pos : 0 < M.chi1 := by linarith
  have hsub : Icc 0 (min 1 M.tauEnd) ⊆ Icc 0 M.tauEnd := Icc_subset_Icc le_rfl (min_le_right _ _)
  have hsubo : Ioo 0 (min 1 M.tauEnd) ⊆ Icc 0 M.tauEnd :=
    fun x hx ↦ ⟨hx.1.le, ((lt_min_iff.1 hx.2).2).le⟩
  have key := RecoverS.W_lower_ramp (W := M.W)
    (W' := fun x ↦ M.c2 x * M.gsteerFirst pr x / M.chi x + M.d2 x) (χ := M.chi) (c₂ := M.c2)
    (d₂ := M.d2) (d₃ := M.d3) (η := pr.eta) (a := 0) (b := min 1 M.tauEnd) (C₂ := 1 + δ) (δ₂ := δ)
    (δ₃ := δ) (χlo := M.chi1 / 2)
    (hEq.W_cont.mono hsub) (fun x hx ↦ hEq.eqM2a x hx) (fun x _ ↦ rfl)
    (fun x _ ↦ StageAnalysis.ReducedRampVorticityUpperStatement.eta_mem hpr x) (fun x hx ↦
      (hbox x (hsubo hx)).2.2.2.2.2.1)
    (fun x hx ↦ by
      have h := abs_le.1 (hbox x (hsubo hx)).2.1
      exact ⟨by linarith [h.1], by linarith [h.2]⟩)
    (fun x hx ↦ (hbox x (hsubo hx)).2.2.2.2.1) (by positivity)
    (fun x hx ↦ by
      have h := (hEnv x (hsubo hx)).1
      rw [le_div_iff₀ hχ₁pos] at h
      linarith)
    τ ⟨hτ.1, le_min hτ1 hτ.2⟩
  have hW0' : -δ ≤ M.W 0 := (abs_le.1 hW0).1
  have hr : (1 + δ) * δ / (M.chi1 / 2) ≤ 3 * δ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hrate : 0 ≤ (1 + δ) * δ / (M.chi1 / 2) + δ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hτ1 hrate, key]

end StageAnalysis
end AffineCore
