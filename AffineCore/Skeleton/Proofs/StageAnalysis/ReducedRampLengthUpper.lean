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
# Lemma 4.15 (C4)

We prove `ReducedRampLengthUpperStatement` from part (C3): every steer system with small model error
has `χ/χ₁ ≤ (1 + K δ)(1 + τ^2/2)` and `χ/χ₁ ≤ 3/2 + K δ` in the first unit of clock.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace StageAnalysis

open Skeleton.StageAux in
/-- Lemma 4.15 (C4): the upper bounds on `χ/χ₁` in the first unit of clock. Derived from (C3). -/
theorem ReducedRampLengthUpperStatement.proof (h3 : ReducedRampVorticityUpperStatement) :
    ReducedRampLengthUpperStatement := by
  intro pr cLam hpr
  obtain ⟨K₃, hK₃, δ₃, hδ₃, h3'⟩ := h3 pr cLam hpr
  refine ⟨6 * K₃ + 9, by positivity, min δ₃ (1 / 4), lt_min hδ₃ (by norm_num), ?_⟩
  intro δ hδ hδ0 M hM τ hτ hτ1
  have hδ₃' : δ ≤ δ₃ := hδ0.trans (min_le_left _ _)
  have hδ4 : δ ≤ 1 / 4 := hδ0.trans (min_le_right _ _)
  have hW := h3' δ hδ hδ₃' M hM
  obtain ⟨hEq, ⟨_, hbox⟩, ⟨hchi0, hchi1, _, _, _, _, _, _, _⟩, _, _⟩ := hM
  have hχ₁ : 1 - δ ≤ M.chi1 := by linarith [(abs_le.1 hchi1).1]
  have hχ₁' : M.chi1 ≤ 1 + δ := by linarith [(abs_le.1 hchi1).2]
  have hχ₁pos : 0 < M.chi1 := by linarith
  have hsub : Icc 0 (min 1 M.tauEnd) ⊆ Icc 0 M.tauEnd := Icc_subset_Icc le_rfl (min_le_right _ _)
  have hsubo : Ioo 0 (min 1 M.tauEnd) ⊆ Icc 0 M.tauEnd :=
    fun x hx ↦ ⟨hx.1.le, ((lt_min_iff.1 hx.2).2).le⟩
  have key := RecoverS.chi_upper_ramp (χ := M.chi) (χ' := fun x ↦ M.c1 x * M.W x + M.d1 x)
    (W := M.W) (c₁ := M.c1) (d₁ := M.d1) (a := 0) (b := min 1 M.tauEnd) (C₁ := 1 + δ) (δ₁ := δ)
    (w₀ := K₃ * δ) (A := 1 + K₃ * δ)
    (hEq.chi_cont.mono hsub) (fun x hx ↦ hEq.eqM1 x ⟨hx.1, (lt_min_iff.1 hx.2).2⟩) (fun x _ ↦ rfl)
    (fun x hx ↦ by
      have h := abs_le.1 (hbox x (hsubo hx)).1
      exact ⟨by linarith [h.1], by linarith [h.2]⟩)
    (fun x hx ↦ (hbox x (hsubo hx)).2.2.2.1) (by positivity) (by positivity)
    (fun x hx ↦ by grind)
    τ ⟨hτ.1, le_min hτ1 hτ.2⟩
  rw [hchi0, sub_zero] at key
  have hKδ : 0 ≤ K₃ * δ := by positivity
  have hδδ : δ * δ ≤ δ * (1 / 4) := mul_le_mul_of_nonneg_left hδ4 hδ.le
  have hMq : (1 + δ) * (1 + K₃ * δ) ≤ 1 + (5 / 4 * K₃ + 1) * δ := by nlinarith
  have hX : 1 + (3 * K₃ + 7 / 2) * δ ≤ M.chi1 * (1 + (4 * K₃ + 6) * δ) := by nlinarith
  have hq := RecoverS.quadratic_under_model (χ₁ := M.chi1) (B := (1 + δ) * (K₃ * δ) + δ)
    (M := (1 + δ) * (1 + K₃ * δ)) (X := M.chi1 * (1 + (4 * K₃ + 6) * δ)) (τ := τ) (by positivity)
    (by nlinarith) (by nlinarith)
  have hτ0 : 0 ≤ τ := hτ.1
  have h1 : M.chi τ / M.chi1 ≤ (1 + (4 * K₃ + 6) * δ) * (1 + τ ^ 2 / 2) := by
    rw [div_le_iff₀ hχ₁pos]
    calc M.chi τ ≤ M.chi1 + ((1 + δ) * (K₃ * δ) + δ) * τ + (1 + δ) * (1 + K₃ * δ) * τ ^ 2 / 2 := key
      _ ≤ M.chi1 * (1 + (4 * K₃ + 6) * δ) * (1 + τ ^ 2 / 2) := hq
      _ = (1 + (4 * K₃ + 6) * δ) * (1 + τ ^ 2 / 2) * M.chi1 := by ring
  have hsq : τ ^ 2 ≤ 1 := by nlinarith
  constructor
  · calc M.chi τ / M.chi1 ≤ (1 + (4 * K₃ + 6) * δ) * (1 + τ ^ 2 / 2) := h1
      _ ≤ (1 + (6 * K₃ + 9) * δ) * (1 + τ ^ 2 / 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith
  · calc M.chi τ / M.chi1 ≤ (1 + (4 * K₃ + 6) * δ) * (1 + τ ^ 2 / 2) := h1
      _ ≤ (1 + (4 * K₃ + 6) * δ) * (3 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = 3 / 2 + (6 * K₃ + 9) * δ := by ring

end StageAnalysis
end AffineCore
