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
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Lemma 4.15 (C7)

We prove `ReducedRampSlopeUpperStatement` from part (C5): for `v̄ > 3/2` every steer system with
small model error has `f - ksteer v̄^2 < 0` and `v ≤ v̄` in the first unit of clock.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace StageAnalysis

open Skeleton.StageAux in
/-- Lemma 4.15 (C7): `v ≤ v̄` in the first unit of clock. Derived from (C5). -/
theorem ReducedRampSlopeUpperStatement.proof (h5 : ReducedSteerCoeffBoundsStatement) :
    ReducedRampSlopeUpperStatement := by
  intro pr cLam vBar hpr hv
  obtain ⟨K₅, hK₅, δ₅, hδ₅, h5'⟩ := h5 pr cLam hpr
  have hg : 0 < 4 / 9 * vBar ^ 2 - 1 := by nlinarith [hv, sq_nonneg (vBar - 3 / 2)]
  have hden : 0 < 2 * (3 + K₅ * (4 / 9 * vBar ^ 2)) := by positivity
  refine ⟨min δ₅ (min (1 / 4) ((4 / 9 * vBar ^ 2 - 1) / (2 * (3 + K₅ * (4 / 9 * vBar ^ 2))))),
    lt_min hδ₅ (lt_min (by norm_num) (div_pos hg hden)), ?_⟩
  intro δ hδ hδ0 M hM
  have hδ₅' : δ ≤ δ₅ := hδ0.trans (min_le_left _ _)
  have hδ4 : δ ≤ 1 / 4 := (hδ0.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδg : δ ≤ (4 / 9 * vBar ^ 2 - 1) / (2 * (3 + K₅ * (4 / 9 * vBar ^ 2))) :=
    (hδ0.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδg' : δ * (2 * (3 + K₅ * (4 / 9 * vBar ^ 2))) ≤ 4 / 9 * vBar ^ 2 - 1 :=
    (le_div_iff₀ hden).1 hδg
  have hk := (h5' δ hδ hδ₅' M hM).1
  obtain ⟨hEq, ⟨hc4, _⟩, ⟨_, hchi1, _, hv0, _, _, _, _, _⟩, _, _⟩ := hM
  have hχ₁ : 1 - δ ≤ M.chi1 := by linarith [(abs_le.1 hchi1).1]
  have hχ₁pos : 0 < M.chi1 := by linarith
  have hδδ : δ * δ ≤ δ * (1 / 4) := mul_le_mul_of_nonneg_left hδ4 hδ.le
  have hK₅δ : K₅ * δ ≤ 1 / 2 := by nlinarith
  have hbar : 1 + 3 * δ < (1 - K₅ * δ) * (4 / 9) * vBar ^ 2 := by nlinarith
  have hsrc : ∀ x : ℝ, M.c4 * (1 - pr.eta x) / M.chi1 ≤ 1 + 3 * δ := by
    intro x
    have hη := StageAnalysis.ReducedRampVorticityUpperStatement.eta_mem hpr x
    have hc := abs_le.1 hc4
    rw [div_le_iff₀ hχ₁pos]
    have h1 : M.c4 * (1 - pr.eta x) ≤ 1 + δ := by nlinarith [hη.1, hη.2, hc.1, hc.2]
    nlinarith
  have hklo : ∀ x ∈ Icc 0 M.tauEnd, x ≤ 1 → (1 - K₅ * δ) * (4 / 9) ≤ M.ksteer x := by
    intro x hx hx1
    have h := (hk x hx hx1).2
    have hsq : (1 + x ^ 2 / 2) ^ 2 ≤ 9 / 4 := by cega
    have h' : (1 - K₅ * δ) / (9 / 4) ≤ (1 - K₅ * δ) / (1 + x ^ 2 / 2) ^ 2 :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hsq
    rw [div_eq_mul_inv, show ((9 : ℝ) / 4)⁻¹ = 4 / 9 by norm_num] at h'
    exact h'.trans h
  have hvsq : 0 ≤ vBar ^ 2 := sq_nonneg _
  refine ⟨fun τ hτ hτ1 ↦ ?_, fun τ hτ hτ1 ↦ ?_⟩
  · have h1 := hsrc τ
    have h2 := mul_le_mul_of_nonneg_right (hklo τ hτ hτ1) hvsq
    linarith
  · have hsub : Icc 0 (min 1 M.tauEnd) ⊆ Icc 0 M.tauEnd := Icc_subset_Icc le_rfl (min_le_right _ _)
    have hsubo : Ioo 0 (min 1 M.tauEnd) ⊆ Icc 0 M.tauEnd :=
      fun x hx ↦ ⟨hx.1.le, ((lt_min_iff.1 hx.2).2).le⟩
    have hv0' : M.v 0 ≤ vBar := by linarith [(abs_le.1 hv0).2]
    exact RecoverS.v_upper_barrier (v := M.v)
      (v' := fun x ↦ M.fsteerFirst pr x - M.ksteer x * M.v x ^ 2) (k := M.ksteer)
      (src := M.fsteerFirst pr) (a := 0) (b := min 1 M.tauEnd) (β := vBar) (S := 1 + 3 * δ)
      (klo := (1 - K₅ * δ) * (4 / 9))
      (hEq.v_cont.mono hsub) (fun x hx ↦ hEq.eqM3a x hx) (fun x _ ↦ rfl) (fun x _ ↦ hsrc x)
      (by nlinarith) (fun x hx ↦ hklo x (hsubo hx) ((lt_min_iff.1 hx.2).1).le) (by linarith) hbar
      hv0' τ ⟨hτ.1, le_min hτ1 hτ.2⟩

end StageAnalysis
end AffineCore
