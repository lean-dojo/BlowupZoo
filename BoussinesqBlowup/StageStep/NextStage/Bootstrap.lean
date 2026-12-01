/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.MemberRuns
import BoussinesqBlowup.Kit.Bootstrap
import BoussinesqBlowup.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.StageStep.NextStage.LeverBudget
import BoussinesqBlowup.StageStep.NextStage.ManoeuvreBudget.AngleFan
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.StageStep.NextStage.ChainStep
import BoussinesqBlowup.StageStep.NextStage.ChildLayer
public import BoussinesqBlowup.StageStep.NextStage.DressedDrive.Bounds
import CAS.CEGA

/-!
# The bootstrap over a stage

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `theoremH_bootstrap_aux_induction`: Continuity induction on `[a, b]`: a property that holds at `t`
  whenever it holds on `[a, t)`, and extends a little past every `t` up to which it holds, holds on
  the whole interval.
* `theoremH_bootstrap_aux_exp_small`: `e^(5e-7) · 3.7 + 0.09 ≤ 3.8`.
* `theoremH_bootstrap_aux_slow_le`: A bound on the slow clock before `t` passes to `t`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- Continuity induction on `[a, b]`: a property that holds at `t` whenever it holds on `[a, t)`,
and extends a little past every `t` up to which it holds, holds on the whole interval. -/
theorem theoremH_bootstrap_aux_induction (a b : ℝ) (P : ℝ → Prop)
    (hleft : ∀ t ∈ Icc a b, (∀ s ∈ Ico a t, P s) → P t)
    (hopen : ∀ t ∈ Ico a b, (∀ s ∈ Icc a t, P s) → ∃ ε > 0, ∀ s ∈ Ico t (t + ε), s ≤ b → P s) :
    ∀ t ∈ Icc a b, P t := by
  by_cases hab : a ≤ b
  swap
  · intro t ht; exact absurd (ht.1.trans ht.2) hab
  have h0 : P a := hleft a ⟨le_rfl, hab⟩ (fun s hs ↦ absurd hs.2 (not_lt.mpr hs.1))
  refine Kit.continuity_induction a b hab P h0 ?_ hopen
  rw [← closure_subset_iff_isClosed]
  intro t ht
  rw [Metric.mem_closure_iff] at ht
  have htab : t ∈ Icc a b := by
    have hsub : {t ∈ Icc a b | ∀ s ∈ Icc a t, P s} ⊆ Icc a b := fun u hu ↦ hu.1
    refine isClosed_Icc.closure_subset_iff.mpr hsub ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨u, hu, hd⟩ := ht ε hε
    exact ⟨u, hu, hd⟩
  refine ⟨htab, ?_⟩
  have hlt : ∀ s ∈ Ico a t, P s := by
    intro s hs
    obtain ⟨u, ⟨hub, hu⟩, hd⟩ := ht (t - s) (by linarith [hs.2])
    have : s < u := by
      rw [Real.dist_eq] at hd
      have := abs_lt.mp hd
      linarith [this.1, this.2]
    exact hu s ⟨hs.1, this.le⟩
  intro s hs
  rcases lt_or_eq_of_le hs.2 with h | h
  · exact hlt s ⟨hs.1, h⟩
  · rw [h]; exact hleft t htab hlt

/-- `e^(5e-7) · 3.7 + 0.09 ≤ 3.8`. -/
theorem theoremH_bootstrap_aux_exp_small : Real.exp (5e-7) * 3.7 + 0.09 ≤ 3.8 := by cega

/-- A bound on the slow clock before `t` passes to `t`. -/
theorem theoremH_bootstrap_aux_slow_le {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (k : ℕ)
    (hϖ : 0 < T'.varpiS k)
    {t B : ℝ} (hmt : T'.manStart (k + 1) < t)
    (h : ∀ s, T'.manStart (k + 1) ≤ s → s < t → T'.slow k s ≤ B) : T'.slow k t ≤ B := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set δ := min (ε / (2 * T'.varpiS k)) ((t - T'.manStart (k + 1)) / 2)
  have hδpos : 0 < δ := lt_min (div_pos hε (by positivity)) (by linarith)
  have hδ1 : δ ≤ ε / (2 * T'.varpiS k) := min_le_left _ _
  have hδ2 : δ ≤ (t - T'.manStart (k + 1)) / 2 := min_le_right _ _
  have hs := h (t - δ) (by linarith) (by linarith)
  have hid : T'.slow k t = T'.slow k (t - δ) + T'.varpiS k * δ := by
    unfold TowerData.slow TowerData.varpiS; ring
  have hsmall : T'.varpiS k * δ < ε := by
    calc T'.varpiS k * δ ≤ T'.varpiS k *
          (ε / (2 * T'.varpiS k)) := mul_le_mul_of_nonneg_left hδ1 hϖ.le
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  linarith

end Tower
end BoussinesqBlowup
