/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.StageLaws.LocalStepCore
import BoussinesqBlowup.Layer.Propagator
import BoussinesqBlowup.StageStep.NextStage.ManoeuvreBudget.AngleFan
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

public import BoussinesqBlowup.StageStep.NextStage.ChildLayer.Hypotheses
import BoussinesqBlowup.Lit.PotentialTheory

/-!
# The analytic rows of the layers and the child

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `abs_Om0_le_of_stageCond`: The base shear rate of `T'` stays within `3.3` times the base rate
  along stage `k`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- The base shear rate of `T'` stays within `3.3` times the base rate along stage `k`. -/
theorem abs_Om0_le_of_stageCond {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ) (hk : 1 ≤ k)
    (hA : T.AgreesUpTo T' k) (hSR : T.StateCore k) {ts : ℝ}
    (hcar : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s) :
    ∀ u ∈ Icc (T.t k) ts, |T'.Om0 u| ≤ 3.3 * Real.sqrt (κ * T'.base.A0) := by
  have hκ : 0 < κ := hSR.kappa_pos
  intro u hu
  have hmonoT : ∀ a b, a ≤ b → b ≤ k → T.t a ≤ T.t b := fun a b hab hbk ↦
    (hSR.t_mono.le_iff_le (by simpa using hab.trans hbk) (by simpa using hbk)).2 hab
  have hcond := hcar u hu
  have ht0' : T'.t 0 = T.t 0 := (hA.times 0 (Nat.zero_le _)).1
  have ht1' : T'.t 1 = T.t 1 := (hA.times 1 hk).1
  have htIn0 : T'.tIn 0 ≤ u := by
    change T'.t (0 - 1) ≤ u; rw [show (0 : ℕ) - 1 = 0 from rfl, ht0']
    exact (hmonoT 0 k (Nat.zero_le _) le_rfl).trans hu.1
  have ht1 : T'.t 1 ≤ u := by rw [ht1']; exact (hmonoT 1 k hk le_rfl).trans hu.1
  have hclock : T'.clock 0 u ∈ Icc (2.12 : ℝ) 2.467 := by
    rcases Nat.lt_or_ge 1 k with h2 | h1
    · exact (hcond.1 0 (by omega)).clock u ⟨htIn0, le_rfl⟩ ht1
    · exact (hcond.2.1 0 (by omega)).clock u ⟨htIn0, le_rfl⟩ ht1
  have hA0pos : 0 < T'.base.A0 := lt_of_lt_of_le one_pos T'.base.A0_ge
  have hS2 : T'.sigmaS2 0 = Real.sqrt (κ * T'.base.A0) := by
    unfold TowerData.sigmaS2; rw [chain_drive_man_budget_aux_Agrad0]
  have hpos : 0 < Real.sqrt (κ * T'.base.A0) := Real.sqrt_pos.2 (mul_pos hκ hA0pos)
  have hcl : T'.clock 0 u = T'.Om0 u / Real.sqrt (κ * T'.base.A0) := by
    unfold TowerData.clock; rw [hS2]; simp [TowerData.Omega]
  rw [hcl] at hclock
  obtain ⟨h1, h2⟩ := hclock
  rw [le_div_iff₀ hpos] at h1
  rw [div_le_iff₀ hpos] at h2
  rw [abs_le]; constructor <;> nlinarith

end Tower
end BoussinesqBlowup
