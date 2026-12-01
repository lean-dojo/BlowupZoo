/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.MemberRuns
import BoussinesqBlowup.Evolution.TowerTimeSmooth
import BoussinesqBlowup.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.StageStep.NextStage.ManoeuvreBudget.AngleFan
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.StageStep.NextStage.StageFamily.Uniqueness

/-!
# The family of stage runs

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `stageSystem_extend_aux_fRC_congr`: The realised control depends on the child tilt only through
  its value at `s`.
* `landing_continuous_aux_clock`: The slow clock and its inverse compose to the identity.
* `landing_continuous_aux_min`: `|min a b - a| ≤ |b - a|` and `|b - min a b| ≤ |b - a|`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- The realised control depends on the child tilt only through its value at `s`. -/
theorem stageSystem_extend_aux_fRC_congr (ψ₀ σv D sv : ℝ) {C C' : ℝ → ℝ} {s : ℝ} (h : C s = C' s) :
    ReducedSystem.flatRealizedControl ψ₀ σv D sv C s =
      ReducedSystem.flatRealizedControl ψ₀ σv D sv C' s := by
  unfold ReducedSystem.flatRealizedControl; rw [h]

/-- The slow clock and its inverse compose to the identity. -/
theorem landing_continuous_aux_clock {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (k : ℕ)
    (hϖ : T'.varpiS k ≠ 0) (t : ℝ) :
    T'.ofSlow k (T'.slow k t) = t := by
  unfold TowerData.ofSlow TowerData.slow TowerData.varpiS
  unfold TowerData.varpiS at hϖ
  rw [mul_div_cancel_left₀ _ hϖ]
  ring

/-- `|min a b - a| ≤ |b - a|` and `|b - min a b| ≤ |b - a|`. -/
theorem landing_continuous_aux_min (a b : ℝ) : |min a b - a| ≤ |b - a| ∧
    |b - min a b| ≤ |b - a| := by
  grind

end Tower
end BoussinesqBlowup
