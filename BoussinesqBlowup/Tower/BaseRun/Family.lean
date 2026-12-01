/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.MemberRuns
import BoussinesqBlowup.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.StageStep.NextStage.ChildLayer.Hypotheses
import BoussinesqBlowup.StageStep.NextStage.StageFamily
import BoussinesqBlowup.Tower.BaseRun.Drive.Estimates

public import BoussinesqBlowup.Tower.BaseRun.Family.StepFacts

/-!
# The family of base runs

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `base_extend_aux_g_slow_eq`: The slow time of the base stage in closed form.
* `base_landing_continuous_aux_fn`: The landing function of the base family is the child's `whatD`
  at the end of the run.
-/

public section

noncomputable section
open Real Set MeasureTheory Metric
open scoped ContDiff Topology
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- The slow time of the base stage in closed form. -/
theorem base_extend_aux_g_slow_eq {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (u : ℝ) :
    T.slow 0 u = T.varpiS 0 * (u - T.manStart 1) := by
  rfl

/-- The landing function of the base family is the child's `whatD` at the end of the run. -/
theorem base_landing_continuous_aux_fn {κ : ℝ} {Pr : Profiles}
    (run : ControlMember flatScheme → TowerData κ Pr)
    (c : ControlMember flatScheme) :
    TowerData.landingFn flatScheme 0 run c.D = (run c).whatD 1 ((run c).t 1) := by
  unfold TowerData.landingFn
  rw [dite_eq_left ⟨c.lo, c.le⟩]

end Tower
end BoussinesqBlowup
