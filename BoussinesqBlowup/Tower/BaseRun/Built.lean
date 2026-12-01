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
import BoussinesqBlowup.Evolution.Tower
import BoussinesqBlowup.StageStep.NextStage.ChildLayer.Hypotheses
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Tower.BaseRun.Built.Reduced
import BoussinesqBlowup.Lit.PotentialTheory
public import BoussinesqBlowup.Evolution.StageLaws.StageLaw.Regularity

/-!
# The local step of the base stage and the built child

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `base_drive_aux_norm_sq`: Pythagoras in the frame `frameE2 ψ`, `frameE2 ψ^⊥`.
-/

public section

noncomputable section
open Real Set MeasureTheory Metric
open scoped ContDiff Topology
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- Pythagoras in the frame `frameE2 ψ`, `frameE2 ψ^⊥`. -/
theorem base_drive_aux_norm_sq (v : R2) (ψ : ℝ) :
    ‖v‖ ^ 2 = inner ℝ v (frameE2 ψ) ^ 2 + inner ℝ (perp v) (frameE2 ψ) ^ 2 := by
  have h0 : perp v 0 = -v 1 := by simp [perp, e]
  have h1 : perp v 1 = v 0 := by simp [perp, e]
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [frameE2, EuclideanSpace.inner_eq_star_dotProduct, e]
  simp [Fin.sum_univ_two, dotProduct, h0, h1]
  nlinarith [Real.sin_sq_add_cos_sq ψ, sq_nonneg (v 0), sq_nonneg (v 1)]

end Tower
end BoussinesqBlowup
