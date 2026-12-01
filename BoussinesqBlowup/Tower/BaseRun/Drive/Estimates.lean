/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.OverTiltProfile
import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed.Existence
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.CovectorRates
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Tower.BaseRun.Built
import CAS.CEGA

/-!
# The drive of the base stage

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `base_slotbox_aux_coords`: Coordinate formulas for inner products, perpendiculars, `Jop`, rank one
  maps and `frameE2`.
-/

public section

noncomputable section
open Real Set MeasureTheory Metric
open scoped ContDiff Topology

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- Coordinate formulas for inner products, perpendiculars, `Jop`, rank one maps and `frameE2`. -/
theorem base_slotbox_aux_coords :
    (∀ a b : R2, inner ℝ a b = a 0 * b 0 + a 1 * b 1) ∧
    (∀ v : R2, (perp v) 0 = -(v 1) ∧ (perp v) 1 = v 0) ∧
    (∀ v : R2, (Jop v) 0 = -(v 1) ∧ (Jop v) 1 = v 0) ∧
    (∀ v w x : R2, (ContinuousLinearMap.smulRight (innerSL ℝ v) w) x = (inner ℝ v x) • w) ∧
    (∀ ψ : ℝ, (frameE2 ψ) 0 = -Real.sin ψ ∧ (frameE2 ψ) 1 = Real.cos ψ) := by
  have hin : ∀ a b : R2, inner ℝ a b = a 0 * b 0 + a 1 * b 1 := fun a b ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Fin.sum_univ_two, dotProduct]; ring
  refine ⟨hin, fun v ↦ by constructor <;> simp [perp, e], fun v ↦ ?_, fun v w x ↦ ?_,
    fun ψ ↦ by constructor <;> simp [frameE2, e]⟩
  · rw [BoussinesqBlowup.TowerEstimates.classM_rates_J_aux]; constructor <;> simp [perp, e]
  · simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

end Tower
end BoussinesqBlowup
