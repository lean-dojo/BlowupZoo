/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.GrowthStanding
import AffineCore.Skeleton.Framework.StageAux.GrowthAdequate

/-!
# The phases fit in the horizon

We prove `PhasesFitStatement`, the stage-schema leaf saying that at every generic stage the growth
bound `taMax` is positive and `taMax` plus the blend and steer lengths fit in the horizon of the
stage.
-/

public section

noncomputable section

namespace AffineCore.Leaves

open Skeleton.StageAux

/-- At every generic stage `0 < taMax` and `taMax + blendLen/Γ + steerLen/Γ ≤ horizon`. -/
theorem PhasesFitStatement.proof : PhasesFitStatement := by
  intro d hst
  obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  obtain ⟨ε, hε, hrate, hcoef⟩ := hst.growthFacts.fit
  change 0 < (recordOf d).taMax d.pd d.j ∧ _
  have htaMax : (recordOf d).taMax d.pd d.j = BoxesGrowth.taMaxG d.cG d.pd d.j := by rw [hn]; rfl
  rw [htaMax]
  exact BoxesGrowth.fit_taMaxG hst.one_le d.cG hst.hcG.taMaxCoef_pos hε hst.sched.logGain_pos
    hst.sched.Gam_pos (hst.hH.sigma_pos _ (by have := hst.one_le; omega)) hrate hcoef

end AffineCore.Leaves
