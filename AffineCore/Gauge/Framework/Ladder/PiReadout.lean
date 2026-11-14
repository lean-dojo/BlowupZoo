/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Readout
import AffineCore.Framework.ODE.Stage1Basics

/-!
# Unit directions of the readout

`PiControlAux.ehat_norm`: the readout directions `ê_j` have unit length, a fact the `Π`-control of
the readout uses.
-/

public section

noncomputable section

open Set
open scoped ContDiff

namespace AffineCore.Ladders

/-- The readout directions have unit length. -/
theorem PiControlAux.ehat_norm (S : SkeletonReadout) (j : ℕ) (t : ℝ) : ‖S.ehat j t‖ = 1 := by
  unfold SkeletonReadout.ehat
  split_ifs <;> exact Skeleton.StageAux.Stage1Basics.norm_unitAt _

end AffineCore.Ladders
