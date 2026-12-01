/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Assembly
import AffineCore.Skeleton.Proofs.Leaves.CloseCarry
import AffineCore.Skeleton.Proofs.Leaves.CloseClockPos
import AffineCore.Skeleton.Proofs.Leaves.CloseExtra
import AffineCore.Skeleton.Proofs.Leaves.CloseLanding
import AffineCore.Skeleton.Proofs.Leaves.CloseNextLen
import AffineCore.Skeleton.Proofs.Leaves.CloseSchedNext
import AffineCore.Skeleton.Proofs.Leaves.CloseTimes
import AffineCore.Skeleton.Proofs.Leaves.CloseTinLe

/-!
# The close heads of the box record

We prove `CloseHeadsRec`, that the box record `recordOf` has all eight close heads of
`Leaves.CloseHeads`, by listing the close leaves `LemSGenClose*Rec`.
-/

public section

namespace AffineCore.Leaves

/-- The box record `recordOf` has all close heads. -/
theorem CloseHeadsRec.proof : CloseHeadsRec :=
  ⟨CloseTinLeStatement.proof,
    CloseTimesStatement.proof,
    CloseClockPosStatement.proof,
    CloseSchedNextStatement.proof,
    CloseNextLenStatement.proof,
    CloseLandingStatement.proof,
    CloseCarryStatement.proof,
    CloseExtraStatement.proof⟩

end AffineCore.Leaves
