/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Assembly
import AffineCore.Skeleton.Proofs.Leaves.LemSGenCloseCarryRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenCloseClockPosRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenCloseExtraRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenCloseLandingRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenCloseNextLenRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenCloseSchedNextRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenCloseTimesRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenCloseTinLeRec

/-!
# The close heads of the box record

We prove `CloseHeadsRec`, that the box record `recordOf` has all eight close heads of
`Leaves.CloseHeads`, by listing the close leaves `LemSGenClose*Rec`.
-/

public section

namespace AffineCore.Leaves

/-- The box record `recordOf` has all close heads. -/
theorem CloseHeadsRec.proof : CloseHeadsRec :=
  ⟨LemSGenCloseTinLeRec.proof,
    LemSGenCloseTimesRec.proof,
    LemSGenCloseClockPosRec.proof,
    LemSGenCloseSchedNextRec.proof,
    LemSGenCloseNextLenRec.proof,
    LemSGenCloseLandingRec.proof,
    LemSGenCloseCarryRec.proof,
    LemSGenCloseExtraRec.proof⟩

end AffineCore.Leaves
