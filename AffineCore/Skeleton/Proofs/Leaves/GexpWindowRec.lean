/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.GExpansionRec
import AffineCore.Skeleton.Framework.StageAux.GExpansionWindow

/-!
# The window of the effective gradient

We prove `GexpWindowRec`: along a generic growth run, `calG / (σ^2 sin s)` stays within `1 ± K εs`
with `K = kEpsA + kGrowthDrift + 2 K_og`, provided `K εs ≤ 1/2`. It combines items I1, I2 and I3.
-/

public section

namespace AffineCore.Leaves

open Skeleton.StageAux

/-- Along every generic growth run, `calG / (σ^2 sin s)` lies in `[1 - K εs, 1 + K εs]`. Derived
from items I1, I2 and I3. -/
theorem GexpWindowRec.proof (h1 : GexpI1Rec) (h2 : GexpI2Rec) (h3 : GexpI3Rec) :
    GexpWindowRec := by
  intro d c x hst hA hsm
  refine GExpansionWindow.gWindowAlong_of_le d hst c x ?_ hA (h1 d c x hst hA) (h2 d c x hst hA)
    (h3 d c x hst hA) ?_
  · exact le_rfl
  · exact hsm

end AffineCore.Leaves
