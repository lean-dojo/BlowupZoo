/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.GExpansionRec
import AffineCore.Skeleton.Framework.StageAux.GExpansionUstar

/-!
# The growth expansion, item I3

We prove `GexpI3Rec`: along a generic growth run in `GExpansion.Along`, the relative tilt `ϑ` of the
top layer stays in `[(1 - kGrowthDrift εs) s, s]`, with `s` the planting tilt of the stage.
-/

public section

namespace AffineCore.Leaves

open Skeleton.StageAux in
/-- Along every generic growth run in `Along`, `(1 - kGrowthDrift εs) s ≤ ϑ ≤ s`. -/
theorem GexpI3Rec.proof : GexpI3Rec := fun d _ _ hst hA ↦ GExpansion.i3_of_along d hst hA

end AffineCore.Leaves
