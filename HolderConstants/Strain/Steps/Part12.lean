/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Strain.Steps.Part11

/-!
# The steps 332 to 361 of the chain of slabs of `C₁` and the bottom slab

Part 12 of 12 of the kernel checks of `strainChain`, one theorem a slab (`chain_steps`).
-/

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

chain_steps strainChain (chainStepOk strainSlab) 332 30

set_option maxHeartbeats 0 in
-- the kernel evaluates PDEAtlas's cell walk of the bottom slab
/-- The bottom check of `C₁` returns `strainBottomValue`. -/
theorem strainBottomSlab_eq : strainBottomSlab = some strainBottomValue := by
  decide +kernel

end HolderConstants
