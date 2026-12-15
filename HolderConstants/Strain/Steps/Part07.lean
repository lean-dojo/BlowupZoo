/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Strain.Chain

/-!
# The steps 182 to 211 of the chain of slabs of `C₁`

Part 7 of 12 of the kernel checks of `strainChain`, one theorem a slab (`chain_steps`).
-/

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

chain_steps strainChain (chainStepOk strainSlab) 182 30

end HolderConstants
