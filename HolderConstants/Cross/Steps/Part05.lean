/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Cross.Chain

/-!
# The steps 157 to 545 of the chain of blocks of `C₂`

Part 5 of 12 of the kernel checks of `crossChain`, one theorem a block (`chain_steps`). The
theorem that gathers the steps nests one anonymous constructor a step, hence the `maxRecDepth`.
-/

open PDE.Analysis

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps crossChain (chainStepOk crossStep) 157 389

end HolderConstants
