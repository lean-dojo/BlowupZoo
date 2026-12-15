/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Cross.Steps.Part05

/-!
# The steps 546 to 770 of the chain of blocks of `C₂`

Part 6 of 12 of the kernel checks of `crossChain`, one theorem a block (`chain_steps`). The
theorem that gathers the steps nests one anonymous constructor a step, hence the `maxRecDepth`.
-/

open PDE.Analysis

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps crossChain (chainStepOk crossStep) 546 225

end HolderConstants
