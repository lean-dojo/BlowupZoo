/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Cross.Steps.Part11

/-!
# The steps 3748 to 4051 of the chain of blocks of `C₂`

Part 12 of 12 of the kernel checks of `crossChain`, one theorem a block (`chain_steps`). The
theorem that gathers the steps nests one anonymous constructor a step, hence the `maxRecDepth`.
-/

open PDE.Analysis

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps crossChain (chainStepOk crossStep) 3748 304

end HolderConstants
