/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Cross.Steps.Part01

/-!
# The steps 36 to 70 of the chain of blocks of `C₂`

Part 2 of 12 of the kernel checks of `crossChain`, one theorem a block (`chain_steps`). The
theorem that gathers the steps nests one anonymous constructor a step, hence the `maxRecDepth`.
-/

open PDE.Analysis

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps crossChain (chainStepOk crossStep) 36 35

end HolderConstants
