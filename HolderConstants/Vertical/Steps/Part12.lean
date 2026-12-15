/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Vertical.Walks
import HolderConstants.Vertical.Steps.Part11

/-!
# The kernel checks of the walks of `C₃(τ)`, part 12 of 16

The kernel checks the steps 83 to 110 of the walk of rows of `C₃(τ)`, one theorem a step
(`chain_steps`).
-/

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps verticalRows verticalRowStep 83 28

end HolderConstants
