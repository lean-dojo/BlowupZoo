/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Vertical.Walks
import HolderConstants.Vertical.Steps.Part13

/-!
# The kernel checks of the walks of `C₃(τ)`, part 14 of 16

The kernel checks the steps 142 to 179 of the walk of rows of `C₃(τ)`, one theorem a step
(`chain_steps`).
-/

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps verticalRows verticalRowStep 142 38

end HolderConstants
