/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Vertical.Walks

/-!
# The kernel checks of the walks of `C₃(τ)`, part 3 of 16

The kernel checks the steps 328 to 438 of the outer walk of `C₃(τ)`, one theorem a step
(`chain_steps`).
-/

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps verticalOuter verticalOuterStep 328 100

set_option maxRecDepth 100000 in
chain_steps verticalOuter verticalOuterStep 428 11

end HolderConstants
