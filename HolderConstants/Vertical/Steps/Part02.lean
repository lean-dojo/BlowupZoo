/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Vertical.Walks
import HolderConstants.Vertical.Steps.Part01

/-!
# The kernel checks of the walks of `C₃(τ)`, part 2 of 16

The kernel checks the steps 171 to 327 of the outer walk of `C₃(τ)`, one theorem a step
(`chain_steps`).
-/

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps verticalOuter verticalOuterStep 171 100

set_option maxRecDepth 100000 in
chain_steps verticalOuter verticalOuterStep 271 57

end HolderConstants
