/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Uy.Walks
import HolderConstants.Uy.Steps.Part15

/-!
# The kernel checks of the outer walks of `C₄(τ)` near `m = 1`, part 16 of 16

The kernel checks the steps 352 to 480 of the outer walk from `m4` of `C₄(τ)`, one theorem a step
(`chain_steps`).
-/

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps uyOuter4 uyOuterStep4 352 100

set_option maxRecDepth 100000 in
chain_steps uyOuter4 uyOuterStep4 452 29

end HolderConstants
