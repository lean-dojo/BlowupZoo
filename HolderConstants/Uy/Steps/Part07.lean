/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Uy.Walks

/-!
# The kernel checks of the outer walks of `C₄(τ)` near `m = 1`, part 7 of 16

The kernel checks the steps 203 to 331 of the outer walk from `m2` of `C₄(τ)`, one theorem a step
(`chain_steps`).
-/

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps uyOuter2 uyOuterStep2 203 100

set_option maxRecDepth 100000 in
chain_steps uyOuter2 uyOuterStep2 303 29

end HolderConstants
