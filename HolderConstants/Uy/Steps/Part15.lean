/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Uy.Walks

/-!
# The kernel checks of the outer walks of `C₄(τ)` near `m = 1`, part 15 of 16

The kernel checks the steps 222 to 351 of the outer walk from `m4` of `C₄(τ)`, one theorem a step
(`chain_steps`).
-/

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps uyOuter4 uyOuterStep4 222 100

set_option maxRecDepth 100000 in
chain_steps uyOuter4 uyOuterStep4 322 30

end HolderConstants
