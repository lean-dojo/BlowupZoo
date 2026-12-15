/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Uy.Walks
import HolderConstants.Uy.Steps.Part13

/-!
# The kernel checks of the outer walks of `C₄(τ)` near `m = 1`, part 14 of 16

The kernel checks the steps 93 to 221 of the outer walk from `m4` of `C₄(τ)`, one theorem a step
(`chain_steps`).
-/

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps uyOuter4 uyOuterStep4 93 100

set_option maxRecDepth 100000 in
chain_steps uyOuter4 uyOuterStep4 193 29

end HolderConstants
