/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.UyFar.Walks
import HolderConstants.UyFar.Steps.Part15

/-!
# The kernel checks of the outer walks of `C₄(τ)` for `m ≥ 1.338749`, part 16 of 16

The kernel checks the steps 306 to 418 of the outer walk from `m4` of `C₄(τ)`, one theorem a step
(`chain_steps`).
-/

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps uyFarOuter4 uyFarOuterStep4 306 100

set_option maxRecDepth 100000 in
chain_steps uyFarOuter4 uyFarOuterStep4 406 13

end HolderConstants
