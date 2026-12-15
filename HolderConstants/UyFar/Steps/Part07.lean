/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.UyFar.Walks

/-!
# The kernel checks of the outer walks of `C₄(τ)` for `m ≥ 1.338749`, part 7 of 16

The kernel checks the steps 199 to 311 of the outer walk from `m2` of `C₄(τ)`, one theorem a step
(`chain_steps`).
-/

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps uyFarOuter2 uyFarOuterStep2 199 100

set_option maxRecDepth 100000 in
chain_steps uyFarOuter2 uyFarOuterStep2 299 13

end HolderConstants
