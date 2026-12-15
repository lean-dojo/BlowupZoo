/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.UyFar.Walks
import HolderConstants.UyFar.Steps.Part03

/-!
# The kernel checks of the outer walks of `C₄(τ)` for `m ≥ 1.338749`, part 4 of 16

The kernel checks the steps 338 to 450 of the outer walk from `m1` of `C₄(τ)`, one theorem a step
(`chain_steps`).
-/

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps uyFarOuter1 uyFarOuterStep1 338 100

set_option maxRecDepth 100000 in
chain_steps uyFarOuter1 uyFarOuterStep1 438 13

end HolderConstants
