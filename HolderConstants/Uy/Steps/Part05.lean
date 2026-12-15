/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Uy.Walks

/-!
# The kernel checks of the outer walks of `C₄(τ)` near `m = 1`, part 5 of 16

The kernel checks the steps 517 to 572 of the outer walk from `m1` of `C₄(τ)` and the steps 0 to 73
of the outer walk from `m2` of `C₄(τ)`, one theorem a step (`chain_steps`).
-/

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps uyOuter1 uyOuterStep1 517 56

set_option maxRecDepth 100000 in
chain_steps uyOuter2 uyOuterStep2 0 74

end HolderConstants
