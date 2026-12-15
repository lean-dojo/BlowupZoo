/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Residual.Chain

/-!
# The steps 0 to 118 of the chain 1 of `v_x`

Part 1 of 29 of the kernel checks of the chains of `v_x`, one theorem a slab (`chain_steps`).
-/

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps residualChain1 residualStep1 0 119

end HolderConstants
