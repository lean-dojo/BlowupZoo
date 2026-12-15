/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Residual.Steps.Part06

/-!
# The steps 0 to 114 of the chain 3 of `v_x`

Part 12 of 29 of the kernel checks of the chains of `v_x`, one theorem a slab (`chain_steps`).
-/

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps residualChain3 residualStep3 0 115

end HolderConstants
