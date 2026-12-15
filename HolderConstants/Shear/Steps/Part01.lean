/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Shear.Chain

/-!
# The steps 0 to 67 of the chain of segments of `u_y`

Part 1 of 20 of the kernel checks of `shearChain`, one theorem a segment of one slab
(`chain_steps`).
-/

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps shearChain shearStep 0 68

end HolderConstants
