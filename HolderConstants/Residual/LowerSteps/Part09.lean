/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Residual.Data.Lower09
import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearResidualChains

/-!
# The kernel checks of the lower table of `v_x`, entries 58 to 65

Part 9 of 12 of the kernel checks of the lower table of `v_x`: for each entry, the steps of its
two stored walks, one theorem a step (`chain_steps`), and the lower cost of its slab from them
(`shearLowerSlab_eq_of_walks`); for the top entry, the lower cost `shearLowerSlab ℓ 8`, which
holds for every height above `ℓ`.
-/

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps residualLeft58 (shearLowerLeftOk residualLower58.1 residualLower58.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight58 (shearLowerRightOk residualLower58.1 residualLower58.2.1) 0 102

/-- The lower cost of the entry 58 of `v_x`. -/
theorem residualLower58_slab :
    shearLowerSlab residualLower58.1 residualLower58.2.1 = some residualLower58.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower58.1) (u := residualLower58.2.1)
    (a := 123235418579613) (b := 243142237992950867) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft58_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight58_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft59 (shearLowerLeftOk residualLower59.1 residualLower59.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight59 (shearLowerRightOk residualLower59.1 residualLower59.2.1) 0 102

/-- The lower cost of the entry 59 of `v_x`. -/
theorem residualLower59_slab :
    shearLowerSlab residualLower59.1 residualLower59.2.1 = some residualLower59.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower59.1) (u := residualLower59.2.1)
    (a := 93414587121070) (b := 200251305536028024) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft59_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight59_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft60 (shearLowerLeftOk residualLower60.1 residualLower60.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight60 (shearLowerRightOk residualLower60.1 residualLower60.2.1) 0 102

/-- The lower cost of the entry 60 of `v_x`. -/
theorem residualLower60_slab :
    shearLowerSlab residualLower60.1 residualLower60.2.1 = some residualLower60.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower60.1) (u := residualLower60.2.1)
    (a := 70784465346285) (b := 163819577049478038) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft60_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight60_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft61 (shearLowerLeftOk residualLower61.1 residualLower61.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight61 (shearLowerRightOk residualLower61.1 residualLower61.2.1) 0 102

/-- The lower cost of the entry 61 of `v_x`. -/
theorem residualLower61_slab :
    shearLowerSlab residualLower61.1 residualLower61.2.1 = some residualLower61.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower61.1) (u := residualLower61.2.1)
    (a := 53619542677048) (b := 133154486756534348) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft61_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight61_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft62 (shearLowerLeftOk residualLower62.1 residualLower62.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight62 (shearLowerRightOk residualLower62.1 residualLower62.2.1) 0 102

/-- The lower cost of the entry 62 of `v_x`. -/
theorem residualLower62_slab :
    shearLowerSlab residualLower62.1 residualLower62.2.1 = some residualLower62.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower62.1) (u := residualLower62.2.1)
    (a := 40605601945386) (b := 107567329235945720) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft62_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight62_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft63 (shearLowerLeftOk residualLower63.1 residualLower63.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight63 (shearLowerRightOk residualLower63.1 residualLower63.2.1) 0 102

/-- The lower cost of the entry 63 of `v_x`. -/
theorem residualLower63_slab :
    shearLowerSlab residualLower63.1 residualLower63.2.1 = some residualLower63.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower63.1) (u := residualLower63.2.1)
    (a := 30742595593491) (b := 86393873071302173) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft63_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight63_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft64 (shearLowerLeftOk residualLower64.1 residualLower64.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight64 (shearLowerRightOk residualLower64.1 residualLower64.2.1) 0 102

/-- The lower cost of the entry 64 of `v_x`. -/
theorem residualLower64_slab :
    shearLowerSlab residualLower64.1 residualLower64.2.1 = some residualLower64.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower64.1) (u := residualLower64.2.1)
    (a := 23270156050738) (b := 69010101952128364) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft64_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight64_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft65 (shearLowerLeftOk residualLower65.1 residualLower65.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight65 (shearLowerRightOk residualLower65.1 residualLower65.2.1) 0 102

/-- The lower cost of the entry 65 of `v_x`. -/
theorem residualLower65_slab :
    shearLowerSlab residualLower65.1 residualLower65.2.1 = some residualLower65.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower65.1) (u := residualLower65.2.1)
    (a := 17610564878378) (b := 54843101941305673) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft65_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight65_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

end HolderConstants
