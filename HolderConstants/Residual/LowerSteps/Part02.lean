/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Residual.Data.Lower02
import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearResidualChains
import HolderConstants.Residual.LowerSteps.Part01

/-!
# The kernel checks of the lower table of `v_x`, entries 8 to 14

Part 2 of 12 of the kernel checks of the lower table of `v_x`: for each entry, the steps of its
two stored walks, one theorem a step (`chain_steps`), and the lower cost of its slab from them
(`shearLowerSlab_eq_of_walks`); for the top entry, the lower cost `shearLowerSlab ℓ 8`, which
holds for every height above `ℓ`.
-/

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps residualLeft8 (shearLowerLeftOk residualLower8.1 residualLower8.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight8 (shearLowerRightOk residualLower8.1 residualLower8.2.1) 0 102

/-- The lower cost of the entry 8 of `v_x`. -/
theorem residualLower8_slab :
    shearLowerSlab residualLower8.1 residualLower8.2.1 = some residualLower8.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower8.1) (u := residualLower8.2.1)
    (a := 3083845043734104308) (b := 3611584872967140292) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft8_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight8_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft9 (shearLowerLeftOk residualLower9.1 residualLower9.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight9 (shearLowerRightOk residualLower9.1 residualLower9.2.1) 0 102

/-- The lower cost of the entry 9 of `v_x`. -/
theorem residualLower9_slab :
    shearLowerSlab residualLower9.1 residualLower9.2.1 = some residualLower9.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower9.1) (u := residualLower9.2.1)
    (a := 3177172135818997710) (b := 3753320031467865775) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft9_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight9_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft10 (shearLowerLeftOk residualLower10.1 residualLower10.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight10 (shearLowerRightOk residualLower10.1 residualLower10.2.1) 0 102

/-- The lower cost of the entry 10 of `v_x`. -/
theorem residualLower10_slab :
    shearLowerSlab residualLower10.1 residualLower10.2.1 = some residualLower10.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower10.1) (u := residualLower10.2.1)
    (a := 3357294696887037788) (b := 3977073873193842712) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft10_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight10_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft11 (shearLowerLeftOk residualLower11.1 residualLower11.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight11 (shearLowerRightOk residualLower11.1 residualLower11.2.1) 0 102

/-- The lower cost of the entry 11 of `v_x`. -/
theorem residualLower11_slab :
    shearLowerSlab residualLower11.1 residualLower11.2.1 = some residualLower11.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower11.1) (u := residualLower11.2.1)
    (a := 3377178023375207139) (b := 4221935484025340406) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft11_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight11_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft12 (shearLowerLeftOk residualLower12.1 residualLower12.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight12 (shearLowerRightOk residualLower12.1 residualLower12.2.1) 0 102

/-- The lower cost of the entry 12 of `v_x`. -/
theorem residualLower12_slab :
    shearLowerSlab residualLower12.1 residualLower12.2.1 = some residualLower12.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower12.1) (u := residualLower12.2.1)
    (a := 3413126635278662193) (b := 4392827666139188663) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft12_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight12_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft13 (shearLowerLeftOk residualLower13.1 residualLower13.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight13 (shearLowerRightOk residualLower13.1 residualLower13.2.1) 0 102

/-- The lower cost of the entry 13 of `v_x`. -/
theorem residualLower13_slab :
    shearLowerSlab residualLower13.1 residualLower13.2.1 = some residualLower13.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower13.1) (u := residualLower13.2.1)
    (a := 3574511922371728585) (b := 4610091268969141042) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft13_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight13_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft14 (shearLowerLeftOk residualLower14.1 residualLower14.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight14 (shearLowerRightOk residualLower14.1 residualLower14.2.1) 0 102

/-- The lower cost of the entry 14 of `v_x`. -/
theorem residualLower14_slab :
    shearLowerSlab residualLower14.1 residualLower14.2.1 = some residualLower14.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower14.1) (u := residualLower14.2.1)
    (a := 3518968620164406768) (b := 4807723904840157149) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft14_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight14_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

end HolderConstants
