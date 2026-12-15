/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Residual.Data.Lower07
import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearResidualChains

/-!
# The kernel checks of the lower table of `v_x`, entries 44 to 50

Part 7 of 12 of the kernel checks of the lower table of `v_x`: for each entry, the steps of its
two stored walks, one theorem a step (`chain_steps`), and the lower cost of its slab from them
(`shearLowerSlab_eq_of_walks`); for the top entry, the lower cost `shearLowerSlab ℓ 8`, which
holds for every height above `ℓ`.
-/

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps residualLeft44 (shearLowerLeftOk residualLower44.1 residualLower44.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight44 (shearLowerRightOk residualLower44.1 residualLower44.2.1) 0 102

/-- The lower cost of the entry 44 of `v_x`. -/
theorem residualLower44_slab :
    shearLowerSlab residualLower44.1 residualLower44.2.1 = some residualLower44.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower44.1) (u := residualLower44.2.1)
    (a := 5517641054662651) (b := 1696222849765062520) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft44_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight44_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft45 (shearLowerLeftOk residualLower45.1 residualLower45.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight45 (shearLowerRightOk residualLower45.1 residualLower45.2.1) 0 102

/-- The lower cost of the entry 45 of `v_x`. -/
theorem residualLower45_slab :
    shearLowerSlab residualLower45.1 residualLower45.2.1 = some residualLower45.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower45.1) (u := residualLower45.2.1)
    (a := 4239255775142378) (b := 1546813347079480956) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft45_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight45_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft46 (shearLowerLeftOk residualLower46.1 residualLower46.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight46 (shearLowerRightOk residualLower46.1 residualLower46.2.1) 0 102

/-- The lower cost of the entry 46 of `v_x`. -/
theorem residualLower46_slab :
    shearLowerSlab residualLower46.1 residualLower46.2.1 = some residualLower46.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower46.1) (u := residualLower46.2.1)
    (a := 3251180890711868) (b := 1401862401316990984) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft46_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight46_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft47 (shearLowerLeftOk residualLower47.1 residualLower47.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight47 (shearLowerRightOk residualLower47.1 residualLower47.2.1) 0 102

/-- The lower cost of the entry 47 of `v_x`. -/
theorem residualLower47_slab :
    shearLowerSlab residualLower47.1 residualLower47.2.1 = some residualLower47.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower47.1) (u := residualLower47.2.1)
    (a := 2489360895584103) (b := 1261834935905100195) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft47_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight47_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft48 (shearLowerLeftOk residualLower48.1 residualLower48.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight48 (shearLowerRightOk residualLower48.1 residualLower48.2.1) 0 102

/-- The lower cost of the entry 48 of `v_x`. -/
theorem residualLower48_slab :
    shearLowerSlab residualLower48.1 residualLower48.2.1 = some residualLower48.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower48.1) (u := residualLower48.2.1)
    (a := 1903279985772005) (b := 1127815900924514206) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft48_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight48_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft49 (shearLowerLeftOk residualLower49.1 residualLower49.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight49 (shearLowerRightOk residualLower49.1 residualLower49.2.1) 0 102

/-- The lower cost of the entry 49 of `v_x`. -/
theorem residualLower49_slab :
    shearLowerSlab residualLower49.1 residualLower49.2.1 = some residualLower49.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower49.1) (u := residualLower49.2.1)
    (a := 1453288503467017) (b := 1000762785055347863) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft49_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight49_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft50 (shearLowerLeftOk residualLower50.1 residualLower50.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight50 (shearLowerRightOk residualLower50.1 residualLower50.2.1) 0 102

/-- The lower cost of the entry 50 of `v_x`. -/
theorem residualLower50_slab :
    shearLowerSlab residualLower50.1 residualLower50.2.1 = some residualLower50.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower50.1) (u := residualLower50.2.1)
    (a := 1108397098816133) (b := 881479851385867176) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft50_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight50_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

end HolderConstants
