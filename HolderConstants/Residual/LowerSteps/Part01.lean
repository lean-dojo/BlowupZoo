/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Residual.Data.Lower01
import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearResidualChains

/-!
# The kernel checks of the lower table of `v_x`, entries 0 to 7

Part 1 of 12 of the kernel checks of the lower table of `v_x`: for each entry, the steps of its
two stored walks, one theorem a step (`chain_steps`), and the lower cost of its slab from them
(`shearLowerSlab_eq_of_walks`); for the top entry, the lower cost `shearLowerSlab ℓ 8`, which
holds for every height above `ℓ`.
-/

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps residualLeft0 (shearLowerLeftOk residualLower0.1 residualLower0.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight0 (shearLowerRightOk residualLower0.1 residualLower0.2.1) 0 102

/-- The lower cost of the entry 0 of `v_x`. -/
theorem residualLower0_slab :
    shearLowerSlab residualLower0.1 residualLower0.2.1 = some residualLower0.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower0.1) (u := residualLower0.2.1)
    (a := 2183563569298871330) (b := 2271504379651105316) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft0_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight0_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft1 (shearLowerLeftOk residualLower1.1 residualLower1.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight1 (shearLowerRightOk residualLower1.1 residualLower1.2.1) 0 102

/-- The lower cost of the entry 1 of `v_x`. -/
theorem residualLower1_slab :
    shearLowerSlab residualLower1.1 residualLower1.2.1 = some residualLower1.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower1.1) (u := residualLower1.2.1)
    (a := 2288177081627322015) (b := 2429045346275480756) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft1_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight1_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft2 (shearLowerLeftOk residualLower2.1 residualLower2.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight2 (shearLowerRightOk residualLower2.1 residualLower2.2.1) 0 102

/-- The lower cost of the entry 2 of `v_x`. -/
theorem residualLower2_slab :
    shearLowerSlab residualLower2.1 residualLower2.2.1 = some residualLower2.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower2.1) (u := residualLower2.2.1)
    (a := 2371271297303889085) (b := 2553698372663690424) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft2_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight2_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft3 (shearLowerLeftOk residualLower3.1 residualLower3.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight3 (shearLowerRightOk residualLower3.1 residualLower3.2.1) 0 102

/-- The lower cost of the entry 3 of `v_x`. -/
theorem residualLower3_slab :
    shearLowerSlab residualLower3.1 residualLower3.2.1 = some residualLower3.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower3.1) (u := residualLower3.2.1)
    (a := 2516263298903180729) (b := 2691621654124933654) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft3_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight3_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft4 (shearLowerLeftOk residualLower4.1 residualLower4.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight4 (shearLowerRightOk residualLower4.1 residualLower4.2.1) 0 102

/-- The lower cost of the entry 4 of `v_x`. -/
theorem residualLower4_slab :
    shearLowerSlab residualLower4.1 residualLower4.2.1 = some residualLower4.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower4.1) (u := residualLower4.2.1)
    (a := 2663103238929023618) (b := 2886980966939687181) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft4_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight4_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft5 (shearLowerLeftOk residualLower5.1 residualLower5.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight5 (shearLowerRightOk residualLower5.1 residualLower5.2.1) 0 102

/-- The lower cost of the entry 5 of `v_x`. -/
theorem residualLower5_slab :
    shearLowerSlab residualLower5.1 residualLower5.2.1 = some residualLower5.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower5.1) (u := residualLower5.2.1)
    (a := 2729365065651591015) (b := 3051081348698277896) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft5_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight5_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft6 (shearLowerLeftOk residualLower6.1 residualLower6.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight6 (shearLowerRightOk residualLower6.1 residualLower6.2.1) 0 102

/-- The lower cost of the entry 6 of `v_x`. -/
theorem residualLower6_slab :
    shearLowerSlab residualLower6.1 residualLower6.2.1 = some residualLower6.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower6.1) (u := residualLower6.2.1)
    (a := 2858252685435599850) (b := 3184258791876321615) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft6_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight6_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft7 (shearLowerLeftOk residualLower7.1 residualLower7.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight7 (shearLowerRightOk residualLower7.1 residualLower7.2.1) 0 102

/-- The lower cost of the entry 7 of `v_x`. -/
theorem residualLower7_slab :
    shearLowerSlab residualLower7.1 residualLower7.2.1 = some residualLower7.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower7.1) (u := residualLower7.2.1)
    (a := 3027175713103030205) (b := 3404413704528078856) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft7_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight7_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

end HolderConstants
