/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Residual.Data.Lower12
import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearResidualChains
import HolderConstants.Residual.LowerSteps.Part11

/-!
# The kernel checks of the lower table of `v_x`, entries 80 to 86

Part 12 of 12 of the kernel checks of the lower table of `v_x`: for each entry, the steps of its
two stored walks, one theorem a step (`chain_steps`), and the lower cost of its slab from them
(`shearLowerSlab_eq_of_walks`); for the top entry, the lower cost `shearLowerSlab ℓ 8`, which
holds for every height above `ℓ`.
-/

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps residualLeft80 (shearLowerLeftOk residualLower80.1 residualLower80.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight80 (shearLowerRightOk residualLower80.1 residualLower80.2.1) 0 102

/-- The lower cost of the entry 80 of `v_x`. -/
theorem residualLower80_slab :
    shearLowerSlab residualLower80.1 residualLower80.2.1 = some residualLower80.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower80.1) (u := residualLower80.2.1)
    (a := 265973211937) (b := 1172553355458762) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft80_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight80_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft81 (shearLowerLeftOk residualLower81.1 residualLower81.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight81 (shearLowerRightOk residualLower81.1 residualLower81.2.1) 0 102

/-- The lower cost of the entry 81 of `v_x`. -/
theorem residualLower81_slab :
    shearLowerSlab residualLower81.1 residualLower81.2.1 = some residualLower81.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower81.1) (u := residualLower81.2.1)
    (a := 201027614828) (b := 893545559604799) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft81_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight81_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft82 (shearLowerLeftOk residualLower82.1 residualLower82.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight82 (shearLowerRightOk residualLower82.1 residualLower82.2.1) 0 102

/-- The lower cost of the entry 82 of `v_x`. -/
theorem residualLower82_slab :
    shearLowerSlab residualLower82.1 residualLower82.2.1 = some residualLower82.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower82.1) (u := residualLower82.2.1)
    (a := 151936875692) (b := 680277631699263) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft82_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight82_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft83 (shearLowerLeftOk residualLower83.1 residualLower83.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight83 (shearLowerRightOk residualLower83.1 residualLower83.2.1) 0 102

/-- The lower cost of the entry 83 of `v_x`. -/
theorem residualLower83_slab :
    shearLowerSlab residualLower83.1 residualLower83.2.1 = some residualLower83.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower83.1) (u := residualLower83.2.1)
    (a := 114831628291) (b := 517471892232555) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft83_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight83_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft84 (shearLowerLeftOk residualLower84.1 residualLower84.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight84 (shearLowerRightOk residualLower84.1 residualLower84.2.1) 0 102

/-- The lower cost of the entry 84 of `v_x`. -/
theorem residualLower84_slab :
    shearLowerSlab residualLower84.1 residualLower84.2.1 = some residualLower84.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower84.1) (u := residualLower84.2.1)
    (a := 86786421786) (b := 393332075526970) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft84_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight84_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft85 (shearLowerLeftOk residualLower85.1 residualLower85.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight85 (shearLowerRightOk residualLower85.1 residualLower85.2.1) 0 102

/-- The lower cost of the entry 85 of `v_x`. -/
theorem residualLower85_slab :
    shearLowerSlab residualLower85.1 residualLower85.2.1 = some residualLower85.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower85.1) (u := residualLower85.2.1)
    (a := 70346055821) (b := 320052161397811) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft85_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight85_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft86 (shearLowerLeftOk residualLower86.1 8) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight86 (shearLowerRightOk residualLower86.1 8) 0 102

/-- The lower cost of the entry 86 of `v_x`. -/
theorem residualLower86_slab :
    shearLowerSlab residualLower86.1 8 = some residualLower86.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower86.1) (u := 8)
    (a := 69492093392) (b := 316234391207119) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft86_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight86_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

end HolderConstants
