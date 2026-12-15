/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Residual.Data.Lower05
import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearResidualChains

/-!
# The kernel checks of the lower table of `v_x`, entries 29 to 36

Part 5 of 12 of the kernel checks of the lower table of `v_x`: for each entry, the steps of its
two stored walks, one theorem a step (`chain_steps`), and the lower cost of its slab from them
(`shearLowerSlab_eq_of_walks`); for the top entry, the lower cost `shearLowerSlab ℓ 8`, which
holds for every height above `ℓ`.
-/

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps residualLeft29 (shearLowerLeftOk residualLower29.1 residualLower29.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight29 (shearLowerRightOk residualLower29.1 residualLower29.2.1) 0 102

/-- The lower cost of the entry 29 of `v_x`. -/
theorem residualLower29_slab :
    shearLowerSlab residualLower29.1 residualLower29.2.1 = some residualLower29.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower29.1) (u := residualLower29.2.1)
    (a := 192866999524308701) (b := 3810428738932669424) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft29_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight29_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft30 (shearLowerLeftOk residualLower30.1 residualLower30.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight30 (shearLowerRightOk residualLower30.1 residualLower30.2.1) 0 102

/-- The lower cost of the entry 30 of `v_x`. -/
theorem residualLower30_slab :
    shearLowerSlab residualLower30.1 residualLower30.2.1 = some residualLower30.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower30.1) (u := residualLower30.2.1)
    (a := 158243365436455528) (b := 3705304878062254579) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft30_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight30_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft31 (shearLowerLeftOk residualLower31.1 residualLower31.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight31 (shearLowerRightOk residualLower31.1 residualLower31.2.1) 0 102

/-- The lower cost of the entry 31 of `v_x`. -/
theorem residualLower31_slab :
    shearLowerSlab residualLower31.1 residualLower31.2.1 = some residualLower31.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower31.1) (u := residualLower31.2.1)
    (a := 128331514344318968) (b := 3591084303888594097) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft31_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight31_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft32 (shearLowerLeftOk residualLower32.1 residualLower32.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight32 (shearLowerRightOk residualLower32.1 residualLower32.2.1) 0 102

/-- The lower cost of the entry 32 of `v_x`. -/
theorem residualLower32_slab :
    shearLowerSlab residualLower32.1 residualLower32.2.1 = some residualLower32.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower32.1) (u := residualLower32.2.1)
    (a := 103445867708706347) (b := 3467835421387308891) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft32_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight32_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft33 (shearLowerLeftOk residualLower33.1 residualLower33.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight33 (shearLowerRightOk residualLower33.1 residualLower33.2.1) 0 102

/-- The lower cost of the entry 33 of `v_x`. -/
theorem residualLower33_slab :
    shearLowerSlab residualLower33.1 residualLower33.2.1 = some residualLower33.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower33.1) (u := residualLower33.2.1)
    (a := 82913129317706176) (b := 3338099462055526481) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft33_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight33_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft34 (shearLowerLeftOk residualLower34.1 residualLower34.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight34 (shearLowerRightOk residualLower34.1 residualLower34.2.1) 0 102

/-- The lower cost of the entry 34 of `v_x`. -/
theorem residualLower34_slab :
    shearLowerSlab residualLower34.1 residualLower34.2.1 = some residualLower34.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower34.1) (u := residualLower34.2.1)
    (a := 66103262388733496) (b := 3203274108761543451) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft34_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight34_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft35 (shearLowerLeftOk residualLower35.1 residualLower35.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight35 (shearLowerRightOk residualLower35.1 residualLower35.2.1) 0 102

/-- The lower cost of the entry 35 of `v_x`. -/
theorem residualLower35_slab :
    shearLowerSlab residualLower35.1 residualLower35.2.1 = some residualLower35.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower35.1) (u := residualLower35.2.1)
    (a := 52440886404628738) (b := 3063717271207590851) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft35_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight35_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft36 (shearLowerLeftOk residualLower36.1 residualLower36.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight36 (shearLowerRightOk residualLower36.1 residualLower36.2.1) 0 102

/-- The lower cost of the entry 36 of `v_x`. -/
theorem residualLower36_slab :
    shearLowerSlab residualLower36.1 residualLower36.2.1 = some residualLower36.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower36.1) (u := residualLower36.2.1)
    (a := 41411432217840473) (b := 2919994537974835891) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft36_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight36_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

end HolderConstants
