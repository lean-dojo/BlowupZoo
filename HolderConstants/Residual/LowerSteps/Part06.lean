/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Residual.Data.Lower06
import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearResidualChains
import HolderConstants.Residual.LowerSteps.Part05

/-!
# The kernel checks of the lower table of `v_x`, entries 37 to 43

Part 6 of 12 of the kernel checks of the lower table of `v_x`: for each entry, the steps of its
two stored walks, one theorem a step (`chain_steps`), and the lower cost of its slab from them
(`shearLowerSlab_eq_of_walks`); for the top entry, the lower cost `shearLowerSlab ℓ 8`, which
holds for every height above `ℓ`.
-/

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps residualLeft37 (shearLowerLeftOk residualLower37.1 residualLower37.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight37 (shearLowerRightOk residualLower37.1 residualLower37.2.1) 0 102

/-- The lower cost of the entry 37 of `v_x`. -/
theorem residualLower37_slab :
    shearLowerSlab residualLower37.1 residualLower37.2.1 = some residualLower37.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower37.1) (u := residualLower37.2.1)
    (a := 32563057918030807) (b := 2772562814834528163) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft37_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight37_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft38 (shearLowerLeftOk residualLower38.1 residualLower38.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight38 (shearLowerRightOk residualLower38.1 residualLower38.2.1) 0 102

/-- The lower cost of the entry 38 of `v_x`. -/
theorem residualLower38_slab :
    shearLowerSlab residualLower38.1 residualLower38.2.1 = some residualLower38.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower38.1) (u := residualLower38.2.1)
    (a := 25505350967776933) (b := 2622017499513371202) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft38_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight38_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft39 (shearLowerLeftOk residualLower39.1 residualLower39.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight39 (shearLowerRightOk residualLower39.1 residualLower39.2.1) 0 102

/-- The lower cost of the entry 39 of `v_x`. -/
theorem residualLower39_slab :
    shearLowerSlab residualLower39.1 residualLower39.2.1 = some residualLower39.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower39.1) (u := residualLower39.2.1)
    (a := 19905772160748225) (b := 2469025237821464615) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft39_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight39_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft40 (shearLowerLeftOk residualLower40.1 residualLower40.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight40 (shearLowerRightOk residualLower40.1 residualLower40.2.1) 0 102

/-- The lower cost of the entry 40 of `v_x`. -/
theorem residualLower40_slab :
    shearLowerSlab residualLower40.1 residualLower40.2.1 = some residualLower40.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower40.1) (u := residualLower40.2.1)
    (a := 15484669695176237) (b := 2314353871520465778) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft40_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight40_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft41 (shearLowerLeftOk residualLower41.1 residualLower41.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight41 (shearLowerRightOk residualLower41.1 residualLower41.2.1) 0 102

/-- The lower cost of the entry 41 of `v_x`. -/
theorem residualLower41_slab :
    shearLowerSlab residualLower41.1 residualLower41.2.1 = some residualLower41.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower41.1) (u := residualLower41.2.1)
    (a := 12009537496318222) (b := 2158850887827886422) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft41_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight41_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft42 (shearLowerLeftOk residualLower42.1 residualLower42.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight42 (shearLowerRightOk residualLower42.1 residualLower42.2.1) 0 102

/-- The lower cost of the entry 42 of `v_x`. -/
theorem residualLower42_slab :
    shearLowerSlab residualLower42.1 residualLower42.2.1 = some residualLower42.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower42.1) (u := residualLower42.2.1)
    (a := 9289034003829947) (b := 2003472249486724433) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft42_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight42_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft43 (shearLowerLeftOk residualLower43.1 residualLower43.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight43 (shearLowerRightOk residualLower43.1 residualLower43.2.1) 0 102

/-- The lower cost of the entry 43 of `v_x`. -/
theorem residualLower43_slab :
    shearLowerSlab residualLower43.1 residualLower43.2.1 = some residualLower43.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower43.1) (u := residualLower43.2.1)
    (a := 7167131547587864) (b := 1849291956398499024) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft43_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight43_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

end HolderConstants
