/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Residual.Data.Lower11
import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearResidualChains

/-!
# The kernel checks of the lower table of `v_x`, entries 73 to 79

Part 11 of 12 of the kernel checks of the lower table of `v_x`: for each entry, the steps of its
two stored walks, one theorem a step (`chain_steps`), and the lower cost of its slab from them
(`shearLowerSlab_eq_of_walks`); for the top entry, the lower cost `shearLowerSlab ℓ 8`, which
holds for every height above `ℓ`.
-/

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps residualLeft73 (shearLowerLeftOk residualLower73.1 residualLower73.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight73 (shearLowerRightOk residualLower73.1 residualLower73.2.1) 0 102

/-- The lower cost of the entry 73 of `v_x`. -/
theorem residualLower73_slab :
    shearLowerSlab residualLower73.1 residualLower73.2.1 = some residualLower73.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower73.1) (u := residualLower73.2.1)
    (a := 1885741971527) (b := 7561232256824825) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft73_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight73_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft74 (shearLowerLeftOk residualLower74.1 residualLower74.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight74 (shearLowerRightOk residualLower74.1 residualLower74.2.1) 0 102

/-- The lower cost of the entry 74 of `v_x`. -/
theorem residualLower74_slab :
    shearLowerSlab residualLower74.1 residualLower74.2.1 = some residualLower74.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower74.1) (u := residualLower74.2.1)
    (a := 1425682611165) (b := 5824404837052431) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft74_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight74_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft75 (shearLowerLeftOk residualLower75.1 residualLower75.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight75 (shearLowerRightOk residualLower75.1 residualLower75.2.1) 0 102

/-- The lower cost of the entry 75 of `v_x`. -/
theorem residualLower75_slab :
    shearLowerSlab residualLower75.1 residualLower75.2.1 = some residualLower75.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower75.1) (u := residualLower75.2.1)
    (a := 1077801437665) (b := 4477188132303018) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft75_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight75_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft76 (shearLowerLeftOk residualLower76.1 residualLower76.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight76 (shearLowerRightOk residualLower76.1 residualLower76.2.1) 0 102

/-- The lower cost of the entry 76 of `v_x`. -/
theorem residualLower76_slab :
    shearLowerSlab residualLower76.1 residualLower76.2.1 = some residualLower76.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower76.1) (u := residualLower76.2.1)
    (a := 814765934908) (b := 3435147542456535) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft76_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight76_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft77 (shearLowerLeftOk residualLower77.1 residualLower77.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight77 (shearLowerRightOk residualLower77.1 residualLower77.2.1) 0 102

/-- The lower cost of the entry 77 of `v_x`. -/
theorem residualLower77_slab :
    shearLowerSlab residualLower77.1 residualLower77.2.1 = some residualLower77.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower77.1) (u := residualLower77.2.1)
    (a := 615896462015) (b := 2631209186187099) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft77_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight77_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft78 (shearLowerLeftOk residualLower78.1 residualLower78.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight78 (shearLowerRightOk residualLower78.1 residualLower78.2.1) 0 102

/-- The lower cost of the entry 78 of `v_x`. -/
theorem residualLower78_slab :
    shearLowerSlab residualLower78.1 residualLower78.2.1 = some residualLower78.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower78.1) (u := residualLower78.2.1)
    (a := 465549157587) (b := 2012387112348736) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft78_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight78_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft79 (shearLowerLeftOk residualLower79.1 residualLower79.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight79 (shearLowerRightOk residualLower79.1 residualLower79.2.1) 0 102

/-- The lower cost of the entry 79 of `v_x`. -/
theorem residualLower79_slab :
    shearLowerSlab residualLower79.1 residualLower79.2.1 = some residualLower79.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower79.1) (u := residualLower79.2.1)
    (a := 351891159632) (b := 1537032539136575) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft79_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight79_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

end HolderConstants
