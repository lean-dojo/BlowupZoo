/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Residual.Data.Lower04
import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearResidualChains
import HolderConstants.Residual.LowerSteps.Part03

/-!
# The kernel checks of the lower table of `v_x`, entries 22 to 28

Part 4 of 12 of the kernel checks of the lower table of `v_x`: for each entry, the steps of its
two stored walks, one theorem a step (`chain_steps`), and the lower cost of its slab from them
(`shearLowerSlab_eq_of_walks`); for the top entry, the lower cost `shearLowerSlab ℓ 8`, which
holds for every height above `ℓ`.
-/

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps residualLeft22 (shearLowerLeftOk residualLower22.1 residualLower22.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight22 (shearLowerRightOk residualLower22.1 residualLower22.2.1) 0 102

/-- The lower cost of the entry 22 of `v_x`. -/
theorem residualLower22_slab :
    shearLowerSlab residualLower22.1 residualLower22.2.1 = some residualLower22.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower22.1) (u := residualLower22.2.1)
    (a := 1417444696630780815) (b := 4674794781003276337) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft22_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight22_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft23 (shearLowerLeftOk residualLower23.1 residualLower23.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight23 (shearLowerRightOk residualLower23.1 residualLower23.2.1) 0 102

/-- The lower cost of the entry 23 of `v_x`. -/
theorem residualLower23_slab :
    shearLowerSlab residualLower23.1 residualLower23.2.1 = some residualLower23.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower23.1) (u := residualLower23.2.1)
    (a := 1173233433562969696) (b := 4652695035191529948) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft23_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight23_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft24 (shearLowerLeftOk residualLower24.1 residualLower24.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight24 (shearLowerRightOk residualLower24.1 residualLower24.2.1) 0 102

/-- The lower cost of the entry 24 of `v_x`. -/
theorem residualLower24_slab :
    shearLowerSlab residualLower24.1 residualLower24.2.1 = some residualLower24.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower24.1) (u := residualLower24.2.1)
    (a := 940070288218513984) (b := 4600034449896321266) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft24_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight24_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft25 (shearLowerLeftOk residualLower25.1 residualLower25.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight25 (shearLowerRightOk residualLower25.1 residualLower25.2.1) 0 102

/-- The lower cost of the entry 25 of `v_x`. -/
theorem residualLower25_slab :
    shearLowerSlab residualLower25.1 residualLower25.2.1 = some residualLower25.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower25.1) (u := residualLower25.2.1)
    (a := 728954059184125724) (b := 4516196864286274328) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft25_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight25_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft26 (shearLowerLeftOk residualLower26.1 residualLower26.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight26 (shearLowerRightOk residualLower26.1 residualLower26.2.1) 0 102

/-- The lower cost of the entry 26 of `v_x`. -/
theorem residualLower26_slab :
    shearLowerSlab residualLower26.1 residualLower26.2.1 = some residualLower26.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower26.1) (u := residualLower26.2.1)
    (a := 547197379280765818) (b := 4400739992293765127) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft26_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight26_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft27 (shearLowerLeftOk residualLower27.1 residualLower27.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight27 (shearLowerRightOk residualLower27.1 residualLower27.2.1) 0 102

/-- The lower cost of the entry 27 of `v_x`. -/
theorem residualLower27_slab :
    shearLowerSlab residualLower27.1 residualLower27.2.1 = some residualLower27.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower27.1) (u := residualLower27.2.1)
    (a := 398021258721687668) (b := 4253970609131883850) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft27_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight27_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft28 (shearLowerLeftOk residualLower28.1 residualLower28.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight28 (shearLowerRightOk residualLower28.1 residualLower28.2.1) 0 102

/-- The lower cost of the entry 28 of `v_x`. -/
theorem residualLower28_slab :
    shearLowerSlab residualLower28.1 residualLower28.2.1 = some residualLower28.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower28.1) (u := residualLower28.2.1)
    (a := 280965202738206337) (b := 4076686702213718874) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft28_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight28_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

end HolderConstants
