/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Residual.Data.Lower03
import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearResidualChains

/-!
# The kernel checks of the lower table of `v_x`, entries 15 to 21

Part 3 of 12 of the kernel checks of the lower table of `v_x`: for each entry, the steps of its
two stored walks, one theorem a step (`chain_steps`), and the lower cost of its slab from them
(`shearLowerSlab_eq_of_walks`); for the top entry, the lower cost `shearLowerSlab ℓ 8`, which
holds for every height above `ℓ`.
-/

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps residualLeft15 (shearLowerLeftOk residualLower15.1 residualLower15.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight15 (shearLowerRightOk residualLower15.1 residualLower15.2.1) 0 102

/-- The lower cost of the entry 15 of `v_x`. -/
theorem residualLower15_slab :
    shearLowerSlab residualLower15.1 residualLower15.2.1 = some residualLower15.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower15.1) (u := residualLower15.2.1)
    (a := 3490823855236510876) (b := 4769546044355592629) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft15_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight15_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft16 (shearLowerLeftOk residualLower16.1 residualLower16.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight16 (shearLowerRightOk residualLower16.1 residualLower16.2.1) 0 102

/-- The lower cost of the entry 16 of `v_x`. -/
theorem residualLower16_slab :
    shearLowerSlab residualLower16.1 residualLower16.2.1 = some residualLower16.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower16.1) (u := residualLower16.2.1)
    (a := 3449528872355557743) (b := 4634274447538194737) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft16_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight16_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft17 (shearLowerLeftOk residualLower17.1 residualLower17.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight17 (shearLowerRightOk residualLower17.1 residualLower17.2.1) 0 102

/-- The lower cost of the entry 17 of `v_x`. -/
theorem residualLower17_slab :
    shearLowerSlab residualLower17.1 residualLower17.2.1 = some residualLower17.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower17.1) (u := residualLower17.2.1)
    (a := 2989864195058104640) (b := 4509302936813730027) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft17_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight17_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft18 (shearLowerLeftOk residualLower18.1 residualLower18.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight18 (shearLowerRightOk residualLower18.1 residualLower18.2.1) 0 102

/-- The lower cost of the entry 18 of `v_x`. -/
theorem residualLower18_slab :
    shearLowerSlab residualLower18.1 residualLower18.2.1 = some residualLower18.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower18.1) (u := residualLower18.2.1)
    (a := 2541305030526783534) (b := 4487531586556026304) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft18_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight18_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft19 (shearLowerLeftOk residualLower19.1 residualLower19.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight19 (shearLowerRightOk residualLower19.1 residualLower19.2.1) 0 102

/-- The lower cost of the entry 19 of `v_x`. -/
theorem residualLower19_slab :
    shearLowerSlab residualLower19.1 residualLower19.2.1 = some residualLower19.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower19.1) (u := residualLower19.2.1)
    (a := 2081921423035888401) (b := 4572695882079426960) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft19_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight19_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft20 (shearLowerLeftOk residualLower20.1 residualLower20.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight20 (shearLowerRightOk residualLower20.1 residualLower20.2.1) 0 102

/-- The lower cost of the entry 20 of `v_x`. -/
theorem residualLower20_slab :
    shearLowerSlab residualLower20.1 residualLower20.2.1 = some residualLower20.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower20.1) (u := residualLower20.2.1)
    (a := 1884372927363693168) (b := 4632846716817433722) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft20_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight20_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft21 (shearLowerLeftOk residualLower21.1 residualLower21.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight21 (shearLowerRightOk residualLower21.1 residualLower21.2.1) 0 102

/-- The lower cost of the entry 21 of `v_x`. -/
theorem residualLower21_slab :
    shearLowerSlab residualLower21.1 residualLower21.2.1 = some residualLower21.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower21.1) (u := residualLower21.2.1)
    (a := 1659230831373972652) (b := 4668480668978307845) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft21_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight21_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

end HolderConstants
