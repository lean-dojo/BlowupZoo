/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Residual.Data.Lower10
import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearResidualChains
import HolderConstants.Residual.LowerSteps.Part09

/-!
# The kernel checks of the lower table of `v_x`, entries 66 to 72

Part 10 of 12 of the kernel checks of the lower table of `v_x`: for each entry, the steps of its
two stored walks, one theorem a step (`chain_steps`), and the lower cost of its slab from them
(`shearLowerSlab_eq_of_walks`); for the top entry, the lower cost `shearLowerSlab ℓ 8`, which
holds for every height above `ℓ`.
-/

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps residualLeft66 (shearLowerLeftOk residualLower66.1 residualLower66.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight66 (shearLowerRightOk residualLower66.1 residualLower66.2.1) 0 102

/-- The lower cost of the entry 66 of `v_x`. -/
theorem residualLower66_slab :
    shearLowerSlab residualLower66.1 residualLower66.2.1 = some residualLower66.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower66.1) (u := residualLower66.2.1)
    (a := 13325155727550) (b := 43377479076371961) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft66_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight66_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft67 (shearLowerLeftOk residualLower67.1 residualLower67.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight67 (shearLowerRightOk residualLower67.1 residualLower67.2.1) 0 102

/-- The lower cost of the entry 67 of `v_x`. -/
theorem residualLower67_slab :
    shearLowerSlab residualLower67.1 residualLower67.2.1 = some residualLower67.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower67.1) (u := residualLower67.2.1)
    (a := 10081031860059) (b := 34157938257777743) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft67_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight67_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft68 (shearLowerLeftOk residualLower68.1 residualLower68.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight68 (shearLowerRightOk residualLower68.1 residualLower68.2.1) 0 102

/-- The lower cost of the entry 68 of `v_x`. -/
theorem residualLower68_slab :
    shearLowerSlab residualLower68.1 residualLower68.2.1 = some residualLower68.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower68.1) (u := residualLower68.2.1)
    (a := 7625688288932) (b := 26788783378506852) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft68_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight68_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft69 (shearLowerLeftOk residualLower69.1 residualLower69.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight69 (shearLowerRightOk residualLower69.1 residualLower69.2.1) 0 102

/-- The lower cost of the entry 69 of `v_x`. -/
theorem residualLower69_slab :
    shearLowerSlab residualLower69.1 residualLower69.2.1 = some residualLower69.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower69.1) (u := residualLower69.2.1)
    (a := 5767681594495) (b := 20931126239005611) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft69_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight69_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft70 (shearLowerLeftOk residualLower70.1 residualLower70.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight70 (shearLowerRightOk residualLower70.1 residualLower70.2.1) 0 102

/-- The lower cost of the entry 70 of `v_x`. -/
theorem residualLower70_slab :
    shearLowerSlab residualLower70.1 residualLower70.2.1 = some residualLower70.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower70.1) (u := residualLower70.2.1)
    (a := 4361919931479) (b := 16298542936330275) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft70_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight70_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft71 (shearLowerLeftOk residualLower71.1 residualLower71.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight71 (shearLowerRightOk residualLower71.1 residualLower71.2.1) 0 102

/-- The lower cost of the entry 71 of `v_x`. -/
theorem residualLower71_slab :
    shearLowerSlab residualLower71.1 residualLower71.2.1 = some residualLower71.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower71.1) (u := residualLower71.2.1)
    (a := 3298478134689) (b := 12651818372712142) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft71_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight71_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft72 (shearLowerLeftOk residualLower72.1 residualLower72.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight72 (shearLowerRightOk residualLower72.1 residualLower72.2.1) 0 102

/-- The lower cost of the entry 72 of `v_x`. -/
theorem residualLower72_slab :
    shearLowerSlab residualLower72.1 residualLower72.2.1 = some residualLower72.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower72.1) (u := residualLower72.2.1)
    (a := 2494099338930) (b := 9793297160272010) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft72_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight72_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

end HolderConstants
