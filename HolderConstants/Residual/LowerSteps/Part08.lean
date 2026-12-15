/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Residual.Data.Lower08
import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearResidualChains
import HolderConstants.Residual.LowerSteps.Part07

/-!
# The kernel checks of the lower table of `v_x`, entries 51 to 57

Part 8 of 12 of the kernel checks of the lower table of `v_x`: for each entry, the steps of its
two stored walks, one theorem a step (`chain_steps`), and the lower cost of its slab from them
(`shearLowerSlab_eq_of_walks`); for the top entry, the lower cost `shearLowerSlab ℓ 8`, which
holds for every height above `ℓ`.
-/

open IncompressibleFlow.SharpHolder PDE.Analysis

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps residualLeft51 (shearLowerLeftOk residualLower51.1 residualLower51.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight51 (shearLowerRightOk residualLower51.1 residualLower51.2.1) 0 102

/-- The lower cost of the entry 51 of `v_x`. -/
theorem residualLower51_slab :
    shearLowerSlab residualLower51.1 residualLower51.2.1 = some residualLower51.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower51.1) (u := residualLower51.2.1)
    (a := 844476514738153) (b := 770597247026547553) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft51_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight51_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft52 (shearLowerLeftOk residualLower52.1 residualLower52.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight52 (shearLowerRightOk residualLower52.1 residualLower52.2.1) 0 102

/-- The lower cost of the entry 52 of `v_x`. -/
theorem residualLower52_slab :
    shearLowerSlab residualLower52.1 residualLower52.2.1 = some residualLower52.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower52.1) (u := residualLower52.2.1)
    (a := 642802190971313) (b := 668556728378729514) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft52_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight52_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft53 (shearLowerLeftOk residualLower53.1 residualLower53.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight53 (shearLowerRightOk residualLower53.1 residualLower53.2.1) 0 102

/-- The lower cost of the entry 53 of `v_x`. -/
theorem residualLower53_slab :
    shearLowerSlab residualLower53.1 residualLower53.2.1 = some residualLower53.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower53.1) (u := residualLower53.2.1)
    (a := 488887238542648) (b := 575605283727520777) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft53_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight53_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft54 (shearLowerLeftOk residualLower54.1 residualLower54.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight54 (shearLowerRightOk residualLower54.1 residualLower54.2.1) 0 102

/-- The lower cost of the entry 54 of `v_x`. -/
theorem residualLower54_slab :
    shearLowerSlab residualLower54.1 residualLower54.2.1 = some residualLower54.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower54.1) (u := residualLower54.2.1)
    (a := 371553308468720) (b := 491797299051788031) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft54_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight54_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft55 (shearLowerLeftOk residualLower55.1 residualLower55.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight55 (shearLowerRightOk residualLower55.1 residualLower55.2.1) 0 102

/-- The lower cost of the entry 55 of `v_x`. -/
theorem residualLower55_slab :
    shearLowerSlab residualLower55.1 residualLower55.2.1 = some residualLower55.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower55.1) (u := residualLower55.2.1)
    (a := 282195467371304) (b := 417005175897398270) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft55_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight55_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft56 (shearLowerLeftOk residualLower56.1 residualLower56.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight56 (shearLowerRightOk residualLower56.1 residualLower56.2.1) 0 102

/-- The lower cost of the entry 56 of `v_x`. -/
theorem residualLower56_slab :
    shearLowerSlab residualLower56.1 residualLower56.2.1 = some residualLower56.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower56.1) (u := residualLower56.2.1)
    (a := 214203745690530) (b := 350937568212028538) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft56_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight56_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 100000 in
chain_steps residualLeft57 (shearLowerLeftOk residualLower57.1 residualLower57.2.1) 0 24

set_option maxRecDepth 100000 in
chain_steps residualRight57 (shearLowerRightOk residualLower57.1 residualLower57.2.1) 0 102

/-- The lower cost of the entry 57 of `v_x`. -/
theorem residualLower57_slab :
    shearLowerSlab residualLower57.1 residualLower57.2.1 = some residualLower57.2.2 :=
  (shearLowerSlab_eq_of_walks (ℓ := residualLower57.1) (u := residualLower57.2.1)
    (a := 162510149563522) (b := 293163759395167815) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualLeft57_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun k hk ↦ forall_lt_add_of_forall_range' (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      residualRight57_steps_0 k (lt_of_lt_of_eq hk (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by decide +kernel)

end HolderConstants
