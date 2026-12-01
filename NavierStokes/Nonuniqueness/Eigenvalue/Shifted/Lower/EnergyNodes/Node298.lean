/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyData
public import CAS.Numerics.PackedJsonLiteral

/-!
# Energy shard of the lower family: node 298

At the node `298` the weighted Gram values of every pair of shifted fields of the lower endpoint in
each of the four program groups (`energyGroup`) are within `2^323` of `2^323` times the stored
values, and every row has square sum at most `2^342`. The stored values are the signed slots of 48
bits of one literal (`Computation/Shifted/Data/Lower/energy-shards-29.json`, the four groups of the
pairs `a ≤ b` in turn). One kernel check per group, in sequence, so that the kernel holds the rows
of one group at a time. Written by `Computation/Shifted/energy-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Determinant

/-- The stored sums of node `298`. -/
def energyShardLit298 : ℕ :=
  packed_int_literal% 48 1300
    (include_str "../../../../Computation/Shifted/Data/Lower/energy-shards-29.json") "n298"

/-- The stored sums of program group `0` at node `298`. -/
theorem energyShard298_check0 :
    (energyKernel energyDataTable).groupCheck (energyGroup 0) 298 energyShardR 323
      (energyStoredGroup energyShardLit298 0) = true := by
  decide +kernel

/-- The stored sums of program group `1` at node `298`. -/
theorem energyShard298_check1 :
    (energyKernel energyDataTable).groupCheck (energyGroup 1) 298 energyShardR 323
      (energyStoredGroup energyShardLit298 1) = true := by
  decide +kernel

/-- The stored sums of program group `2` at node `298`. -/
theorem energyShard298_check2 :
    (energyKernel energyDataTable).groupCheck (energyGroup 2) 298 energyShardR 323
      (energyStoredGroup energyShardLit298 2) = true := by
  decide +kernel

/-- The stored sums of program group `3` at node `298`. -/
theorem energyShard298_check3 :
    (energyKernel energyDataTable).groupCheck (energyGroup 3) 298 energyShardR 323
      (energyStoredGroup energyShardLit298 3) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
