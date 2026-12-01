/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyData
public import CAS.Numerics.PackedJsonLiteral

/-!
# Energy shard of the lower family: node 270

At the node `270` the weighted Gram values of every pair of shifted fields of the lower endpoint in
each of the four program groups (`energyGroup`) are within `2^333` of `2^333` times the stored
values, and every row has square sum at most `2^342`. The stored values are the signed slots of 48
bits of one literal (`Computation/Shifted/Data/Lower/energy-shards-27.json`, the four groups of the
pairs `a ≤ b` in turn). One kernel check per group, in sequence, so that the kernel holds the rows
of one group at a time. Written by `Computation/Shifted/energy-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Determinant

/-- The stored sums of node `270`. -/
def energyShardLit270 : ℕ :=
  packed_int_literal% 48 1300
    (include_str "../../../../Computation/Shifted/Data/Lower/energy-shards-27.json") "n270"

/-- The stored sums of program group `0` at node `270`. -/
theorem energyShard270_check0 :
    (energyKernel energyDataTable).groupCheck (energyGroup 0) 270 energyShardR 333
      (energyStoredGroup energyShardLit270 0) = true := by
  decide +kernel

/-- The stored sums of program group `1` at node `270`. -/
theorem energyShard270_check1 :
    (energyKernel energyDataTable).groupCheck (energyGroup 1) 270 energyShardR 333
      (energyStoredGroup energyShardLit270 1) = true := by
  decide +kernel

/-- The stored sums of program group `2` at node `270`. -/
theorem energyShard270_check2 :
    (energyKernel energyDataTable).groupCheck (energyGroup 2) 270 energyShardR 333
      (energyStoredGroup energyShardLit270 2) = true := by
  decide +kernel

/-- The stored sums of program group `3` at node `270`. -/
theorem energyShard270_check3 :
    (energyKernel energyDataTable).groupCheck (energyGroup 3) 270 energyShardR 333
      (energyStoredGroup energyShardLit270 3) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
