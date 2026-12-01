/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyData
public import CAS.Numerics.PackedJsonLiteral

/-!
# Energy shard of the upper family: node 216

At the node `216` the weighted Gram values of every pair of shifted fields of the upper endpoint in
each of the four program groups (`energyGroup`) are within `2^346` of `2^346` times the stored
values, and every row has square sum at most `2^342`. The stored values are the signed slots of 48
bits of one literal (`Computation/Shifted/Data/Upper/energy-shards-21.json`, the four groups of the
pairs `a ≤ b` in turn). One kernel check per group, in sequence, so that the kernel holds the rows
of one group at a time. Written by `Computation/Shifted/energy-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Determinant

/-- The stored sums of node `216`. -/
def energyShardLit216 : ℕ :=
  packed_int_literal% 48 1300
    (include_str "../../../../Computation/Shifted/Data/Upper/energy-shards-21.json") "n216"

/-- The stored sums of program group `0` at node `216`. -/
theorem energyShard216_check0 :
    (energyKernel energyDataTable).groupCheck (energyGroup 0) 216 energyShardR 346
      (energyStoredGroup energyShardLit216 0) = true := by
  decide +kernel

/-- The stored sums of program group `1` at node `216`. -/
theorem energyShard216_check1 :
    (energyKernel energyDataTable).groupCheck (energyGroup 1) 216 energyShardR 346
      (energyStoredGroup energyShardLit216 1) = true := by
  decide +kernel

/-- The stored sums of program group `2` at node `216`. -/
theorem energyShard216_check2 :
    (energyKernel energyDataTable).groupCheck (energyGroup 2) 216 energyShardR 346
      (energyStoredGroup energyShardLit216 2) = true := by
  decide +kernel

/-- The stored sums of program group `3` at node `216`. -/
theorem energyShard216_check3 :
    (energyKernel energyDataTable).groupCheck (energyGroup 3) 216 energyShardR 346
      (energyStoredGroup energyShardLit216 3) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
