/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyData
public import CAS.Numerics.PackedJsonLiteral

/-!
# Energy shard of the lower family: node 278

At the node `278` the weighted Gram values of every pair of shifted fields of the lower endpoint in
each of the four program groups (`energyGroup`) are within `2^330` of `2^330` times the stored
values, and every row has square sum at most `2^342`. The stored values are the signed slots of 48
bits of one literal (`Computation/Shifted/Data/Lower/energy-shards-27.json`, the four groups of the
pairs `a ≤ b` in turn). One kernel check per group, in sequence, so that the kernel holds the rows
of one group at a time. Written by `Computation/Shifted/energy-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Determinant

/-- The stored sums of node `278`. -/
def energyShardLit278 : ℕ :=
  packed_int_literal% 48 1300
    (include_str "../../../../Computation/Shifted/Data/Lower/energy-shards-27.json") "n278"

/-- The stored sums of program group `0` at node `278`. -/
theorem energyShard278_check0 :
    (energyKernel energyDataTable).groupCheck (energyGroup 0) 278 energyShardR 330
      (energyStoredGroup energyShardLit278 0) = true := by
  decide +kernel

/-- The stored sums of program group `1` at node `278`. -/
theorem energyShard278_check1 :
    (energyKernel energyDataTable).groupCheck (energyGroup 1) 278 energyShardR 330
      (energyStoredGroup energyShardLit278 1) = true := by
  decide +kernel

/-- The stored sums of program group `2` at node `278`. -/
theorem energyShard278_check2 :
    (energyKernel energyDataTable).groupCheck (energyGroup 2) 278 energyShardR 330
      (energyStoredGroup energyShardLit278 2) = true := by
  decide +kernel

/-- The stored sums of program group `3` at node `278`. -/
theorem energyShard278_check3 :
    (energyKernel energyDataTable).groupCheck (energyGroup 3) 278 energyShardR 330
      (energyStoredGroup energyShardLit278 3) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
