/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.EnergyStoredKernel
public import CAS.Numerics.PackedJsonLiteral

/-!
# Energy shard: node 161

At the node `161` the weighted Gram values of every pair of stored odd fields in each of the four
program groups (`energyGroup`) are within `2^359` of `2^359` times the stored values, and every row
has square sum at most `2^342`. The stored values are the signed slots of 48
bits of one literal (`Computation/Determinant/Data/energy-shards-16.json`, the four groups of
the pairs `a ≤ b` in turn). One kernel check per group, in sequence, so that the kernel holds the
rows of one group at a time. Written by `Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `161`. -/
def energyShardLit161 : ℕ :=
  packed_int_literal% 48 1300
    (include_str "../../../Computation/Determinant/Data/energy-shards-16.json") "n161"

/-- At node `161`, energy program group `0` has signed self-Gram values at most
`energyShardR`. For each of the `325` pairs `a ≤ b < 25`, its trapezoid-weighted Gram sum differs
from `2^359` times the stored `48`-bit signed value by at most `2^359`. -/
theorem energyShard161_check0 :
    storedEnergyKernel.groupCheck (energyGroup 0) 161 energyShardR 359
      (energyStoredGroup energyShardLit161 0) = true := by
  decide +kernel

/-- At node `161`, energy program group `1` has signed self-Gram values at most
`energyShardR`. For each of the `325` pairs `a ≤ b < 25`, its trapezoid-weighted Gram sum differs
from `2^359` times the stored `48`-bit signed value by at most `2^359`. -/
theorem energyShard161_check1 :
    storedEnergyKernel.groupCheck (energyGroup 1) 161 energyShardR 359
      (energyStoredGroup energyShardLit161 1) = true := by
  decide +kernel

/-- At node `161`, energy program group `2` has signed self-Gram values at most
`energyShardR`. For each of the `325` pairs `a ≤ b < 25`, its trapezoid-weighted Gram sum differs
from `2^359` times the stored `48`-bit signed value by at most `2^359`. -/
theorem energyShard161_check2 :
    storedEnergyKernel.groupCheck (energyGroup 2) 161 energyShardR 359
      (energyStoredGroup energyShardLit161 2) = true := by
  decide +kernel

/-- At node `161`, energy program group `3` has signed self-Gram values at most
`energyShardR`. For each of the `325` pairs `a ≤ b < 25`, its trapezoid-weighted Gram sum differs
from `2^359` times the stored `48`-bit signed value by at most `2^359`. -/
theorem energyShard161_check3 :
    storedEnergyKernel.groupCheck (energyGroup 3) 161 energyShardR 359
      (energyStoredGroup energyShardLit161 3) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
