/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.EnergyStoredKernel
public import CAS.Numerics.PackedJsonLiteral

/-!
# Energy shard: node 160

At the node `160` the weighted Gram values of every pair of stored odd fields in each of the four
program groups (`energyGroup`) are within `2^360` of `2^360` times the stored values, and every row
has square sum at most `2^342`. The stored values are the signed slots of 48
bits of one literal (`Computation/Determinant/Data/energy-shards-16.json`, the four groups of
the pairs `a ≤ b` in turn). One kernel check per group, in sequence, so that the kernel holds the
rows of one group at a time. Written by `Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `160`. -/
def energyShardLit160 : ℕ :=
  packed_int_literal% 48 1300
    (include_str "../../../Computation/Determinant/Data/energy-shards-16.json") "n160"

/-- At node `160`, energy program group `0` has signed self-Gram values at most
`energyShardR`. For each of the `325` pairs `a ≤ b < 25`, its trapezoid-weighted Gram sum differs
from `2^360` times the stored `48`-bit signed value by at most `2^360`. -/
theorem energyShard160_check0 :
    storedEnergyKernel.groupCheck (energyGroup 0) 160 energyShardR 360
      (energyStoredGroup energyShardLit160 0) = true := by
  decide +kernel

/-- At node `160`, energy program group `1` has signed self-Gram values at most
`energyShardR`. For each of the `325` pairs `a ≤ b < 25`, its trapezoid-weighted Gram sum differs
from `2^360` times the stored `48`-bit signed value by at most `2^360`. -/
theorem energyShard160_check1 :
    storedEnergyKernel.groupCheck (energyGroup 1) 160 energyShardR 360
      (energyStoredGroup energyShardLit160 1) = true := by
  decide +kernel

/-- At node `160`, energy program group `2` has signed self-Gram values at most
`energyShardR`. For each of the `325` pairs `a ≤ b < 25`, its trapezoid-weighted Gram sum differs
from `2^360` times the stored `48`-bit signed value by at most `2^360`. -/
theorem energyShard160_check2 :
    storedEnergyKernel.groupCheck (energyGroup 2) 160 energyShardR 360
      (energyStoredGroup energyShardLit160 2) = true := by
  decide +kernel

/-- At node `160`, energy program group `3` has signed self-Gram values at most
`energyShardR`. For each of the `325` pairs `a ≤ b < 25`, its trapezoid-weighted Gram sum differs
from `2^360` times the stored `48`-bit signed value by at most `2^360`. -/
theorem energyShard160_check3 :
    storedEnergyKernel.groupCheck (energyGroup 3) 160 energyShardR 360
      (energyStoredGroup energyShardLit160 3) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
