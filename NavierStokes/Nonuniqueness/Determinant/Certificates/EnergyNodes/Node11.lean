/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.EnergyStoredKernel
public import CAS.Numerics.PackedJsonLiteral

/-!
# Energy shard: node 11

At the node `11` the weighted Gram values of every pair of stored odd fields in each of the four
program groups (`energyGroup`) are within `2^352` of `2^352` times the stored values, and every row
has square sum at most `2^342`. The stored values are the signed slots of 48
bits of one literal (`Computation/Determinant/Data/energy-shards-01.json`, the four groups of
the pairs `a ≤ b` in turn). One kernel check per group, in sequence, so that the kernel holds the
rows of one group at a time. Written by `Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `11`. -/
def energyShardLit11 : ℕ :=
  packed_int_literal% 48 1300
    (include_str "../../../Computation/Determinant/Data/energy-shards-01.json") "n011"

/-- At node `11`, energy program group `0` has signed self-Gram values at most
`energyShardR`. For each of the `325` pairs `a ≤ b < 25`, its trapezoid-weighted Gram sum differs
from `2^352` times the stored `48`-bit signed value by at most `2^352`. -/
theorem energyShard11_check0 :
    storedEnergyKernel.groupCheck (energyGroup 0) 11 energyShardR 352
      (energyStoredGroup energyShardLit11 0) = true := by
  decide +kernel

/-- At node `11`, energy program group `1` has signed self-Gram values at most
`energyShardR`. For each of the `325` pairs `a ≤ b < 25`, its trapezoid-weighted Gram sum differs
from `2^352` times the stored `48`-bit signed value by at most `2^352`. -/
theorem energyShard11_check1 :
    storedEnergyKernel.groupCheck (energyGroup 1) 11 energyShardR 352
      (energyStoredGroup energyShardLit11 1) = true := by
  decide +kernel

/-- At node `11`, energy program group `2` has signed self-Gram values at most
`energyShardR`. For each of the `325` pairs `a ≤ b < 25`, its trapezoid-weighted Gram sum differs
from `2^352` times the stored `48`-bit signed value by at most `2^352`. -/
theorem energyShard11_check2 :
    storedEnergyKernel.groupCheck (energyGroup 2) 11 energyShardR 352
      (energyStoredGroup energyShardLit11 2) = true := by
  decide +kernel

/-- At node `11`, energy program group `3` has signed self-Gram values at most
`energyShardR`. For each of the `325` pairs `a ≤ b < 25`, its trapezoid-weighted Gram sum differs
from `2^352` times the stored `48`-bit signed value by at most `2^352`. -/
theorem energyShard11_check3 :
    storedEnergyKernel.groupCheck (energyGroup 3) 11 energyShardR 352
      (energyStoredGroup energyShardLit11 3) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
