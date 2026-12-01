/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.EnergyStoredKernel
public import CAS.Numerics.PackedJsonLiteral

/-!
# Energy shard: node 22

At the node `22` the weighted Gram values of every pair of stored odd fields in each of the four
program groups (`energyGroup`) are within `2^355` of `2^355` times the stored values, and every row
has square sum at most `2^342`. The stored values are the signed slots of 48
bits of one literal (`Computation/Determinant/Data/energy-shards-02.json`, the four groups of
the pairs `a ≤ b` in turn). One kernel check per group, in sequence, so that the kernel holds the
rows of one group at a time. Written by `Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `22`. -/
def energyShardLit22 : ℕ :=
  packed_int_literal% 48 1300
    (include_str "../../../Computation/Determinant/Data/energy-shards-02.json") "n022"

/-- At node `22`, energy program group `0` has signed self-Gram values at most
`energyShardR`. For each of the `325` pairs `a ≤ b < 25`, its trapezoid-weighted Gram sum differs
from `2^355` times the stored `48`-bit signed value by at most `2^355`. -/
theorem energyShard22_check0 :
    storedEnergyKernel.groupCheck (energyGroup 0) 22 energyShardR 355
      (energyStoredGroup energyShardLit22 0) = true := by
  decide +kernel

/-- At node `22`, energy program group `1` has signed self-Gram values at most
`energyShardR`. For each of the `325` pairs `a ≤ b < 25`, its trapezoid-weighted Gram sum differs
from `2^355` times the stored `48`-bit signed value by at most `2^355`. -/
theorem energyShard22_check1 :
    storedEnergyKernel.groupCheck (energyGroup 1) 22 energyShardR 355
      (energyStoredGroup energyShardLit22 1) = true := by
  decide +kernel

/-- At node `22`, energy program group `2` has signed self-Gram values at most
`energyShardR`. For each of the `325` pairs `a ≤ b < 25`, its trapezoid-weighted Gram sum differs
from `2^355` times the stored `48`-bit signed value by at most `2^355`. -/
theorem energyShard22_check2 :
    storedEnergyKernel.groupCheck (energyGroup 2) 22 energyShardR 355
      (energyStoredGroup energyShardLit22 2) = true := by
  decide +kernel

/-- At node `22`, energy program group `3` has signed self-Gram values at most
`energyShardR`. For each of the `325` pairs `a ≤ b < 25`, its trapezoid-weighted Gram sum differs
from `2^355` times the stored `48`-bit signed value by at most `2^355`. -/
theorem energyShard22_check3 :
    storedEnergyKernel.groupCheck (energyGroup 3) 22 energyShardR 355
      (energyStoredGroup energyShardLit22 3) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
