/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows2Part4Sub0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows2Part4Sub1
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyRows2Part4Sub2

/-!
# The stored angular rows of family 2, indices 120 to 149

Every stored row of family `2` in this range is its packed definition, every entry is at most
`2 ^ 72` in absolute value and the absolute values sum to at most `301 * 2 ^ 64`,
collected from the checks of 3 sub-ranges of 10 indices.
Written by `Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- For energy family `2` and angular indices `120 ≤ l < 150`, the stored rows equal
`energyRowPack` with `601` slots of `496` bits at scale `2^64`. Every integer entry has absolute
value at most `2^72`, and their absolute values sum to at most `301 * 2^64`. -/
theorem energyRows2_check4 (j : Fin 30) :
    energyRows2At (120 + j) = energyRowPack 496 150 64 2 (120 + j) ∧
      energyRowBound 150 64 (2 ^ 72) (301 * 2 ^ 64) 2 (120 + j) = true := by
  by_cases h0 : j.val < 10
  · exact energyRows2_check4_sub0 j (by omega) h0
  by_cases h1 : j.val < 20
  · exact energyRows2_check4_sub1 j (by omega) h1
  · exact energyRows2_check4_sub2 j (by omega) (by omega)

end NavierStokes.Nonuniqueness.Determinant
