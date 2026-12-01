/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.EnergyData0
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Determinant.Data.EnergyData0 -- shake: keep

/-!
# The stored data rows of source 0, rows 201 to 300

Every stored data row of source `0` in this range is `Shifted.dataFast Shifted.Zero.family` and
passes the bound check `dataGuard` (every entry at most `2 ^ 44` in absolute value). Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- For data source `0` and rows `201 ≤ m < 301`, the stored rows agree with
`Shifted.dataFast Shifted.Zero.family 0 m` and satisfy `dataGuard`: adding the `2^44`
slot offset leaves guard bits `45` through `127` equal to the top bit in every `128`-bit slot.
Each row contains `25 * 150` slots, indexed by the field and angular index. -/
theorem energyData0_check2 (j : Fin 100) :
    energyData0At (201 + j) = Shifted.dataFast Shifted.Zero.family 0 (201 + j) ∧
      dataGuard (energyData0At (201 + j)) = true := by
  revert j
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Determinant
