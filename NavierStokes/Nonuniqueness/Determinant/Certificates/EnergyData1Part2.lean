/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.EnergyData1
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Determinant.Data.EnergyData1 -- shake: keep

/-!
# The stored data rows of source 1, rows 202 to 301

Every stored data row of source `1` in this range is `Shifted.dataFast Shifted.Zero.family` and
passes the bound check `dataGuard` (every entry at most `2 ^ 44` in absolute value). Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- For data source `1` and rows `202 ≤ m < 302`, the stored rows agree with
`Shifted.dataFast Shifted.Zero.family 1 m` and satisfy `dataGuard`: adding the `2^44`
slot offset leaves guard bits `45` through `127` equal to the top bit in every `128`-bit slot.
Each row contains `25 * 150` slots, indexed by the field and angular index. -/
theorem energyData1_check2 (j : Fin 100) :
    energyData1At (202 + j) = Shifted.dataFast Shifted.Zero.family 1 (202 + j) ∧
      dataGuard (energyData1At (202 + j)) = true := by
  revert j
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Determinant
