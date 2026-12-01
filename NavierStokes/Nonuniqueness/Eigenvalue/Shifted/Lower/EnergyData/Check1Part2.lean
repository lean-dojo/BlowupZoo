/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyData.Rows1
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyData.Rows1 -- shake: keep

/-!
# The data rows of the lower family, source 1, rows 202 to 301

Every stored data row of source `1` in this range is `dataFast family` and passes the bound check
`dataGuard` (every entry at most `2 ^ 44` in absolute value). Written by
`Computation/Shifted/energy-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (dataGuard)

/-- The data rows `202` to `301` of source `1` are the fast rows and pass the bound
check. -/
theorem energyData1_check2 (j : Fin 100) :
    energyData1At (202 + j) = dataFast family 1 (202 + j) ∧
      dataGuard (energyData1At (202 + j)) = true := by
  revert j
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Shifted.Lower
