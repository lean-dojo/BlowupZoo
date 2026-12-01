/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyData.Rows0
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyData.Rows0 -- shake: keep

/-!
# The data rows of the lower family, source 0, rows 101 to 200

Every stored data row of source `0` in this range is `dataFast family` and passes the bound check
`dataGuard` (every entry at most `2 ^ 44` in absolute value). Written by
`Computation/Shifted/energy-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (dataGuard)

/-- The data rows `101` to `200` of source `0` are the fast rows and pass the bound
check. -/
theorem energyData0_check1 (j : Fin 100) :
    energyData0At (101 + j) = dataFast family 0 (101 + j) ∧
      dataGuard (energyData0At (101 + j)) = true := by
  revert j
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Shifted.Lower
