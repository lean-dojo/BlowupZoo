/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyData.Rows1
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyData.Rows1 -- shake: keep

/-!
# The data rows of the upper family, source 1, rows 101 to 201

Every stored data row of source `1` in this range is `dataFast family` and passes the bound check
`dataGuard` (every entry at most `2 ^ 44` in absolute value). Written by
`Computation/Shifted/energy-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (dataGuard)

/-- The data rows `101` to `201` of source `1` are the fast rows and pass the bound
check. -/
theorem energyData1_check1 (j : Fin 101) :
    energyData1At (101 + j) = dataFast family 1 (101 + j) ∧
      dataGuard (energyData1At (101 + j)) = true := by
  revert j
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Shifted.Upper
