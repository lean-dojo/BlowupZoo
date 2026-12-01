/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyData.Rows0
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyData.Rows0 -- shake: keep

/-!
# The data rows of the upper family, source 0, rows 201 to 300

Every stored data row of source `0` in this range is `dataFast family` and passes the bound check
`dataGuard` (every entry at most `2 ^ 44` in absolute value). Written by
`Computation/Shifted/energy-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (dataGuard)

/-- The data rows `201` to `300` of source `0` are the fast rows and pass the bound
check. -/
theorem energyData0_check2 (j : Fin 100) :
    energyData0At (201 + j) = dataFast family 0 (201 + j) ∧
      dataGuard (energyData0At (201 + j)) = true := by
  revert j
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Shifted.Upper
