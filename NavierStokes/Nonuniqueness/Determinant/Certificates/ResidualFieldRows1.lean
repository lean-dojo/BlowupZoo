/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFieldLists
public import NavierStokes.Nonuniqueness.Determinant.EnergyDataStored
public import CAS.Numerics.PackedListComb

/-!
# The stored data rows of source 1 are the energy data rows

The data list of source `1`, read from its first row, is the stored energy data row `energyDataTable
1 m` row by row (one check, `listCheckFrom`). Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored rows of source `1`, read from `resData1.reverse` starting at indices
`0 ≤ m < 302`, agree with `energyDataTable 1` row by row. -/
theorem resData1_check :
    listCheckFrom (energyDataTable 1) (fun _ ↦ true) 0 resData1.reverse = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
