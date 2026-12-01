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
# The stored data rows of source 0 are the energy data rows

The data list of source `0`, read from its first row, is the stored energy data row `energyDataTable
0 m` row by row (one check, `listCheckFrom`). Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored rows of source `0`, read from `resData0.reverse` starting at indices
`0 ≤ m < 301`, agree with `energyDataTable 0` row by row. -/
theorem resData0_check :
    listCheckFrom (energyDataTable 0) (fun _ ↦ true) 0 resData0.reverse = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
