/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualData.Lists
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyData
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.QRows
public import CAS.Numerics.PackedListComb

/-!
# The data lists of the lower family

The lengths and the stored sums of the data lists of the residual kernel, and the field, pressure
and table lists, read from the first row, against the energy data table and the lookups of the
pressure rows and of `Q` (one check each, `listCheckFrom`). Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics

/-- The lengths of the data lists. -/
theorem dataList_length :
    dataList0.length = 301 ∧ dataList1.length = 302 ∧ dataList2.length = 301 ∧ dataList3.length =
    300 ∧ dataList4.length = 301 ∧ dataList5.length = 301 ∧ dataList6.length = 301 := by
  decide +kernel

/-- The stored sum of source `0` is the sum of its rows. -/
theorem dataSum0_check : dataSum0 = listRowSum dataList0 := by
  decide +kernel

/-- The stored sum of source `1` is the sum of its rows. -/
theorem dataSum1_check : dataSum1 = listRowSum dataList1 := by
  decide +kernel

/-- The stored sum of source `2` is the sum of its rows. -/
theorem dataSum2_check : dataSum2 = listRowSum dataList2 := by
  decide +kernel

/-- The stored sum of source `3` is the sum of its rows. -/
theorem dataSum3_check : dataSum3 = listRowSum dataList3 := by
  decide +kernel

/-- The stored sum of source `4` is the sum of its rows. -/
theorem dataSum4_check : dataSum4 = listRowSum dataList4 := by
  decide +kernel

/-- The stored sum of source `5` is the sum of its rows. -/
theorem dataSum5_check : dataSum5 = listRowSum dataList5 := by
  decide +kernel

/-- The stored sum of source `6` is the sum of its rows. -/
theorem dataSum6_check : dataSum6 = listRowSum dataList6 := by
  decide +kernel

/-- The data list of source `0`, read from its first row, is the energy data table. -/
theorem dataList0_check :
    listCheckFrom (energyDataTable 0) (fun _ ↦ true) 0 dataList0.reverse = true := by
  decide +kernel

/-- The data list of source `1`, read from its first row, is the energy data table. -/
theorem dataList1_check :
    listCheckFrom (energyDataTable 1) (fun _ ↦ true) 0 dataList1.reverse = true := by
  decide +kernel

/-- The data list of source `2`, read from its first row, is the energy data table. -/
theorem dataList2_check :
    listCheckFrom (energyDataTable 2) (fun _ ↦ true) 0 dataList2.reverse = true := by
  decide +kernel

/-- The data list of the pressure source, read from its first row, is the lookup of the
pressure rows. -/
theorem dataList3_check :
    listCheckFrom pressureRowAt (fun _ ↦ true) 0 dataList3.reverse = true := by
  decide +kernel

/-- The data list of the component `0` of the table, read from its first row, is the
lookup `qRowAt 0`. -/
theorem dataList4_check :
    listCheckFrom (qRowAt 0) (fun _ ↦ true) 0 dataList4.reverse = true := by
  decide +kernel

/-- The data list of the component `1` of the table, read from its first row, is the
lookup `qRowAt 1`. -/
theorem dataList5_check :
    listCheckFrom (qRowAt 1) (fun _ ↦ true) 0 dataList5.reverse = true := by
  decide +kernel

/-- The data list of the component `2` of the table, read from its first row, is the
lookup `qRowAt 2`. -/
theorem dataList6_check :
    listCheckFrom (qRowAt 2) (fun _ ↦ true) 0 dataList6.reverse = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
