/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyData0Part0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyData0Part1
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyData0Part2
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyData1Part0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyData1Part1
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyData1Part2
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyData2Part0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyData2Part1
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyData2Part2

/-!
# The stored data rows of the energy kernel

`energyDataTable src m` is the stored packed data row of source `src < 3` and radial index
`m < srcRows 300 src` (the 25 stored odd fields side by side, slot `150 a + l` of 128 bits at the
precision `2^37`, `Data.EnergyData*`), and the zero row otherwise. The stored rows are the fast rows
`Shifted.dataFast Shifted.Zero.family` and pass the bound check (`Certificates.EnergyData*`), so
they hold the data of the family of the stored fields (**`Shifted.Zero.isDataTable`**).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored data rows: the rows of the three sources, the zero row outside. -/
def energyDataTable : ℕ → ℕ → ℕ := Shifted.dataTable energyData0At energyData1At energyData2At

end NavierStokes.Nonuniqueness.Determinant

namespace NavierStokes.Nonuniqueness.Shifted.Zero

open Determinant

/-- **The stored data rows hold the data of the family of the stored fields.** -/
theorem isDataTable : IsDataTable family energyDataTable :=
  isDataTable_dataTable
    (fun m hm ↦ by
      rcases lt_or_ge m 101 with h | h
      · exact dataRow_of_part energyData0_check0 (by omega) (by omega)
      rcases lt_or_ge m 201 with h | h
      · exact dataRow_of_part energyData0_check1 (by omega) (by omega)
      exact dataRow_of_part energyData0_check2 (by omega) (by omega))
    (fun m hm ↦ by
      rcases lt_or_ge m 101 with h | h
      · exact dataRow_of_part energyData1_check0 (by omega) (by omega)
      rcases lt_or_ge m 202 with h | h
      · exact dataRow_of_part energyData1_check1 (by omega) (by omega)
      exact dataRow_of_part energyData1_check2 (by omega) (by omega))
    (fun m hm ↦ by
      rcases lt_or_ge m 101 with h | h
      · exact dataRow_of_part energyData2_check0 (by omega) (by omega)
      rcases lt_or_ge m 201 with h | h
      · exact dataRow_of_part energyData2_check1 (by omega) (by omega)
      exact dataRow_of_part energyData2_check2 (by omega) (by omega))

end NavierStokes.Nonuniqueness.Shifted.Zero
