/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyData.Check0Part0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyData.Check0Part1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyData.Check0Part2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyData.Check1Part0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyData.Check1Part1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyData.Check1Part2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyData.Check2Part0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyData.Check2Part1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyData.Check2Part2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyKernel

/-!
# The energy data rows of the lower family

`energyDataTable` is the data rows of the energy kernel for the shifted fields of the lower
endpoint: the stored rows of the three sources (`EnergyData.Rows*`), checked against
`dataFast family` with the bound check (`EnergyData.Check*`), and the zero row outside;
`isDataTable` is the hypothesis of `Shifted.energyKernel_sound`. Written by
`Computation/Shifted/energy-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

/-- The data rows of the energy kernel of the family. -/
def energyDataTable : ℕ → ℕ → ℕ := dataTable energyData0At energyData1At energyData2At

/-- The data rows hold the data of the family. -/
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

end NavierStokes.Nonuniqueness.Shifted.Lower
