/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.ListsCheck
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.PressureCheck0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.PressureCheck1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.PressureCheck2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.TableGuard0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.TableGuard1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.TableGuard2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualInstance

/-!
# The residual data of the upper family

The data rows of the residual kernel for the shifted fields of the upper endpoint as a
`Shifted.ResidualData family`: the field sources are the energy data rows of the family
(`isDataTable`), the pressure rows are `pressFast family`, and the rows of the subtracted table pass
the bound check. Written by `Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open Determinant (srcRows)

/-- The field sources: their data specification and their rows. -/
theorem dataSpec_field {src : ℕ} (hs : src < 3) :
    (residualKernelOf dataLists dataSums).DataSpec src ∧ ∀ {m}, m < srcRows 300 src →
      (residualKernelOf dataLists dataSums).dataRow src m = dataFast family src m := by
  interval_cases src
  · exact dataSpec_of_isDataTable isDataTable (by norm_num) dataList_length.1 dataSum0_check
      dataList0_check
  · exact dataSpec_of_isDataTable isDataTable (by norm_num) dataList_length.2.1 dataSum1_check
      dataList1_check
  · exact dataSpec_of_isDataTable isDataTable (by norm_num) dataList_length.2.2.1 dataSum2_check
      dataList2_check

/-- The pressure rows of the list are the fast pressure rows. -/
theorem dataList3_getD {m : ℕ} (hm : m < 300) :
    dataList3.reverse.getD m 0 = pressFast family m := by
  have h := (listCheckFrom_spec dataList3_check (k := m)
    (by rw [List.length_reverse, dataList_length.2.2.2.1]; exact hm)).1
  rw [Nat.zero_add] at h
  rw [h]
  rcases lt_or_ge m 100 with h1 | h1
  · simpa using pressureRow_check0 ⟨m, h1⟩
  rcases lt_or_ge m 200 with h2 | h2
  · simpa [Nat.add_sub_cancel' h1] using pressureRow_check1 ⟨m - 100, by omega⟩
  · simpa [Nat.add_sub_cancel' h2] using pressureRow_check2 ⟨m - 200, by omega⟩

/-- The pressure source: its data specification and its rows. -/
theorem dataSpec_pressure :
    (residualKernelOf dataLists dataSums).DataSpec 3 ∧ ∀ {m}, m < 300 →
      (residualKernelOf dataLists dataSums).dataRow 3 m = pressFast family m :=
  dataSpec_of_pressure dataList_length.2.2.2.1 dataSum3_check fun _ hm ↦ dataList3_getD hm

/-- **The data rows of the residual kernel of the family.** -/
def residualData : ResidualData family where
  data := dataLists
  dataSum := dataSums
  dataSpec {src} hs := by
    interval_cases src
    · exact (dataSpec_field (by norm_num)).1
    · exact (dataSpec_field (by norm_num)).1
    · exact (dataSpec_field (by norm_num)).1
    · exact dataSpec_pressure.1
    · exact dataSpec_of_guard dataList_length.2.2.2.2.1 dataSum4_check dataList4_guard
    · exact dataSpec_of_guard dataList_length.2.2.2.2.2.1 dataSum5_check dataList5_guard
    · exact dataSpec_of_guard dataList_length.2.2.2.2.2.2 dataSum6_check dataList6_guard
  dataRow_field hs _ hm := (dataSpec_field hs).2 hm
  dataRow_pressure hm := dataSpec_pressure.2 hm

end NavierStokes.Nonuniqueness.Shifted.Upper
