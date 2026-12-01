/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualInstance
public import NavierStokes.Nonuniqueness.Determinant.EnergyDataStored
public import NavierStokes.Nonuniqueness.Determinant.ResidualInstanceSpec

/-!
# The residual data of the stored odd fields

The data rows of the residual kernel of the route (`Determinant.residualKernel`) as a
`Shifted.ResidualData family`: the field sources are the stored energy data rows
(`Shifted.Zero.isDataTable`, with the checks `resData0_check` to `resData2_check`), the pressure
rows are `Shifted.pressFast family` (`pressData_check0` to `pressData_check2`), and the rows of the
subtracted table are those of the route (`Determinant.residualKernel_dataSpec_P`); every source has
the stored length (`resData_length`) and sum (`resDataSum0_check` to `resDataSum3_check`)
(**`residualData`**). Its rows and sums are those of the route, so its kernel is the kernel of the
route.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Zero

open CAS.Numerics Determinant

set_option linter.missingDocs true

/-- The pressure rows of the route are the fast pressure rows of the family. -/
theorem resData3_getD {m : ℕ} (hm : m < 300) :
    resData3.reverse.getD m 0 = pressFast family m := by
  have hl : m < resData3.reverse.length := by
    rw [List.length_reverse, resData_length.2.2.2.1]; exact hm
  by_cases h1 : m < 100
  · exact (getD_of_listCheckFrom_take pressData_check0 (Nat.zero_le m) (by omega) hl).1
  by_cases h2 : m < 200
  · exact (getD_of_listCheckFrom_take pressData_check1 (by omega) (by omega) hl).1
  · exact (getD_of_listCheckFrom_take pressData_check2 (by omega) (by omega) hl).1

/-- The field sources of the route: their data specification and their rows. -/
theorem dataSpec_field {src : ℕ} (hs : src < 3) :
    (residualKernelOf residualKernel.data residualKernel.dataSum).DataSpec src ∧
      ∀ {m}, m < srcRows 300 src →
        (residualKernelOf residualKernel.data residualKernel.dataSum).dataRow src m =
          dataFast family src m := by
  interval_cases src
  · exact dataSpec_of_isDataTable isDataTable (by norm_num) resData_length.1 resDataSum0_check
      resData0_check
  · exact dataSpec_of_isDataTable isDataTable (by norm_num) resData_length.2.1 resDataSum1_check
      resData1_check
  · exact dataSpec_of_isDataTable isDataTable (by norm_num) resData_length.2.2.1 resDataSum2_check
      resData2_check

/-- The pressure source of the route: its data specification and its rows. -/
theorem dataSpec_pressure :
    (residualKernelOf residualKernel.data residualKernel.dataSum).DataSpec 3 ∧ ∀ {m}, m < 300 →
      (residualKernelOf residualKernel.data residualKernel.dataSum).dataRow 3 m =
        pressFast family m :=
  dataSpec_of_pressure resData_length.2.2.2.1 resDataSum3_check fun _ hm ↦ resData3_getD hm

/-- **The data rows of the residual kernel of the route.** -/
def residualData : ResidualData family where
  data := residualKernel.data
  dataSum := residualKernel.dataSum
  dataSpec {src} hs := by
    interval_cases src
    · exact (dataSpec_field (by norm_num)).1
    · exact (dataSpec_field (by norm_num)).1
    · exact (dataSpec_field (by norm_num)).1
    · exact dataSpec_pressure.1
    · exact residualKernel_dataSpec_P (k := 0) (by norm_num)
    · exact residualKernel_dataSpec_P (k := 1) (by norm_num)
    · exact residualKernel_dataSpec_P (k := 2) (by norm_num)
  dataRow_field hs _ hm := (dataSpec_field hs).2 hm
  dataRow_pressure hm := dataSpec_pressure.2 hm

end NavierStokes.Nonuniqueness.Shifted.Zero
