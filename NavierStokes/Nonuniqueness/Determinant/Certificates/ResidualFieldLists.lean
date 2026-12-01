/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFieldLists
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualPressureData
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.Family
public import CAS.Numerics.PackedListComb

/-!
# The stored pressure rows and the data sums

Every stored pressure row is its packed definition with entries at most `2 ^ 44` in absolute
value (one check per hundred rows, `listCheckFrom`), and the stored sums of the four data lists
are their sums. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Pressure rows `0 ≤ m < 100`, read from `resData3.reverse`, agree with
`Shifted.pressFast Shifted.Zero.family m` and satisfy `dataGuard`. -/
theorem pressData_check0 :
    listCheckFrom (Shifted.pressFast Shifted.Zero.family) dataGuard 0
      ((resData3.reverse.drop 0).take 100) = true := by
  decide +kernel

/-- Pressure rows `100 ≤ m < 200`, read from `resData3.reverse`, agree with
`Shifted.pressFast Shifted.Zero.family m` and satisfy `dataGuard`. -/
theorem pressData_check1 :
    listCheckFrom (Shifted.pressFast Shifted.Zero.family) dataGuard 100
      ((resData3.reverse.drop 100).take 100) = true := by
  decide +kernel

/-- Pressure rows `200 ≤ m < 300`, read from `resData3.reverse`, agree with
`Shifted.pressFast Shifted.Zero.family m` and satisfy `dataGuard`. -/
theorem pressData_check2 :
    listCheckFrom (Shifted.pressFast Shifted.Zero.family) dataGuard 200
      ((resData3.reverse.drop 200).take 100) = true := by
  decide +kernel

/-- The stored sum of source `0` equals the packed row sum of `resData0`. -/
theorem resDataSum0_check : resDataSum0 = listRowSum resData0 := by
  decide +kernel

/-- The stored sum of source `1` equals the packed row sum of `resData1`. -/
theorem resDataSum1_check : resDataSum1 = listRowSum resData1 := by
  decide +kernel

/-- The stored sum of source `2` equals the packed row sum of `resData2`. -/
theorem resDataSum2_check : resDataSum2 = listRowSum resData2 := by
  decide +kernel

/-- The stored sum of source `3` equals the packed row sum of `resData3`. -/
theorem resDataSum3_check : resDataSum3 = listRowSum resData3 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
