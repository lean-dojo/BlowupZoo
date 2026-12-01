/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Data.Lists
public import NavierStokes.Nonuniqueness.EvenResidual.DataRows
public import CAS.Numerics.PackedListComb

/-!
# The stored data rows of the source 4

The data list of the source `4` (the radial component of the table), read from its first row, is the
packed definition row by row with every entry at most `2 ^ 44` in absolute value (one check per
hundred rows, `listCheckFrom`), and the stored sum is the sum of the list. Written by
`Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Rows `0 ≤ m < 100` of the radial rows of the subtracted table, read from the reversed stored
list, agree with `evenPDataFast 0 m`; all 2850 signed slots of 128 bits in each row have absolute
value at most `2^44`. -/
theorem evData4_check0 :
    listCheckFrom (evenPDataFast 0) evDataGuard 0
      ((evData4.reverse.drop 0).take 100) = true := by
  decide +kernel

/-- Rows `100 ≤ m < 200` of the radial rows of the subtracted table, read from the reversed stored
list, agree with `evenPDataFast 0 m`; all 2850 signed slots of 128 bits in each row have absolute
value at most `2^44`. -/
theorem evData4_check1 :
    listCheckFrom (evenPDataFast 0) evDataGuard 100
      ((evData4.reverse.drop 100).take 100) = true := by
  decide +kernel

/-- Rows `200 ≤ m < 300` of the radial rows of the subtracted table, read from the reversed stored
list, agree with `evenPDataFast 0 m`; all 2850 signed slots of 128 bits in each row have absolute
value at most `2^44`. -/
theorem evData4_check2 :
    listCheckFrom (evenPDataFast 0) evDataGuard 200
      ((evData4.reverse.drop 200).take 100) = true := by
  decide +kernel

/-- Rows `300 ≤ m < 301` of the radial rows of the subtracted table, read from the reversed stored
list, agree with `evenPDataFast 0 m`; all 2850 signed slots of 128 bits in each row have absolute
value at most `2^44`. -/
theorem evData4_check3 :
    listCheckFrom (evenPDataFast 0) evDataGuard 300
      ((evData4.reverse.drop 300).take 1) = true := by
  decide +kernel

/-- The stored sum of the radial rows of the subtracted table is the sum of the packed rows in
`evData4`. -/
theorem evDataSum4_check : evDataSum4 = listRowSum evData4 := by
  decide +kernel

/-- The stored list of the radial rows of the subtracted table contains 301 rows. -/
theorem evData4_length : evData4.length = 301 := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
