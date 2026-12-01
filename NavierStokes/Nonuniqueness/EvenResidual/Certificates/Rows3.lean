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
# The stored data rows of the source 3

The data list of the source `3` (the paper pressure), read from its first row, is the packed
definition row by row with every entry at most `2 ^ 44` in absolute value (one check per hundred
rows, `listCheckFrom`), and the stored sum is the sum of the list. Written by
`Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Rows `0 ≤ m < 100` of the negated pressure coefficients, read from the reversed stored list,
agree with `evenDataFast 3 m`; all 2850 signed slots of 128 bits in each row have absolute value at
most `2^44`. -/
theorem evData3_check0 :
    listCheckFrom (evenDataFast 3) evDataGuard 0
      ((evData3.reverse.drop 0).take 100) = true := by
  decide +kernel

/-- Rows `100 ≤ m < 200` of the negated pressure coefficients, read from the reversed stored list,
agree with `evenDataFast 3 m`; all 2850 signed slots of 128 bits in each row have absolute value at
most `2^44`. -/
theorem evData3_check1 :
    listCheckFrom (evenDataFast 3) evDataGuard 100
      ((evData3.reverse.drop 100).take 100) = true := by
  decide +kernel

/-- Rows `200 ≤ m < 300` of the negated pressure coefficients, read from the reversed stored list,
agree with `evenDataFast 3 m`; all 2850 signed slots of 128 bits in each row have absolute value at
most `2^44`. -/
theorem evData3_check2 :
    listCheckFrom (evenDataFast 3) evDataGuard 200
      ((evData3.reverse.drop 200).take 100) = true := by
  decide +kernel

/-- The stored sum of the negated pressure coefficients is the sum of the packed rows in `evData3`.
-/
theorem evDataSum3_check : evDataSum3 = listRowSum evData3 := by
  decide +kernel

/-- The stored list of the negated pressure coefficients contains 300 rows. -/
theorem evData3_length : evData3.length = 300 := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
