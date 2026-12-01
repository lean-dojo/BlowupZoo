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
# The stored data rows of the source 1

The data list of the source `1` (the doubled polar stencil), read from its first row, is the packed
definition row by row with every entry at most `2 ^ 44` in absolute value (one check per hundred
rows, `listCheckFrom`), and the stored sum is the sum of the list. Written by
`Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Rows `0 ≤ m < 100` of the doubled polar stencil, read from the reversed stored list, agree with
`evenDataFast 1 m`; all 2850 signed slots of 128 bits in each row have absolute value at most
`2^44`. -/
theorem evData1_check0 :
    listCheckFrom (evenDataFast 1) evDataGuard 0
      ((evData1.reverse.drop 0).take 100) = true := by
  decide +kernel

/-- Rows `100 ≤ m < 200` of the doubled polar stencil, read from the reversed stored list, agree
with `evenDataFast 1 m`; all 2850 signed slots of 128 bits in each row have absolute value at most
`2^44`. -/
theorem evData1_check1 :
    listCheckFrom (evenDataFast 1) evDataGuard 100
      ((evData1.reverse.drop 100).take 100) = true := by
  decide +kernel

/-- Rows `200 ≤ m < 300` of the doubled polar stencil, read from the reversed stored list, agree
with `evenDataFast 1 m`; all 2850 signed slots of 128 bits in each row have absolute value at most
`2^44`. -/
theorem evData1_check2 :
    listCheckFrom (evenDataFast 1) evDataGuard 200
      ((evData1.reverse.drop 200).take 100) = true := by
  decide +kernel

/-- Rows `300 ≤ m < 301` of the doubled polar stencil, read from the reversed stored list, agree
with `evenDataFast 1 m`; all 2850 signed slots of 128 bits in each row have absolute value at most
`2^44`. -/
theorem evData1_check3 :
    listCheckFrom (evenDataFast 1) evDataGuard 300
      ((evData1.reverse.drop 300).take 1) = true := by
  decide +kernel

/-- The stored sum of the doubled polar stencil is the sum of the packed rows in `evData1`. -/
theorem evDataSum1_check : evDataSum1 = listRowSum evData1 := by
  decide +kernel

/-- The stored list of the doubled polar stencil contains 301 rows. -/
theorem evData1_length : evData1.length = 301 := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
