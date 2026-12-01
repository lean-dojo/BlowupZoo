/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries069
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries070
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner127

/-!
# The rows 556 to 559 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `556` to `559` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0556` to `model0559` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner139_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `556` to `559`.

## Relations

The test is `modelTest` of `Strain/InnerNodes.lean`, and the stored numbers are those of the
`Entries` modules. `InnerRows.lean` joins the rows.

## What stays open

Nothing beyond the tests.

Written by `Computation/Exact/generate-strain-inner.py`; do not edit.
-/

@[expose] public section

-- The kernel checks the declarations one after the other, so that it releases its work on a row
-- before the next row.
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November.Strain

/-- The tests of the row `556` of cells pass on the stored numbers of the rows `555`,
`556`, `557`, `558`. -/
theorem model0556 :
    modelTest 556 0 1410 entries0555 entries0556 entries0557 entries0558 = true := by
  cega

/-- The tests of the row `557` of cells pass on the stored numbers of the rows `556`,
`557`, `558`, `559`. -/
theorem model0557 :
    modelTest 557 0 1410 entries0556 entries0557 entries0558 entries0559 = true := by
  cega

/-- The tests of the row `558` of cells pass on the stored numbers of the rows `557`,
`558`, `559`, `560`. -/
theorem model0558 :
    modelTest 558 0 1410 entries0557 entries0558 entries0559 entries0560 = true := by
  cega

/-- The tests of the row `559` of cells pass on the stored numbers of the rows `558`,
`559`, `560`, `561`. -/
theorem model0559 :
    modelTest 559 0 1410 entries0558 entries0559 entries0560 entries0561 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `556 ≤ j ≤ 559`. -/
theorem inner139_spec (j : ℕ) (ha : 556 ≤ j) (hb : j ≤ 559) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0555_eq entries0556_eq entries0557_eq entries0558_eq
      model0556
  · exact modelTest_of (by decide) entries0556_eq entries0557_eq entries0558_eq entries0559_eq
      model0557
  · exact modelTest_of (by decide) entries0557_eq entries0558_eq entries0559_eq entries0560_eq
      model0558
  · exact modelTest_of (by decide) entries0558_eq entries0559_eq entries0560_eq entries0561_eq
      model0559

end NavierStokes.Nonuniqueness.Exact.November.Strain
