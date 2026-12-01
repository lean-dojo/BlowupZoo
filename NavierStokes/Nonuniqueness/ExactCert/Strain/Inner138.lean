/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries068
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries069
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner126

/-!
# The rows 552 to 555 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `552` to `555` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0552` to `model0555` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner138_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `552` to `555`.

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

/-- The tests of the row `552` of cells pass on the stored numbers of the rows `551`,
`552`, `553`, `554`. -/
theorem model0552 :
    modelTest 552 0 1410 entries0551 entries0552 entries0553 entries0554 = true := by
  cega

/-- The tests of the row `553` of cells pass on the stored numbers of the rows `552`,
`553`, `554`, `555`. -/
theorem model0553 :
    modelTest 553 0 1410 entries0552 entries0553 entries0554 entries0555 = true := by
  cega

/-- The tests of the row `554` of cells pass on the stored numbers of the rows `553`,
`554`, `555`, `556`. -/
theorem model0554 :
    modelTest 554 0 1410 entries0553 entries0554 entries0555 entries0556 = true := by
  cega

/-- The tests of the row `555` of cells pass on the stored numbers of the rows `554`,
`555`, `556`, `557`. -/
theorem model0555 :
    modelTest 555 0 1410 entries0554 entries0555 entries0556 entries0557 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `552 ≤ j ≤ 555`. -/
theorem inner138_spec (j : ℕ) (ha : 552 ≤ j) (hb : j ≤ 555) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0551_eq entries0552_eq entries0553_eq entries0554_eq
      model0552
  · exact modelTest_of (by decide) entries0552_eq entries0553_eq entries0554_eq entries0555_eq
      model0553
  · exact modelTest_of (by decide) entries0553_eq entries0554_eq entries0555_eq entries0556_eq
      model0554
  · exact modelTest_of (by decide) entries0554_eq entries0555_eq entries0556_eq entries0557_eq
      model0555

end NavierStokes.Nonuniqueness.Exact.November.Strain
