/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries071
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries072
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner131

/-!
# The rows 572 to 575 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `572` to `575` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0572` to `model0575` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner143_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `572` to `575`.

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

/-- The tests of the row `572` of cells pass on the stored numbers of the rows `571`,
`572`, `573`, `574`. -/
theorem model0572 :
    modelTest 572 0 1410 entries0571 entries0572 entries0573 entries0574 = true := by
  cega

/-- The tests of the row `573` of cells pass on the stored numbers of the rows `572`,
`573`, `574`, `575`. -/
theorem model0573 :
    modelTest 573 0 1410 entries0572 entries0573 entries0574 entries0575 = true := by
  cega

/-- The tests of the row `574` of cells pass on the stored numbers of the rows `573`,
`574`, `575`, `576`. -/
theorem model0574 :
    modelTest 574 0 1410 entries0573 entries0574 entries0575 entries0576 = true := by
  cega

/-- The tests of the row `575` of cells pass on the stored numbers of the rows `574`,
`575`, `576`, `577`. -/
theorem model0575 :
    modelTest 575 0 1410 entries0574 entries0575 entries0576 entries0577 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `572 ≤ j ≤ 575`. -/
theorem inner143_spec (j : ℕ) (ha : 572 ≤ j) (hb : j ≤ 575) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0571_eq entries0572_eq entries0573_eq entries0574_eq
      model0572
  · exact modelTest_of (by decide) entries0572_eq entries0573_eq entries0574_eq entries0575_eq
      model0573
  · exact modelTest_of (by decide) entries0573_eq entries0574_eq entries0575_eq entries0576_eq
      model0574
  · exact modelTest_of (by decide) entries0574_eq entries0575_eq entries0576_eq entries0577_eq
      model0575

end NavierStokes.Nonuniqueness.Exact.November.Strain
