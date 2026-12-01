/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries100
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries101
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner189

/-!
# The rows 804 to 807 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `804` to `807` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0804` to `model0807` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner201_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `804` to `807`.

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

/-- The tests of the row `804` of cells pass on the stored numbers of the rows `803`,
`804`, `805`, `806`. -/
theorem model0804 :
    modelTest 804 0 1410 entries0803 entries0804 entries0805 entries0806 = true := by
  cega

/-- The tests of the row `805` of cells pass on the stored numbers of the rows `804`,
`805`, `806`, `807`. -/
theorem model0805 :
    modelTest 805 0 1410 entries0804 entries0805 entries0806 entries0807 = true := by
  cega

/-- The tests of the row `806` of cells pass on the stored numbers of the rows `805`,
`806`, `807`, `808`. -/
theorem model0806 :
    modelTest 806 0 1410 entries0805 entries0806 entries0807 entries0808 = true := by
  cega

/-- The tests of the row `807` of cells pass on the stored numbers of the rows `806`,
`807`, `808`, `809`. -/
theorem model0807 :
    modelTest 807 0 1410 entries0806 entries0807 entries0808 entries0809 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `804 ≤ j ≤ 807`. -/
theorem inner201_spec (j : ℕ) (ha : 804 ≤ j) (hb : j ≤ 807) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0803_eq entries0804_eq entries0805_eq entries0806_eq
      model0804
  · exact modelTest_of (by decide) entries0804_eq entries0805_eq entries0806_eq entries0807_eq
      model0805
  · exact modelTest_of (by decide) entries0805_eq entries0806_eq entries0807_eq entries0808_eq
      model0806
  · exact modelTest_of (by decide) entries0806_eq entries0807_eq entries0808_eq entries0809_eq
      model0807

end NavierStokes.Nonuniqueness.Exact.November.Strain
