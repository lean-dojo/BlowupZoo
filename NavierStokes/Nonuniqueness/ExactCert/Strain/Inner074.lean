/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries036
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries037
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner062

/-!
# The rows 296 to 299 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `296` to `299` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0296` to `model0299` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner074_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `296` to `299`.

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

/-- The tests of the row `296` of cells pass on the stored numbers of the rows `295`,
`296`, `297`, `298`. -/
theorem model0296 :
    modelTest 296 0 1410 entries0295 entries0296 entries0297 entries0298 = true := by
  cega

/-- The tests of the row `297` of cells pass on the stored numbers of the rows `296`,
`297`, `298`, `299`. -/
theorem model0297 :
    modelTest 297 0 1410 entries0296 entries0297 entries0298 entries0299 = true := by
  cega

/-- The tests of the row `298` of cells pass on the stored numbers of the rows `297`,
`298`, `299`, `300`. -/
theorem model0298 :
    modelTest 298 0 1410 entries0297 entries0298 entries0299 entries0300 = true := by
  cega

/-- The tests of the row `299` of cells pass on the stored numbers of the rows `298`,
`299`, `300`, `301`. -/
theorem model0299 :
    modelTest 299 0 1410 entries0298 entries0299 entries0300 entries0301 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `296 ≤ j ≤ 299`. -/
theorem inner074_spec (j : ℕ) (ha : 296 ≤ j) (hb : j ≤ 299) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0295_eq entries0296_eq entries0297_eq entries0298_eq
      model0296
  · exact modelTest_of (by decide) entries0296_eq entries0297_eq entries0298_eq entries0299_eq
      model0297
  · exact modelTest_of (by decide) entries0297_eq entries0298_eq entries0299_eq entries0300_eq
      model0298
  · exact modelTest_of (by decide) entries0298_eq entries0299_eq entries0300_eq entries0301_eq
      model0299

end NavierStokes.Nonuniqueness.Exact.November.Strain
