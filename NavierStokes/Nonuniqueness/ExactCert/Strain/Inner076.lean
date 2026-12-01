/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries037
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries038
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner064

/-!
# The rows 304 to 307 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `304` to `307` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0304` to `model0307` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner076_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `304` to `307`.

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

/-- The tests of the row `304` of cells pass on the stored numbers of the rows `303`,
`304`, `305`, `306`. -/
theorem model0304 :
    modelTest 304 0 1410 entries0303 entries0304 entries0305 entries0306 = true := by
  cega

/-- The tests of the row `305` of cells pass on the stored numbers of the rows `304`,
`305`, `306`, `307`. -/
theorem model0305 :
    modelTest 305 0 1410 entries0304 entries0305 entries0306 entries0307 = true := by
  cega

/-- The tests of the row `306` of cells pass on the stored numbers of the rows `305`,
`306`, `307`, `308`. -/
theorem model0306 :
    modelTest 306 0 1410 entries0305 entries0306 entries0307 entries0308 = true := by
  cega

/-- The tests of the row `307` of cells pass on the stored numbers of the rows `306`,
`307`, `308`, `309`. -/
theorem model0307 :
    modelTest 307 0 1410 entries0306 entries0307 entries0308 entries0309 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `304 ≤ j ≤ 307`. -/
theorem inner076_spec (j : ℕ) (ha : 304 ≤ j) (hb : j ≤ 307) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0303_eq entries0304_eq entries0305_eq entries0306_eq
      model0304
  · exact modelTest_of (by decide) entries0304_eq entries0305_eq entries0306_eq entries0307_eq
      model0305
  · exact modelTest_of (by decide) entries0305_eq entries0306_eq entries0307_eq entries0308_eq
      model0306
  · exact modelTest_of (by decide) entries0306_eq entries0307_eq entries0308_eq entries0309_eq
      model0307

end NavierStokes.Nonuniqueness.Exact.November.Strain
