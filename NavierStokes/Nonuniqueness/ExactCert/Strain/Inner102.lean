/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries050
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries051
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner090

/-!
# The rows 408 to 411 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `408` to `411` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0408` to `model0411` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner102_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `408` to `411`.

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

/-- The tests of the row `408` of cells pass on the stored numbers of the rows `407`,
`408`, `409`, `410`. -/
theorem model0408 :
    modelTest 408 0 1410 entries0407 entries0408 entries0409 entries0410 = true := by
  cega

/-- The tests of the row `409` of cells pass on the stored numbers of the rows `408`,
`409`, `410`, `411`. -/
theorem model0409 :
    modelTest 409 0 1410 entries0408 entries0409 entries0410 entries0411 = true := by
  cega

/-- The tests of the row `410` of cells pass on the stored numbers of the rows `409`,
`410`, `411`, `412`. -/
theorem model0410 :
    modelTest 410 0 1410 entries0409 entries0410 entries0411 entries0412 = true := by
  cega

/-- The tests of the row `411` of cells pass on the stored numbers of the rows `410`,
`411`, `412`, `413`. -/
theorem model0411 :
    modelTest 411 0 1410 entries0410 entries0411 entries0412 entries0413 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `408 ≤ j ≤ 411`. -/
theorem inner102_spec (j : ℕ) (ha : 408 ≤ j) (hb : j ≤ 411) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0407_eq entries0408_eq entries0409_eq entries0410_eq
      model0408
  · exact modelTest_of (by decide) entries0408_eq entries0409_eq entries0410_eq entries0411_eq
      model0409
  · exact modelTest_of (by decide) entries0409_eq entries0410_eq entries0411_eq entries0412_eq
      model0410
  · exact modelTest_of (by decide) entries0410_eq entries0411_eq entries0412_eq entries0413_eq
      model0411

end NavierStokes.Nonuniqueness.Exact.November.Strain
