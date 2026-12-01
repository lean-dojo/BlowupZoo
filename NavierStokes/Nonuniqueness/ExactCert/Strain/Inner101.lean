/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries050
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries051
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner089

/-!
# The rows 404 to 407 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `404` to `407` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0404` to `model0407` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner101_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `404` to `407`.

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

/-- The tests of the row `404` of cells pass on the stored numbers of the rows `403`,
`404`, `405`, `406`. -/
theorem model0404 :
    modelTest 404 0 1410 entries0403 entries0404 entries0405 entries0406 = true := by
  cega

/-- The tests of the row `405` of cells pass on the stored numbers of the rows `404`,
`405`, `406`, `407`. -/
theorem model0405 :
    modelTest 405 0 1410 entries0404 entries0405 entries0406 entries0407 = true := by
  cega

/-- The tests of the row `406` of cells pass on the stored numbers of the rows `405`,
`406`, `407`, `408`. -/
theorem model0406 :
    modelTest 406 0 1410 entries0405 entries0406 entries0407 entries0408 = true := by
  cega

/-- The tests of the row `407` of cells pass on the stored numbers of the rows `406`,
`407`, `408`, `409`. -/
theorem model0407 :
    modelTest 407 0 1410 entries0406 entries0407 entries0408 entries0409 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `404 ≤ j ≤ 407`. -/
theorem inner101_spec (j : ℕ) (ha : 404 ≤ j) (hb : j ≤ 407) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0403_eq entries0404_eq entries0405_eq entries0406_eq
      model0404
  · exact modelTest_of (by decide) entries0404_eq entries0405_eq entries0406_eq entries0407_eq
      model0405
  · exact modelTest_of (by decide) entries0405_eq entries0406_eq entries0407_eq entries0408_eq
      model0406
  · exact modelTest_of (by decide) entries0406_eq entries0407_eq entries0408_eq entries0409_eq
      model0407

end NavierStokes.Nonuniqueness.Exact.November.Strain
