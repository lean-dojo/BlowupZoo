/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries049
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries050
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner088

/-!
# The rows 400 to 403 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `400` to `403` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0400` to `model0403` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner100_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `400` to `403`.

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

/-- The tests of the row `400` of cells pass on the stored numbers of the rows `399`,
`400`, `401`, `402`. -/
theorem model0400 :
    modelTest 400 0 1410 entries0399 entries0400 entries0401 entries0402 = true := by
  cega

/-- The tests of the row `401` of cells pass on the stored numbers of the rows `400`,
`401`, `402`, `403`. -/
theorem model0401 :
    modelTest 401 0 1410 entries0400 entries0401 entries0402 entries0403 = true := by
  cega

/-- The tests of the row `402` of cells pass on the stored numbers of the rows `401`,
`402`, `403`, `404`. -/
theorem model0402 :
    modelTest 402 0 1410 entries0401 entries0402 entries0403 entries0404 = true := by
  cega

/-- The tests of the row `403` of cells pass on the stored numbers of the rows `402`,
`403`, `404`, `405`. -/
theorem model0403 :
    modelTest 403 0 1410 entries0402 entries0403 entries0404 entries0405 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `400 ≤ j ≤ 403`. -/
theorem inner100_spec (j : ℕ) (ha : 400 ≤ j) (hb : j ≤ 403) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0399_eq entries0400_eq entries0401_eq entries0402_eq
      model0400
  · exact modelTest_of (by decide) entries0400_eq entries0401_eq entries0402_eq entries0403_eq
      model0401
  · exact modelTest_of (by decide) entries0401_eq entries0402_eq entries0403_eq entries0404_eq
      model0402
  · exact modelTest_of (by decide) entries0402_eq entries0403_eq entries0404_eq entries0405_eq
      model0403

end NavierStokes.Nonuniqueness.Exact.November.Strain
