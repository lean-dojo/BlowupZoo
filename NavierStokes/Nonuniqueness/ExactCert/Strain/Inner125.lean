/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries062
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries063
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner113

/-!
# The rows 500 to 503 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `500` to `503` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0500` to `model0503` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner125_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `500` to `503`.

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

/-- The tests of the row `500` of cells pass on the stored numbers of the rows `499`,
`500`, `501`, `502`. -/
theorem model0500 :
    modelTest 500 0 1410 entries0499 entries0500 entries0501 entries0502 = true := by
  cega

/-- The tests of the row `501` of cells pass on the stored numbers of the rows `500`,
`501`, `502`, `503`. -/
theorem model0501 :
    modelTest 501 0 1410 entries0500 entries0501 entries0502 entries0503 = true := by
  cega

/-- The tests of the row `502` of cells pass on the stored numbers of the rows `501`,
`502`, `503`, `504`. -/
theorem model0502 :
    modelTest 502 0 1410 entries0501 entries0502 entries0503 entries0504 = true := by
  cega

/-- The tests of the row `503` of cells pass on the stored numbers of the rows `502`,
`503`, `504`, `505`. -/
theorem model0503 :
    modelTest 503 0 1410 entries0502 entries0503 entries0504 entries0505 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `500 ≤ j ≤ 503`. -/
theorem inner125_spec (j : ℕ) (ha : 500 ≤ j) (hb : j ≤ 503) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0499_eq entries0500_eq entries0501_eq entries0502_eq
      model0500
  · exact modelTest_of (by decide) entries0500_eq entries0501_eq entries0502_eq entries0503_eq
      model0501
  · exact modelTest_of (by decide) entries0501_eq entries0502_eq entries0503_eq entries0504_eq
      model0502
  · exact modelTest_of (by decide) entries0502_eq entries0503_eq entries0504_eq entries0505_eq
      model0503

end NavierStokes.Nonuniqueness.Exact.November.Strain
