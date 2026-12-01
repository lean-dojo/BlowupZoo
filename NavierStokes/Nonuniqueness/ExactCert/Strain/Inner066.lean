/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries032
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries033
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner054

/-!
# The rows 264 to 267 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `264` to `267` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0264` to `model0267` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner066_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `264` to `267`.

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

/-- The tests of the row `264` of cells pass on the stored numbers of the rows `263`,
`264`, `265`, `266`. -/
theorem model0264 :
    modelTest 264 0 1410 entries0263 entries0264 entries0265 entries0266 = true := by
  cega

/-- The tests of the row `265` of cells pass on the stored numbers of the rows `264`,
`265`, `266`, `267`. -/
theorem model0265 :
    modelTest 265 0 1410 entries0264 entries0265 entries0266 entries0267 = true := by
  cega

/-- The tests of the row `266` of cells pass on the stored numbers of the rows `265`,
`266`, `267`, `268`. -/
theorem model0266 :
    modelTest 266 0 1410 entries0265 entries0266 entries0267 entries0268 = true := by
  cega

/-- The tests of the row `267` of cells pass on the stored numbers of the rows `266`,
`267`, `268`, `269`. -/
theorem model0267 :
    modelTest 267 0 1410 entries0266 entries0267 entries0268 entries0269 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `264 ≤ j ≤ 267`. -/
theorem inner066_spec (j : ℕ) (ha : 264 ≤ j) (hb : j ≤ 267) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0263_eq entries0264_eq entries0265_eq entries0266_eq
      model0264
  · exact modelTest_of (by decide) entries0264_eq entries0265_eq entries0266_eq entries0267_eq
      model0265
  · exact modelTest_of (by decide) entries0265_eq entries0266_eq entries0267_eq entries0268_eq
      model0266
  · exact modelTest_of (by decide) entries0266_eq entries0267_eq entries0268_eq entries0269_eq
      model0267

end NavierStokes.Nonuniqueness.Exact.November.Strain
