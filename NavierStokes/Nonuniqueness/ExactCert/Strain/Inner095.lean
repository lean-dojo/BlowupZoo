/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries047
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries048
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner083

/-!
# The rows 380 to 383 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `380` to `383` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0380` to `model0383` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner095_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `380` to `383`.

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

/-- The tests of the row `380` of cells pass on the stored numbers of the rows `379`,
`380`, `381`, `382`. -/
theorem model0380 :
    modelTest 380 0 1410 entries0379 entries0380 entries0381 entries0382 = true := by
  cega

/-- The tests of the row `381` of cells pass on the stored numbers of the rows `380`,
`381`, `382`, `383`. -/
theorem model0381 :
    modelTest 381 0 1410 entries0380 entries0381 entries0382 entries0383 = true := by
  cega

/-- The tests of the row `382` of cells pass on the stored numbers of the rows `381`,
`382`, `383`, `384`. -/
theorem model0382 :
    modelTest 382 0 1410 entries0381 entries0382 entries0383 entries0384 = true := by
  cega

/-- The tests of the row `383` of cells pass on the stored numbers of the rows `382`,
`383`, `384`, `385`. -/
theorem model0383 :
    modelTest 383 0 1410 entries0382 entries0383 entries0384 entries0385 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `380 ≤ j ≤ 383`. -/
theorem inner095_spec (j : ℕ) (ha : 380 ≤ j) (hb : j ≤ 383) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0379_eq entries0380_eq entries0381_eq entries0382_eq
      model0380
  · exact modelTest_of (by decide) entries0380_eq entries0381_eq entries0382_eq entries0383_eq
      model0381
  · exact modelTest_of (by decide) entries0381_eq entries0382_eq entries0383_eq entries0384_eq
      model0382
  · exact modelTest_of (by decide) entries0382_eq entries0383_eq entries0384_eq entries0385_eq
      model0383

end NavierStokes.Nonuniqueness.Exact.November.Strain
