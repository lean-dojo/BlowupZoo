/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries048
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries049
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner086

/-!
# The rows 392 to 395 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `392` to `395` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0392` to `model0395` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner098_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `392` to `395`.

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

/-- The tests of the row `392` of cells pass on the stored numbers of the rows `391`,
`392`, `393`, `394`. -/
theorem model0392 :
    modelTest 392 0 1410 entries0391 entries0392 entries0393 entries0394 = true := by
  cega

/-- The tests of the row `393` of cells pass on the stored numbers of the rows `392`,
`393`, `394`, `395`. -/
theorem model0393 :
    modelTest 393 0 1410 entries0392 entries0393 entries0394 entries0395 = true := by
  cega

/-- The tests of the row `394` of cells pass on the stored numbers of the rows `393`,
`394`, `395`, `396`. -/
theorem model0394 :
    modelTest 394 0 1410 entries0393 entries0394 entries0395 entries0396 = true := by
  cega

/-- The tests of the row `395` of cells pass on the stored numbers of the rows `394`,
`395`, `396`, `397`. -/
theorem model0395 :
    modelTest 395 0 1410 entries0394 entries0395 entries0396 entries0397 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `392 ≤ j ≤ 395`. -/
theorem inner098_spec (j : ℕ) (ha : 392 ≤ j) (hb : j ≤ 395) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0391_eq entries0392_eq entries0393_eq entries0394_eq
      model0392
  · exact modelTest_of (by decide) entries0392_eq entries0393_eq entries0394_eq entries0395_eq
      model0393
  · exact modelTest_of (by decide) entries0393_eq entries0394_eq entries0395_eq entries0396_eq
      model0394
  · exact modelTest_of (by decide) entries0394_eq entries0395_eq entries0396_eq entries0397_eq
      model0395

end NavierStokes.Nonuniqueness.Exact.November.Strain
