/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries049
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries050
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner087

/-!
# The rows 396 to 399 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `396` to `399` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0396` to `model0399` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner099_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `396` to `399`.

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

/-- The tests of the row `396` of cells pass on the stored numbers of the rows `395`,
`396`, `397`, `398`. -/
theorem model0396 :
    modelTest 396 0 1410 entries0395 entries0396 entries0397 entries0398 = true := by
  cega

/-- The tests of the row `397` of cells pass on the stored numbers of the rows `396`,
`397`, `398`, `399`. -/
theorem model0397 :
    modelTest 397 0 1410 entries0396 entries0397 entries0398 entries0399 = true := by
  cega

/-- The tests of the row `398` of cells pass on the stored numbers of the rows `397`,
`398`, `399`, `400`. -/
theorem model0398 :
    modelTest 398 0 1410 entries0397 entries0398 entries0399 entries0400 = true := by
  cega

/-- The tests of the row `399` of cells pass on the stored numbers of the rows `398`,
`399`, `400`, `401`. -/
theorem model0399 :
    modelTest 399 0 1410 entries0398 entries0399 entries0400 entries0401 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `396 ≤ j ≤ 399`. -/
theorem inner099_spec (j : ℕ) (ha : 396 ≤ j) (hb : j ≤ 399) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0395_eq entries0396_eq entries0397_eq entries0398_eq
      model0396
  · exact modelTest_of (by decide) entries0396_eq entries0397_eq entries0398_eq entries0399_eq
      model0397
  · exact modelTest_of (by decide) entries0397_eq entries0398_eq entries0399_eq entries0400_eq
      model0398
  · exact modelTest_of (by decide) entries0398_eq entries0399_eq entries0400_eq entries0401_eq
      model0399

end NavierStokes.Nonuniqueness.Exact.November.Strain
