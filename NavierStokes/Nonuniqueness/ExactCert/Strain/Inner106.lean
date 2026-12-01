/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries052
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries053
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner094

/-!
# The rows 424 to 427 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `424` to `427` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0424` to `model0427` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner106_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `424` to `427`.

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

/-- The tests of the row `424` of cells pass on the stored numbers of the rows `423`,
`424`, `425`, `426`. -/
theorem model0424 :
    modelTest 424 0 1410 entries0423 entries0424 entries0425 entries0426 = true := by
  cega

/-- The tests of the row `425` of cells pass on the stored numbers of the rows `424`,
`425`, `426`, `427`. -/
theorem model0425 :
    modelTest 425 0 1410 entries0424 entries0425 entries0426 entries0427 = true := by
  cega

/-- The tests of the row `426` of cells pass on the stored numbers of the rows `425`,
`426`, `427`, `428`. -/
theorem model0426 :
    modelTest 426 0 1410 entries0425 entries0426 entries0427 entries0428 = true := by
  cega

/-- The tests of the row `427` of cells pass on the stored numbers of the rows `426`,
`427`, `428`, `429`. -/
theorem model0427 :
    modelTest 427 0 1410 entries0426 entries0427 entries0428 entries0429 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `424 ≤ j ≤ 427`. -/
theorem inner106_spec (j : ℕ) (ha : 424 ≤ j) (hb : j ≤ 427) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0423_eq entries0424_eq entries0425_eq entries0426_eq
      model0424
  · exact modelTest_of (by decide) entries0424_eq entries0425_eq entries0426_eq entries0427_eq
      model0425
  · exact modelTest_of (by decide) entries0425_eq entries0426_eq entries0427_eq entries0428_eq
      model0426
  · exact modelTest_of (by decide) entries0426_eq entries0427_eq entries0428_eq entries0429_eq
      model0427

end NavierStokes.Nonuniqueness.Exact.November.Strain
