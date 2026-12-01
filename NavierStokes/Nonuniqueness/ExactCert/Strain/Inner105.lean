/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries052
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries053
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner093

/-!
# The rows 420 to 423 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `420` to `423` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0420` to `model0423` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner105_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `420` to `423`.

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

/-- The tests of the row `420` of cells pass on the stored numbers of the rows `419`,
`420`, `421`, `422`. -/
theorem model0420 :
    modelTest 420 0 1410 entries0419 entries0420 entries0421 entries0422 = true := by
  cega

/-- The tests of the row `421` of cells pass on the stored numbers of the rows `420`,
`421`, `422`, `423`. -/
theorem model0421 :
    modelTest 421 0 1410 entries0420 entries0421 entries0422 entries0423 = true := by
  cega

/-- The tests of the row `422` of cells pass on the stored numbers of the rows `421`,
`422`, `423`, `424`. -/
theorem model0422 :
    modelTest 422 0 1410 entries0421 entries0422 entries0423 entries0424 = true := by
  cega

/-- The tests of the row `423` of cells pass on the stored numbers of the rows `422`,
`423`, `424`, `425`. -/
theorem model0423 :
    modelTest 423 0 1410 entries0422 entries0423 entries0424 entries0425 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `420 ≤ j ≤ 423`. -/
theorem inner105_spec (j : ℕ) (ha : 420 ≤ j) (hb : j ≤ 423) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0419_eq entries0420_eq entries0421_eq entries0422_eq
      model0420
  · exact modelTest_of (by decide) entries0420_eq entries0421_eq entries0422_eq entries0423_eq
      model0421
  · exact modelTest_of (by decide) entries0421_eq entries0422_eq entries0423_eq entries0424_eq
      model0422
  · exact modelTest_of (by decide) entries0422_eq entries0423_eq entries0424_eq entries0425_eq
      model0423

end NavierStokes.Nonuniqueness.Exact.November.Strain
