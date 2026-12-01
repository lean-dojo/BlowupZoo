/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries059
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries060
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner108

/-!
# The rows 480 to 483 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `480` to `483` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0480` to `model0483` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner120_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `480` to `483`.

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

/-- The tests of the row `480` of cells pass on the stored numbers of the rows `479`,
`480`, `481`, `482`. -/
theorem model0480 :
    modelTest 480 0 1410 entries0479 entries0480 entries0481 entries0482 = true := by
  cega

/-- The tests of the row `481` of cells pass on the stored numbers of the rows `480`,
`481`, `482`, `483`. -/
theorem model0481 :
    modelTest 481 0 1410 entries0480 entries0481 entries0482 entries0483 = true := by
  cega

/-- The tests of the row `482` of cells pass on the stored numbers of the rows `481`,
`482`, `483`, `484`. -/
theorem model0482 :
    modelTest 482 0 1410 entries0481 entries0482 entries0483 entries0484 = true := by
  cega

/-- The tests of the row `483` of cells pass on the stored numbers of the rows `482`,
`483`, `484`, `485`. -/
theorem model0483 :
    modelTest 483 0 1410 entries0482 entries0483 entries0484 entries0485 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `480 ≤ j ≤ 483`. -/
theorem inner120_spec (j : ℕ) (ha : 480 ≤ j) (hb : j ≤ 483) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0479_eq entries0480_eq entries0481_eq entries0482_eq
      model0480
  · exact modelTest_of (by decide) entries0480_eq entries0481_eq entries0482_eq entries0483_eq
      model0481
  · exact modelTest_of (by decide) entries0481_eq entries0482_eq entries0483_eq entries0484_eq
      model0482
  · exact modelTest_of (by decide) entries0482_eq entries0483_eq entries0484_eq entries0485_eq
      model0483

end NavierStokes.Nonuniqueness.Exact.November.Strain
