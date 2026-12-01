/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries059
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries060
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner107

/-!
# The rows 476 to 479 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `476` to `479` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0476` to `model0479` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner119_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `476` to `479`.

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

/-- The tests of the row `476` of cells pass on the stored numbers of the rows `475`,
`476`, `477`, `478`. -/
theorem model0476 :
    modelTest 476 0 1410 entries0475 entries0476 entries0477 entries0478 = true := by
  cega

/-- The tests of the row `477` of cells pass on the stored numbers of the rows `476`,
`477`, `478`, `479`. -/
theorem model0477 :
    modelTest 477 0 1410 entries0476 entries0477 entries0478 entries0479 = true := by
  cega

/-- The tests of the row `478` of cells pass on the stored numbers of the rows `477`,
`478`, `479`, `480`. -/
theorem model0478 :
    modelTest 478 0 1410 entries0477 entries0478 entries0479 entries0480 = true := by
  cega

/-- The tests of the row `479` of cells pass on the stored numbers of the rows `478`,
`479`, `480`, `481`. -/
theorem model0479 :
    modelTest 479 0 1410 entries0478 entries0479 entries0480 entries0481 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `476 ≤ j ≤ 479`. -/
theorem inner119_spec (j : ℕ) (ha : 476 ≤ j) (hb : j ≤ 479) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0475_eq entries0476_eq entries0477_eq entries0478_eq
      model0476
  · exact modelTest_of (by decide) entries0476_eq entries0477_eq entries0478_eq entries0479_eq
      model0477
  · exact modelTest_of (by decide) entries0477_eq entries0478_eq entries0479_eq entries0480_eq
      model0478
  · exact modelTest_of (by decide) entries0478_eq entries0479_eq entries0480_eq entries0481_eq
      model0479

end NavierStokes.Nonuniqueness.Exact.November.Strain
