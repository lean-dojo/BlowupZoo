/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries053
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries054
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner096

/-!
# The rows 432 to 435 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `432` to `435` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0432` to `model0435` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner108_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `432` to `435`.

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

/-- The tests of the row `432` of cells pass on the stored numbers of the rows `431`,
`432`, `433`, `434`. -/
theorem model0432 :
    modelTest 432 0 1410 entries0431 entries0432 entries0433 entries0434 = true := by
  cega

/-- The tests of the row `433` of cells pass on the stored numbers of the rows `432`,
`433`, `434`, `435`. -/
theorem model0433 :
    modelTest 433 0 1410 entries0432 entries0433 entries0434 entries0435 = true := by
  cega

/-- The tests of the row `434` of cells pass on the stored numbers of the rows `433`,
`434`, `435`, `436`. -/
theorem model0434 :
    modelTest 434 0 1410 entries0433 entries0434 entries0435 entries0436 = true := by
  cega

/-- The tests of the row `435` of cells pass on the stored numbers of the rows `434`,
`435`, `436`, `437`. -/
theorem model0435 :
    modelTest 435 0 1410 entries0434 entries0435 entries0436 entries0437 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `432 ≤ j ≤ 435`. -/
theorem inner108_spec (j : ℕ) (ha : 432 ≤ j) (hb : j ≤ 435) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0431_eq entries0432_eq entries0433_eq entries0434_eq
      model0432
  · exact modelTest_of (by decide) entries0432_eq entries0433_eq entries0434_eq entries0435_eq
      model0433
  · exact modelTest_of (by decide) entries0433_eq entries0434_eq entries0435_eq entries0436_eq
      model0434
  · exact modelTest_of (by decide) entries0434_eq entries0435_eq entries0436_eq entries0437_eq
      model0435

end NavierStokes.Nonuniqueness.Exact.November.Strain
