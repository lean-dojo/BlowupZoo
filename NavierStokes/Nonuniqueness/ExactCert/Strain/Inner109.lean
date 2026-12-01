/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries054
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries055
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner097

/-!
# The rows 436 to 439 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `436` to `439` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0436` to `model0439` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner109_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `436` to `439`.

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

/-- The tests of the row `436` of cells pass on the stored numbers of the rows `435`,
`436`, `437`, `438`. -/
theorem model0436 :
    modelTest 436 0 1410 entries0435 entries0436 entries0437 entries0438 = true := by
  cega

/-- The tests of the row `437` of cells pass on the stored numbers of the rows `436`,
`437`, `438`, `439`. -/
theorem model0437 :
    modelTest 437 0 1410 entries0436 entries0437 entries0438 entries0439 = true := by
  cega

/-- The tests of the row `438` of cells pass on the stored numbers of the rows `437`,
`438`, `439`, `440`. -/
theorem model0438 :
    modelTest 438 0 1410 entries0437 entries0438 entries0439 entries0440 = true := by
  cega

/-- The tests of the row `439` of cells pass on the stored numbers of the rows `438`,
`439`, `440`, `441`. -/
theorem model0439 :
    modelTest 439 0 1410 entries0438 entries0439 entries0440 entries0441 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `436 ≤ j ≤ 439`. -/
theorem inner109_spec (j : ℕ) (ha : 436 ≤ j) (hb : j ≤ 439) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0435_eq entries0436_eq entries0437_eq entries0438_eq
      model0436
  · exact modelTest_of (by decide) entries0436_eq entries0437_eq entries0438_eq entries0439_eq
      model0437
  · exact modelTest_of (by decide) entries0437_eq entries0438_eq entries0439_eq entries0440_eq
      model0438
  · exact modelTest_of (by decide) entries0438_eq entries0439_eq entries0440_eq entries0441_eq
      model0439

end NavierStokes.Nonuniqueness.Exact.November.Strain
