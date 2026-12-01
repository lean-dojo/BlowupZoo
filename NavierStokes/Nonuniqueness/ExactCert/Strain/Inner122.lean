/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries060
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries061
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner110

/-!
# The rows 488 to 491 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `488` to `491` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0488` to `model0491` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner122_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `488` to `491`.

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

/-- The tests of the row `488` of cells pass on the stored numbers of the rows `487`,
`488`, `489`, `490`. -/
theorem model0488 :
    modelTest 488 0 1410 entries0487 entries0488 entries0489 entries0490 = true := by
  cega

/-- The tests of the row `489` of cells pass on the stored numbers of the rows `488`,
`489`, `490`, `491`. -/
theorem model0489 :
    modelTest 489 0 1410 entries0488 entries0489 entries0490 entries0491 = true := by
  cega

/-- The tests of the row `490` of cells pass on the stored numbers of the rows `489`,
`490`, `491`, `492`. -/
theorem model0490 :
    modelTest 490 0 1410 entries0489 entries0490 entries0491 entries0492 = true := by
  cega

/-- The tests of the row `491` of cells pass on the stored numbers of the rows `490`,
`491`, `492`, `493`. -/
theorem model0491 :
    modelTest 491 0 1410 entries0490 entries0491 entries0492 entries0493 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `488 ≤ j ≤ 491`. -/
theorem inner122_spec (j : ℕ) (ha : 488 ≤ j) (hb : j ≤ 491) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0487_eq entries0488_eq entries0489_eq entries0490_eq
      model0488
  · exact modelTest_of (by decide) entries0488_eq entries0489_eq entries0490_eq entries0491_eq
      model0489
  · exact modelTest_of (by decide) entries0489_eq entries0490_eq entries0491_eq entries0492_eq
      model0490
  · exact modelTest_of (by decide) entries0490_eq entries0491_eq entries0492_eq entries0493_eq
      model0491

end NavierStokes.Nonuniqueness.Exact.November.Strain
