/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries044
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries045
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner077

/-!
# The rows 356 to 359 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `356` to `359` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0356` to `model0359` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner089_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `356` to `359`.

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

/-- The tests of the row `356` of cells pass on the stored numbers of the rows `355`,
`356`, `357`, `358`. -/
theorem model0356 :
    modelTest 356 0 1410 entries0355 entries0356 entries0357 entries0358 = true := by
  cega

/-- The tests of the row `357` of cells pass on the stored numbers of the rows `356`,
`357`, `358`, `359`. -/
theorem model0357 :
    modelTest 357 0 1410 entries0356 entries0357 entries0358 entries0359 = true := by
  cega

/-- The tests of the row `358` of cells pass on the stored numbers of the rows `357`,
`358`, `359`, `360`. -/
theorem model0358 :
    modelTest 358 0 1410 entries0357 entries0358 entries0359 entries0360 = true := by
  cega

/-- The tests of the row `359` of cells pass on the stored numbers of the rows `358`,
`359`, `360`, `361`. -/
theorem model0359 :
    modelTest 359 0 1410 entries0358 entries0359 entries0360 entries0361 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `356 ≤ j ≤ 359`. -/
theorem inner089_spec (j : ℕ) (ha : 356 ≤ j) (hb : j ≤ 359) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0355_eq entries0356_eq entries0357_eq entries0358_eq
      model0356
  · exact modelTest_of (by decide) entries0356_eq entries0357_eq entries0358_eq entries0359_eq
      model0357
  · exact modelTest_of (by decide) entries0357_eq entries0358_eq entries0359_eq entries0360_eq
      model0358
  · exact modelTest_of (by decide) entries0358_eq entries0359_eq entries0360_eq entries0361_eq
      model0359

end NavierStokes.Nonuniqueness.Exact.November.Strain
