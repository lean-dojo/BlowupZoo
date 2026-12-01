/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries036
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries037
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner061

/-!
# The rows 292 to 295 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `292` to `295` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0292` to `model0295` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner073_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `292` to `295`.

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

/-- The tests of the row `292` of cells pass on the stored numbers of the rows `291`,
`292`, `293`, `294`. -/
theorem model0292 :
    modelTest 292 0 1410 entries0291 entries0292 entries0293 entries0294 = true := by
  cega

/-- The tests of the row `293` of cells pass on the stored numbers of the rows `292`,
`293`, `294`, `295`. -/
theorem model0293 :
    modelTest 293 0 1410 entries0292 entries0293 entries0294 entries0295 = true := by
  cega

/-- The tests of the row `294` of cells pass on the stored numbers of the rows `293`,
`294`, `295`, `296`. -/
theorem model0294 :
    modelTest 294 0 1410 entries0293 entries0294 entries0295 entries0296 = true := by
  cega

/-- The tests of the row `295` of cells pass on the stored numbers of the rows `294`,
`295`, `296`, `297`. -/
theorem model0295 :
    modelTest 295 0 1410 entries0294 entries0295 entries0296 entries0297 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `292 ≤ j ≤ 295`. -/
theorem inner073_spec (j : ℕ) (ha : 292 ≤ j) (hb : j ≤ 295) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0291_eq entries0292_eq entries0293_eq entries0294_eq
      model0292
  · exact modelTest_of (by decide) entries0292_eq entries0293_eq entries0294_eq entries0295_eq
      model0293
  · exact modelTest_of (by decide) entries0293_eq entries0294_eq entries0295_eq entries0296_eq
      model0294
  · exact modelTest_of (by decide) entries0294_eq entries0295_eq entries0296_eq entries0297_eq
      model0295

end NavierStokes.Nonuniqueness.Exact.November.Strain
