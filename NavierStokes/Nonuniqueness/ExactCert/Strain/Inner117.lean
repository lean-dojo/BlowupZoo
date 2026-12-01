/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries058
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries059
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner105

/-!
# The rows 468 to 471 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `468` to `471` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0468` to `model0471` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner117_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `468` to `471`.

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

/-- The tests of the row `468` of cells pass on the stored numbers of the rows `467`,
`468`, `469`, `470`. -/
theorem model0468 :
    modelTest 468 0 1410 entries0467 entries0468 entries0469 entries0470 = true := by
  cega

/-- The tests of the row `469` of cells pass on the stored numbers of the rows `468`,
`469`, `470`, `471`. -/
theorem model0469 :
    modelTest 469 0 1410 entries0468 entries0469 entries0470 entries0471 = true := by
  cega

/-- The tests of the row `470` of cells pass on the stored numbers of the rows `469`,
`470`, `471`, `472`. -/
theorem model0470 :
    modelTest 470 0 1410 entries0469 entries0470 entries0471 entries0472 = true := by
  cega

/-- The tests of the row `471` of cells pass on the stored numbers of the rows `470`,
`471`, `472`, `473`. -/
theorem model0471 :
    modelTest 471 0 1410 entries0470 entries0471 entries0472 entries0473 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `468 ≤ j ≤ 471`. -/
theorem inner117_spec (j : ℕ) (ha : 468 ≤ j) (hb : j ≤ 471) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0467_eq entries0468_eq entries0469_eq entries0470_eq
      model0468
  · exact modelTest_of (by decide) entries0468_eq entries0469_eq entries0470_eq entries0471_eq
      model0469
  · exact modelTest_of (by decide) entries0469_eq entries0470_eq entries0471_eq entries0472_eq
      model0470
  · exact modelTest_of (by decide) entries0470_eq entries0471_eq entries0472_eq entries0473_eq
      model0471

end NavierStokes.Nonuniqueness.Exact.November.Strain
