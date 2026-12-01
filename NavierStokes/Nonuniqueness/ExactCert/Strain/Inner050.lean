/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries024
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries025
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner038

/-!
# The rows 200 to 203 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `200` to `203` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0200` to `model0203` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner050_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `200` to `203`.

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

/-- The tests of the row `200` of cells pass on the stored numbers of the rows `199`,
`200`, `201`, `202`. -/
theorem model0200 :
    modelTest 200 0 1410 entries0199 entries0200 entries0201 entries0202 = true := by
  cega

/-- The tests of the row `201` of cells pass on the stored numbers of the rows `200`,
`201`, `202`, `203`. -/
theorem model0201 :
    modelTest 201 0 1410 entries0200 entries0201 entries0202 entries0203 = true := by
  cega

/-- The tests of the row `202` of cells pass on the stored numbers of the rows `201`,
`202`, `203`, `204`. -/
theorem model0202 :
    modelTest 202 0 1410 entries0201 entries0202 entries0203 entries0204 = true := by
  cega

/-- The tests of the row `203` of cells pass on the stored numbers of the rows `202`,
`203`, `204`, `205`. -/
theorem model0203 :
    modelTest 203 0 1410 entries0202 entries0203 entries0204 entries0205 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `200 ≤ j ≤ 203`. -/
theorem inner050_spec (j : ℕ) (ha : 200 ≤ j) (hb : j ≤ 203) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0199_eq entries0200_eq entries0201_eq entries0202_eq
      model0200
  · exact modelTest_of (by decide) entries0200_eq entries0201_eq entries0202_eq entries0203_eq
      model0201
  · exact modelTest_of (by decide) entries0201_eq entries0202_eq entries0203_eq entries0204_eq
      model0202
  · exact modelTest_of (by decide) entries0202_eq entries0203_eq entries0204_eq entries0205_eq
      model0203

end NavierStokes.Nonuniqueness.Exact.November.Strain
