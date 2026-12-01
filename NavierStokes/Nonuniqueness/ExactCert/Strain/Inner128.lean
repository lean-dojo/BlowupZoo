/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries063
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries064
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner116

/-!
# The rows 512 to 515 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `512` to `515` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0512` to `model0515` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner128_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `512` to `515`.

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

/-- The tests of the row `512` of cells pass on the stored numbers of the rows `511`,
`512`, `513`, `514`. -/
theorem model0512 :
    modelTest 512 0 1410 entries0511 entries0512 entries0513 entries0514 = true := by
  cega

/-- The tests of the row `513` of cells pass on the stored numbers of the rows `512`,
`513`, `514`, `515`. -/
theorem model0513 :
    modelTest 513 0 1410 entries0512 entries0513 entries0514 entries0515 = true := by
  cega

/-- The tests of the row `514` of cells pass on the stored numbers of the rows `513`,
`514`, `515`, `516`. -/
theorem model0514 :
    modelTest 514 0 1410 entries0513 entries0514 entries0515 entries0516 = true := by
  cega

/-- The tests of the row `515` of cells pass on the stored numbers of the rows `514`,
`515`, `516`, `517`. -/
theorem model0515 :
    modelTest 515 0 1410 entries0514 entries0515 entries0516 entries0517 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `512 ≤ j ≤ 515`. -/
theorem inner128_spec (j : ℕ) (ha : 512 ≤ j) (hb : j ≤ 515) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0511_eq entries0512_eq entries0513_eq entries0514_eq
      model0512
  · exact modelTest_of (by decide) entries0512_eq entries0513_eq entries0514_eq entries0515_eq
      model0513
  · exact modelTest_of (by decide) entries0513_eq entries0514_eq entries0515_eq entries0516_eq
      model0514
  · exact modelTest_of (by decide) entries0514_eq entries0515_eq entries0516_eq entries0517_eq
      model0515

end NavierStokes.Nonuniqueness.Exact.November.Strain
