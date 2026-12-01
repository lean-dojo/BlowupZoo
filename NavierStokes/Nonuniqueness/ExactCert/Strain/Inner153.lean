/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries076
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries077
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner141

/-!
# The rows 612 to 615 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `612` to `615` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0612` to `model0615` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner153_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `612` to `615`.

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

/-- The tests of the row `612` of cells pass on the stored numbers of the rows `611`,
`612`, `613`, `614`. -/
theorem model0612 :
    modelTest 612 0 1410 entries0611 entries0612 entries0613 entries0614 = true := by
  cega

/-- The tests of the row `613` of cells pass on the stored numbers of the rows `612`,
`613`, `614`, `615`. -/
theorem model0613 :
    modelTest 613 0 1410 entries0612 entries0613 entries0614 entries0615 = true := by
  cega

/-- The tests of the row `614` of cells pass on the stored numbers of the rows `613`,
`614`, `615`, `616`. -/
theorem model0614 :
    modelTest 614 0 1410 entries0613 entries0614 entries0615 entries0616 = true := by
  cega

/-- The tests of the row `615` of cells pass on the stored numbers of the rows `614`,
`615`, `616`, `617`. -/
theorem model0615 :
    modelTest 615 0 1410 entries0614 entries0615 entries0616 entries0617 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `612 ≤ j ≤ 615`. -/
theorem inner153_spec (j : ℕ) (ha : 612 ≤ j) (hb : j ≤ 615) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0611_eq entries0612_eq entries0613_eq entries0614_eq
      model0612
  · exact modelTest_of (by decide) entries0612_eq entries0613_eq entries0614_eq entries0615_eq
      model0613
  · exact modelTest_of (by decide) entries0613_eq entries0614_eq entries0615_eq entries0616_eq
      model0614
  · exact modelTest_of (by decide) entries0614_eq entries0615_eq entries0616_eq entries0617_eq
      model0615

end NavierStokes.Nonuniqueness.Exact.November.Strain
