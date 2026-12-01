/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries067
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries068
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner123

/-!
# The rows 540 to 543 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `540` to `543` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0540` to `model0543` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner135_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `540` to `543`.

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

/-- The tests of the row `540` of cells pass on the stored numbers of the rows `539`,
`540`, `541`, `542`. -/
theorem model0540 :
    modelTest 540 0 1410 entries0539 entries0540 entries0541 entries0542 = true := by
  cega

/-- The tests of the row `541` of cells pass on the stored numbers of the rows `540`,
`541`, `542`, `543`. -/
theorem model0541 :
    modelTest 541 0 1410 entries0540 entries0541 entries0542 entries0543 = true := by
  cega

/-- The tests of the row `542` of cells pass on the stored numbers of the rows `541`,
`542`, `543`, `544`. -/
theorem model0542 :
    modelTest 542 0 1410 entries0541 entries0542 entries0543 entries0544 = true := by
  cega

/-- The tests of the row `543` of cells pass on the stored numbers of the rows `542`,
`543`, `544`, `545`. -/
theorem model0543 :
    modelTest 543 0 1410 entries0542 entries0543 entries0544 entries0545 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `540 ≤ j ≤ 543`. -/
theorem inner135_spec (j : ℕ) (ha : 540 ≤ j) (hb : j ≤ 543) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0539_eq entries0540_eq entries0541_eq entries0542_eq
      model0540
  · exact modelTest_of (by decide) entries0540_eq entries0541_eq entries0542_eq entries0543_eq
      model0541
  · exact modelTest_of (by decide) entries0541_eq entries0542_eq entries0543_eq entries0544_eq
      model0542
  · exact modelTest_of (by decide) entries0542_eq entries0543_eq entries0544_eq entries0545_eq
      model0543

end NavierStokes.Nonuniqueness.Exact.November.Strain
