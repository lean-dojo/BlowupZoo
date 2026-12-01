/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries071
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries072
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner132

/-!
# The rows 576 to 579 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `576` to `579` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0576` to `model0579` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner144_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `576` to `579`.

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

/-- The tests of the row `576` of cells pass on the stored numbers of the rows `575`,
`576`, `577`, `578`. -/
theorem model0576 :
    modelTest 576 0 1410 entries0575 entries0576 entries0577 entries0578 = true := by
  cega

/-- The tests of the row `577` of cells pass on the stored numbers of the rows `576`,
`577`, `578`, `579`. -/
theorem model0577 :
    modelTest 577 0 1410 entries0576 entries0577 entries0578 entries0579 = true := by
  cega

/-- The tests of the row `578` of cells pass on the stored numbers of the rows `577`,
`578`, `579`, `580`. -/
theorem model0578 :
    modelTest 578 0 1410 entries0577 entries0578 entries0579 entries0580 = true := by
  cega

/-- The tests of the row `579` of cells pass on the stored numbers of the rows `578`,
`579`, `580`, `581`. -/
theorem model0579 :
    modelTest 579 0 1410 entries0578 entries0579 entries0580 entries0581 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `576 ≤ j ≤ 579`. -/
theorem inner144_spec (j : ℕ) (ha : 576 ≤ j) (hb : j ≤ 579) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0575_eq entries0576_eq entries0577_eq entries0578_eq
      model0576
  · exact modelTest_of (by decide) entries0576_eq entries0577_eq entries0578_eq entries0579_eq
      model0577
  · exact modelTest_of (by decide) entries0577_eq entries0578_eq entries0579_eq entries0580_eq
      model0578
  · exact modelTest_of (by decide) entries0578_eq entries0579_eq entries0580_eq entries0581_eq
      model0579

end NavierStokes.Nonuniqueness.Exact.November.Strain
