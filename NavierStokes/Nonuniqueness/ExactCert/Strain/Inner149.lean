/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries074
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries075
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner137

/-!
# The rows 596 to 599 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `596` to `599` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0596` to `model0599` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner149_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `596` to `599`.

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

/-- The tests of the row `596` of cells pass on the stored numbers of the rows `595`,
`596`, `597`, `598`. -/
theorem model0596 :
    modelTest 596 0 1410 entries0595 entries0596 entries0597 entries0598 = true := by
  cega

/-- The tests of the row `597` of cells pass on the stored numbers of the rows `596`,
`597`, `598`, `599`. -/
theorem model0597 :
    modelTest 597 0 1410 entries0596 entries0597 entries0598 entries0599 = true := by
  cega

/-- The tests of the row `598` of cells pass on the stored numbers of the rows `597`,
`598`, `599`, `600`. -/
theorem model0598 :
    modelTest 598 0 1410 entries0597 entries0598 entries0599 entries0600 = true := by
  cega

/-- The tests of the row `599` of cells pass on the stored numbers of the rows `598`,
`599`, `600`, `601`. -/
theorem model0599 :
    modelTest 599 0 1410 entries0598 entries0599 entries0600 entries0601 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `596 ≤ j ≤ 599`. -/
theorem inner149_spec (j : ℕ) (ha : 596 ≤ j) (hb : j ≤ 599) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0595_eq entries0596_eq entries0597_eq entries0598_eq
      model0596
  · exact modelTest_of (by decide) entries0596_eq entries0597_eq entries0598_eq entries0599_eq
      model0597
  · exact modelTest_of (by decide) entries0597_eq entries0598_eq entries0599_eq entries0600_eq
      model0598
  · exact modelTest_of (by decide) entries0598_eq entries0599_eq entries0600_eq entries0601_eq
      model0599

end NavierStokes.Nonuniqueness.Exact.November.Strain
