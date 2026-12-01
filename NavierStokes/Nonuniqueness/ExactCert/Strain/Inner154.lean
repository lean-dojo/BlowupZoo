/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries076
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries077
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner142

/-!
# The rows 616 to 619 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `616` to `619` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0616` to `model0619` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner154_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `616` to `619`.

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

/-- The tests of the row `616` of cells pass on the stored numbers of the rows `615`,
`616`, `617`, `618`. -/
theorem model0616 :
    modelTest 616 0 1410 entries0615 entries0616 entries0617 entries0618 = true := by
  cega

/-- The tests of the row `617` of cells pass on the stored numbers of the rows `616`,
`617`, `618`, `619`. -/
theorem model0617 :
    modelTest 617 0 1410 entries0616 entries0617 entries0618 entries0619 = true := by
  cega

/-- The tests of the row `618` of cells pass on the stored numbers of the rows `617`,
`618`, `619`, `620`. -/
theorem model0618 :
    modelTest 618 0 1410 entries0617 entries0618 entries0619 entries0620 = true := by
  cega

/-- The tests of the row `619` of cells pass on the stored numbers of the rows `618`,
`619`, `620`, `621`. -/
theorem model0619 :
    modelTest 619 0 1410 entries0618 entries0619 entries0620 entries0621 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `616 ≤ j ≤ 619`. -/
theorem inner154_spec (j : ℕ) (ha : 616 ≤ j) (hb : j ≤ 619) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0615_eq entries0616_eq entries0617_eq entries0618_eq
      model0616
  · exact modelTest_of (by decide) entries0616_eq entries0617_eq entries0618_eq entries0619_eq
      model0617
  · exact modelTest_of (by decide) entries0617_eq entries0618_eq entries0619_eq entries0620_eq
      model0618
  · exact modelTest_of (by decide) entries0618_eq entries0619_eq entries0620_eq entries0621_eq
      model0619

end NavierStokes.Nonuniqueness.Exact.November.Strain
