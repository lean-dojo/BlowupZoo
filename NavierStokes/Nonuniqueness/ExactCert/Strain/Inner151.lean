/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries075
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries076
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner139

/-!
# The rows 604 to 607 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `604` to `607` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0604` to `model0607` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner151_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `604` to `607`.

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

/-- The tests of the row `604` of cells pass on the stored numbers of the rows `603`,
`604`, `605`, `606`. -/
theorem model0604 :
    modelTest 604 0 1410 entries0603 entries0604 entries0605 entries0606 = true := by
  cega

/-- The tests of the row `605` of cells pass on the stored numbers of the rows `604`,
`605`, `606`, `607`. -/
theorem model0605 :
    modelTest 605 0 1410 entries0604 entries0605 entries0606 entries0607 = true := by
  cega

/-- The tests of the row `606` of cells pass on the stored numbers of the rows `605`,
`606`, `607`, `608`. -/
theorem model0606 :
    modelTest 606 0 1410 entries0605 entries0606 entries0607 entries0608 = true := by
  cega

/-- The tests of the row `607` of cells pass on the stored numbers of the rows `606`,
`607`, `608`, `609`. -/
theorem model0607 :
    modelTest 607 0 1410 entries0606 entries0607 entries0608 entries0609 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `604 ≤ j ≤ 607`. -/
theorem inner151_spec (j : ℕ) (ha : 604 ≤ j) (hb : j ≤ 607) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0603_eq entries0604_eq entries0605_eq entries0606_eq
      model0604
  · exact modelTest_of (by decide) entries0604_eq entries0605_eq entries0606_eq entries0607_eq
      model0605
  · exact modelTest_of (by decide) entries0605_eq entries0606_eq entries0607_eq entries0608_eq
      model0606
  · exact modelTest_of (by decide) entries0606_eq entries0607_eq entries0608_eq entries0609_eq
      model0607

end NavierStokes.Nonuniqueness.Exact.November.Strain
