/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries064
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries065
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner117

/-!
# The rows 516 to 519 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `516` to `519` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0516` to `model0519` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner129_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `516` to `519`.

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

/-- The tests of the row `516` of cells pass on the stored numbers of the rows `515`,
`516`, `517`, `518`. -/
theorem model0516 :
    modelTest 516 0 1410 entries0515 entries0516 entries0517 entries0518 = true := by
  cega

/-- The tests of the row `517` of cells pass on the stored numbers of the rows `516`,
`517`, `518`, `519`. -/
theorem model0517 :
    modelTest 517 0 1410 entries0516 entries0517 entries0518 entries0519 = true := by
  cega

/-- The tests of the row `518` of cells pass on the stored numbers of the rows `517`,
`518`, `519`, `520`. -/
theorem model0518 :
    modelTest 518 0 1410 entries0517 entries0518 entries0519 entries0520 = true := by
  cega

/-- The tests of the row `519` of cells pass on the stored numbers of the rows `518`,
`519`, `520`, `521`. -/
theorem model0519 :
    modelTest 519 0 1410 entries0518 entries0519 entries0520 entries0521 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `516 ≤ j ≤ 519`. -/
theorem inner129_spec (j : ℕ) (ha : 516 ≤ j) (hb : j ≤ 519) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0515_eq entries0516_eq entries0517_eq entries0518_eq
      model0516
  · exact modelTest_of (by decide) entries0516_eq entries0517_eq entries0518_eq entries0519_eq
      model0517
  · exact modelTest_of (by decide) entries0517_eq entries0518_eq entries0519_eq entries0520_eq
      model0518
  · exact modelTest_of (by decide) entries0518_eq entries0519_eq entries0520_eq entries0521_eq
      model0519

end NavierStokes.Nonuniqueness.Exact.November.Strain
