/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries070
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries071
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner130

/-!
# The rows 568 to 571 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `568` to `571` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0568` to `model0571` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner142_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `568` to `571`.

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

/-- The tests of the row `568` of cells pass on the stored numbers of the rows `567`,
`568`, `569`, `570`. -/
theorem model0568 :
    modelTest 568 0 1410 entries0567 entries0568 entries0569 entries0570 = true := by
  cega

/-- The tests of the row `569` of cells pass on the stored numbers of the rows `568`,
`569`, `570`, `571`. -/
theorem model0569 :
    modelTest 569 0 1410 entries0568 entries0569 entries0570 entries0571 = true := by
  cega

/-- The tests of the row `570` of cells pass on the stored numbers of the rows `569`,
`570`, `571`, `572`. -/
theorem model0570 :
    modelTest 570 0 1410 entries0569 entries0570 entries0571 entries0572 = true := by
  cega

/-- The tests of the row `571` of cells pass on the stored numbers of the rows `570`,
`571`, `572`, `573`. -/
theorem model0571 :
    modelTest 571 0 1410 entries0570 entries0571 entries0572 entries0573 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `568 ≤ j ≤ 571`. -/
theorem inner142_spec (j : ℕ) (ha : 568 ≤ j) (hb : j ≤ 571) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0567_eq entries0568_eq entries0569_eq entries0570_eq
      model0568
  · exact modelTest_of (by decide) entries0568_eq entries0569_eq entries0570_eq entries0571_eq
      model0569
  · exact modelTest_of (by decide) entries0569_eq entries0570_eq entries0571_eq entries0572_eq
      model0570
  · exact modelTest_of (by decide) entries0570_eq entries0571_eq entries0572_eq entries0573_eq
      model0571

end NavierStokes.Nonuniqueness.Exact.November.Strain
