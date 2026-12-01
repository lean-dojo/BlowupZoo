/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries064
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries065
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner118

/-!
# The rows 520 to 523 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `520` to `523` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0520` to `model0523` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner130_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `520` to `523`.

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

/-- The tests of the row `520` of cells pass on the stored numbers of the rows `519`,
`520`, `521`, `522`. -/
theorem model0520 :
    modelTest 520 0 1410 entries0519 entries0520 entries0521 entries0522 = true := by
  cega

/-- The tests of the row `521` of cells pass on the stored numbers of the rows `520`,
`521`, `522`, `523`. -/
theorem model0521 :
    modelTest 521 0 1410 entries0520 entries0521 entries0522 entries0523 = true := by
  cega

/-- The tests of the row `522` of cells pass on the stored numbers of the rows `521`,
`522`, `523`, `524`. -/
theorem model0522 :
    modelTest 522 0 1410 entries0521 entries0522 entries0523 entries0524 = true := by
  cega

/-- The tests of the row `523` of cells pass on the stored numbers of the rows `522`,
`523`, `524`, `525`. -/
theorem model0523 :
    modelTest 523 0 1410 entries0522 entries0523 entries0524 entries0525 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `520 ≤ j ≤ 523`. -/
theorem inner130_spec (j : ℕ) (ha : 520 ≤ j) (hb : j ≤ 523) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0519_eq entries0520_eq entries0521_eq entries0522_eq
      model0520
  · exact modelTest_of (by decide) entries0520_eq entries0521_eq entries0522_eq entries0523_eq
      model0521
  · exact modelTest_of (by decide) entries0521_eq entries0522_eq entries0523_eq entries0524_eq
      model0522
  · exact modelTest_of (by decide) entries0522_eq entries0523_eq entries0524_eq entries0525_eq
      model0523

end NavierStokes.Nonuniqueness.Exact.November.Strain
