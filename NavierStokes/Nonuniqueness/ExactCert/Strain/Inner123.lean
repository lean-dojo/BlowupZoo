/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries061
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries062
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner111

/-!
# The rows 492 to 495 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `492` to `495` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0492` to `model0495` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner123_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `492` to `495`.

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

/-- The tests of the row `492` of cells pass on the stored numbers of the rows `491`,
`492`, `493`, `494`. -/
theorem model0492 :
    modelTest 492 0 1410 entries0491 entries0492 entries0493 entries0494 = true := by
  cega

/-- The tests of the row `493` of cells pass on the stored numbers of the rows `492`,
`493`, `494`, `495`. -/
theorem model0493 :
    modelTest 493 0 1410 entries0492 entries0493 entries0494 entries0495 = true := by
  cega

/-- The tests of the row `494` of cells pass on the stored numbers of the rows `493`,
`494`, `495`, `496`. -/
theorem model0494 :
    modelTest 494 0 1410 entries0493 entries0494 entries0495 entries0496 = true := by
  cega

/-- The tests of the row `495` of cells pass on the stored numbers of the rows `494`,
`495`, `496`, `497`. -/
theorem model0495 :
    modelTest 495 0 1410 entries0494 entries0495 entries0496 entries0497 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `492 ≤ j ≤ 495`. -/
theorem inner123_spec (j : ℕ) (ha : 492 ≤ j) (hb : j ≤ 495) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0491_eq entries0492_eq entries0493_eq entries0494_eq
      model0492
  · exact modelTest_of (by decide) entries0492_eq entries0493_eq entries0494_eq entries0495_eq
      model0493
  · exact modelTest_of (by decide) entries0493_eq entries0494_eq entries0495_eq entries0496_eq
      model0494
  · exact modelTest_of (by decide) entries0494_eq entries0495_eq entries0496_eq entries0497_eq
      model0495

end NavierStokes.Nonuniqueness.Exact.November.Strain
