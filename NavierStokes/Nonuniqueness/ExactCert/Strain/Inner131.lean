/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries065
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries066
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner119

/-!
# The rows 524 to 527 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `524` to `527` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0524` to `model0527` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner131_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `524` to `527`.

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

/-- The tests of the row `524` of cells pass on the stored numbers of the rows `523`,
`524`, `525`, `526`. -/
theorem model0524 :
    modelTest 524 0 1410 entries0523 entries0524 entries0525 entries0526 = true := by
  cega

/-- The tests of the row `525` of cells pass on the stored numbers of the rows `524`,
`525`, `526`, `527`. -/
theorem model0525 :
    modelTest 525 0 1410 entries0524 entries0525 entries0526 entries0527 = true := by
  cega

/-- The tests of the row `526` of cells pass on the stored numbers of the rows `525`,
`526`, `527`, `528`. -/
theorem model0526 :
    modelTest 526 0 1410 entries0525 entries0526 entries0527 entries0528 = true := by
  cega

/-- The tests of the row `527` of cells pass on the stored numbers of the rows `526`,
`527`, `528`, `529`. -/
theorem model0527 :
    modelTest 527 0 1410 entries0526 entries0527 entries0528 entries0529 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `524 ≤ j ≤ 527`. -/
theorem inner131_spec (j : ℕ) (ha : 524 ≤ j) (hb : j ≤ 527) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0523_eq entries0524_eq entries0525_eq entries0526_eq
      model0524
  · exact modelTest_of (by decide) entries0524_eq entries0525_eq entries0526_eq entries0527_eq
      model0525
  · exact modelTest_of (by decide) entries0525_eq entries0526_eq entries0527_eq entries0528_eq
      model0526
  · exact modelTest_of (by decide) entries0526_eq entries0527_eq entries0528_eq entries0529_eq
      model0527

end NavierStokes.Nonuniqueness.Exact.November.Strain
