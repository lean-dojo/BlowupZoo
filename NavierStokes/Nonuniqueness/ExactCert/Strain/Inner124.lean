/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries061
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries062
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner112

/-!
# The rows 496 to 499 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `496` to `499` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0496` to `model0499` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner124_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `496` to `499`.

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

/-- The tests of the row `496` of cells pass on the stored numbers of the rows `495`,
`496`, `497`, `498`. -/
theorem model0496 :
    modelTest 496 0 1410 entries0495 entries0496 entries0497 entries0498 = true := by
  cega

/-- The tests of the row `497` of cells pass on the stored numbers of the rows `496`,
`497`, `498`, `499`. -/
theorem model0497 :
    modelTest 497 0 1410 entries0496 entries0497 entries0498 entries0499 = true := by
  cega

/-- The tests of the row `498` of cells pass on the stored numbers of the rows `497`,
`498`, `499`, `500`. -/
theorem model0498 :
    modelTest 498 0 1410 entries0497 entries0498 entries0499 entries0500 = true := by
  cega

/-- The tests of the row `499` of cells pass on the stored numbers of the rows `498`,
`499`, `500`, `501`. -/
theorem model0499 :
    modelTest 499 0 1410 entries0498 entries0499 entries0500 entries0501 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `496 ≤ j ≤ 499`. -/
theorem inner124_spec (j : ℕ) (ha : 496 ≤ j) (hb : j ≤ 499) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0495_eq entries0496_eq entries0497_eq entries0498_eq
      model0496
  · exact modelTest_of (by decide) entries0496_eq entries0497_eq entries0498_eq entries0499_eq
      model0497
  · exact modelTest_of (by decide) entries0497_eq entries0498_eq entries0499_eq entries0500_eq
      model0498
  · exact modelTest_of (by decide) entries0498_eq entries0499_eq entries0500_eq entries0501_eq
      model0499

end NavierStokes.Nonuniqueness.Exact.November.Strain
