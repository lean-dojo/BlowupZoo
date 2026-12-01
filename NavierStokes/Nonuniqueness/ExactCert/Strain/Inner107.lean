/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries053
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries054
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner095

/-!
# The rows 428 to 431 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `428` to `431` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0428` to `model0431` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner107_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `428` to `431`.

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

/-- The tests of the row `428` of cells pass on the stored numbers of the rows `427`,
`428`, `429`, `430`. -/
theorem model0428 :
    modelTest 428 0 1410 entries0427 entries0428 entries0429 entries0430 = true := by
  cega

/-- The tests of the row `429` of cells pass on the stored numbers of the rows `428`,
`429`, `430`, `431`. -/
theorem model0429 :
    modelTest 429 0 1410 entries0428 entries0429 entries0430 entries0431 = true := by
  cega

/-- The tests of the row `430` of cells pass on the stored numbers of the rows `429`,
`430`, `431`, `432`. -/
theorem model0430 :
    modelTest 430 0 1410 entries0429 entries0430 entries0431 entries0432 = true := by
  cega

/-- The tests of the row `431` of cells pass on the stored numbers of the rows `430`,
`431`, `432`, `433`. -/
theorem model0431 :
    modelTest 431 0 1410 entries0430 entries0431 entries0432 entries0433 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `428 ≤ j ≤ 431`. -/
theorem inner107_spec (j : ℕ) (ha : 428 ≤ j) (hb : j ≤ 431) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0427_eq entries0428_eq entries0429_eq entries0430_eq
      model0428
  · exact modelTest_of (by decide) entries0428_eq entries0429_eq entries0430_eq entries0431_eq
      model0429
  · exact modelTest_of (by decide) entries0429_eq entries0430_eq entries0431_eq entries0432_eq
      model0430
  · exact modelTest_of (by decide) entries0430_eq entries0431_eq entries0432_eq entries0433_eq
      model0431

end NavierStokes.Nonuniqueness.Exact.November.Strain
