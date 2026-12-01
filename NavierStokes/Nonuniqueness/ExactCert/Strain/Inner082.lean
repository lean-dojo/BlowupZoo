/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries040
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries041
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner070

/-!
# The rows 328 to 331 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `328` to `331` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0328` to `model0331` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner082_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `328` to `331`.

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

/-- The tests of the row `328` of cells pass on the stored numbers of the rows `327`,
`328`, `329`, `330`. -/
theorem model0328 :
    modelTest 328 0 1410 entries0327 entries0328 entries0329 entries0330 = true := by
  cega

/-- The tests of the row `329` of cells pass on the stored numbers of the rows `328`,
`329`, `330`, `331`. -/
theorem model0329 :
    modelTest 329 0 1410 entries0328 entries0329 entries0330 entries0331 = true := by
  cega

/-- The tests of the row `330` of cells pass on the stored numbers of the rows `329`,
`330`, `331`, `332`. -/
theorem model0330 :
    modelTest 330 0 1410 entries0329 entries0330 entries0331 entries0332 = true := by
  cega

/-- The tests of the row `331` of cells pass on the stored numbers of the rows `330`,
`331`, `332`, `333`. -/
theorem model0331 :
    modelTest 331 0 1410 entries0330 entries0331 entries0332 entries0333 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `328 ≤ j ≤ 331`. -/
theorem inner082_spec (j : ℕ) (ha : 328 ≤ j) (hb : j ≤ 331) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0327_eq entries0328_eq entries0329_eq entries0330_eq
      model0328
  · exact modelTest_of (by decide) entries0328_eq entries0329_eq entries0330_eq entries0331_eq
      model0329
  · exact modelTest_of (by decide) entries0329_eq entries0330_eq entries0331_eq entries0332_eq
      model0330
  · exact modelTest_of (by decide) entries0330_eq entries0331_eq entries0332_eq entries0333_eq
      model0331

end NavierStokes.Nonuniqueness.Exact.November.Strain
