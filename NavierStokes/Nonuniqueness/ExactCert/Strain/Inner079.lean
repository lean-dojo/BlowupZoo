/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries039
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries040
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner067

/-!
# The rows 316 to 319 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `316` to `319` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0316` to `model0319` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner079_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `316` to `319`.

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

/-- The tests of the row `316` of cells pass on the stored numbers of the rows `315`,
`316`, `317`, `318`. -/
theorem model0316 :
    modelTest 316 0 1410 entries0315 entries0316 entries0317 entries0318 = true := by
  cega

/-- The tests of the row `317` of cells pass on the stored numbers of the rows `316`,
`317`, `318`, `319`. -/
theorem model0317 :
    modelTest 317 0 1410 entries0316 entries0317 entries0318 entries0319 = true := by
  cega

/-- The tests of the row `318` of cells pass on the stored numbers of the rows `317`,
`318`, `319`, `320`. -/
theorem model0318 :
    modelTest 318 0 1410 entries0317 entries0318 entries0319 entries0320 = true := by
  cega

/-- The tests of the row `319` of cells pass on the stored numbers of the rows `318`,
`319`, `320`, `321`. -/
theorem model0319 :
    modelTest 319 0 1410 entries0318 entries0319 entries0320 entries0321 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `316 ≤ j ≤ 319`. -/
theorem inner079_spec (j : ℕ) (ha : 316 ≤ j) (hb : j ≤ 319) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0315_eq entries0316_eq entries0317_eq entries0318_eq
      model0316
  · exact modelTest_of (by decide) entries0316_eq entries0317_eq entries0318_eq entries0319_eq
      model0317
  · exact modelTest_of (by decide) entries0317_eq entries0318_eq entries0319_eq entries0320_eq
      model0318
  · exact modelTest_of (by decide) entries0318_eq entries0319_eq entries0320_eq entries0321_eq
      model0319

end NavierStokes.Nonuniqueness.Exact.November.Strain
