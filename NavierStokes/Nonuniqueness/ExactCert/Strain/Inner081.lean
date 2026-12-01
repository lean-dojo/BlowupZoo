/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries040
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries041
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner069

/-!
# The rows 324 to 327 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `324` to `327` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0324` to `model0327` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner081_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `324` to `327`.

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

/-- The tests of the row `324` of cells pass on the stored numbers of the rows `323`,
`324`, `325`, `326`. -/
theorem model0324 :
    modelTest 324 0 1410 entries0323 entries0324 entries0325 entries0326 = true := by
  cega

/-- The tests of the row `325` of cells pass on the stored numbers of the rows `324`,
`325`, `326`, `327`. -/
theorem model0325 :
    modelTest 325 0 1410 entries0324 entries0325 entries0326 entries0327 = true := by
  cega

/-- The tests of the row `326` of cells pass on the stored numbers of the rows `325`,
`326`, `327`, `328`. -/
theorem model0326 :
    modelTest 326 0 1410 entries0325 entries0326 entries0327 entries0328 = true := by
  cega

/-- The tests of the row `327` of cells pass on the stored numbers of the rows `326`,
`327`, `328`, `329`. -/
theorem model0327 :
    modelTest 327 0 1410 entries0326 entries0327 entries0328 entries0329 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `324 ≤ j ≤ 327`. -/
theorem inner081_spec (j : ℕ) (ha : 324 ≤ j) (hb : j ≤ 327) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0323_eq entries0324_eq entries0325_eq entries0326_eq
      model0324
  · exact modelTest_of (by decide) entries0324_eq entries0325_eq entries0326_eq entries0327_eq
      model0325
  · exact modelTest_of (by decide) entries0325_eq entries0326_eq entries0327_eq entries0328_eq
      model0326
  · exact modelTest_of (by decide) entries0326_eq entries0327_eq entries0328_eq entries0329_eq
      model0327

end NavierStokes.Nonuniqueness.Exact.November.Strain
