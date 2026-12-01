/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries035
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries036
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner059

/-!
# The rows 284 to 287 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `284` to `287` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0284` to `model0287` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner071_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `284` to `287`.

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

/-- The tests of the row `284` of cells pass on the stored numbers of the rows `283`,
`284`, `285`, `286`. -/
theorem model0284 :
    modelTest 284 0 1410 entries0283 entries0284 entries0285 entries0286 = true := by
  cega

/-- The tests of the row `285` of cells pass on the stored numbers of the rows `284`,
`285`, `286`, `287`. -/
theorem model0285 :
    modelTest 285 0 1410 entries0284 entries0285 entries0286 entries0287 = true := by
  cega

/-- The tests of the row `286` of cells pass on the stored numbers of the rows `285`,
`286`, `287`, `288`. -/
theorem model0286 :
    modelTest 286 0 1410 entries0285 entries0286 entries0287 entries0288 = true := by
  cega

/-- The tests of the row `287` of cells pass on the stored numbers of the rows `286`,
`287`, `288`, `289`. -/
theorem model0287 :
    modelTest 287 0 1410 entries0286 entries0287 entries0288 entries0289 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `284 ≤ j ≤ 287`. -/
theorem inner071_spec (j : ℕ) (ha : 284 ≤ j) (hb : j ≤ 287) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0283_eq entries0284_eq entries0285_eq entries0286_eq
      model0284
  · exact modelTest_of (by decide) entries0284_eq entries0285_eq entries0286_eq entries0287_eq
      model0285
  · exact modelTest_of (by decide) entries0285_eq entries0286_eq entries0287_eq entries0288_eq
      model0286
  · exact modelTest_of (by decide) entries0286_eq entries0287_eq entries0288_eq entries0289_eq
      model0287

end NavierStokes.Nonuniqueness.Exact.November.Strain
