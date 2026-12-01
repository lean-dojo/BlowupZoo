/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries045
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries046
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner080

/-!
# The rows 368 to 371 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `368` to `371` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0368` to `model0371` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner092_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `368` to `371`.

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

/-- The tests of the row `368` of cells pass on the stored numbers of the rows `367`,
`368`, `369`, `370`. -/
theorem model0368 :
    modelTest 368 0 1410 entries0367 entries0368 entries0369 entries0370 = true := by
  cega

/-- The tests of the row `369` of cells pass on the stored numbers of the rows `368`,
`369`, `370`, `371`. -/
theorem model0369 :
    modelTest 369 0 1410 entries0368 entries0369 entries0370 entries0371 = true := by
  cega

/-- The tests of the row `370` of cells pass on the stored numbers of the rows `369`,
`370`, `371`, `372`. -/
theorem model0370 :
    modelTest 370 0 1410 entries0369 entries0370 entries0371 entries0372 = true := by
  cega

/-- The tests of the row `371` of cells pass on the stored numbers of the rows `370`,
`371`, `372`, `373`. -/
theorem model0371 :
    modelTest 371 0 1410 entries0370 entries0371 entries0372 entries0373 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `368 ≤ j ≤ 371`. -/
theorem inner092_spec (j : ℕ) (ha : 368 ≤ j) (hb : j ≤ 371) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0367_eq entries0368_eq entries0369_eq entries0370_eq
      model0368
  · exact modelTest_of (by decide) entries0368_eq entries0369_eq entries0370_eq entries0371_eq
      model0369
  · exact modelTest_of (by decide) entries0369_eq entries0370_eq entries0371_eq entries0372_eq
      model0370
  · exact modelTest_of (by decide) entries0370_eq entries0371_eq entries0372_eq entries0373_eq
      model0371

end NavierStokes.Nonuniqueness.Exact.November.Strain
