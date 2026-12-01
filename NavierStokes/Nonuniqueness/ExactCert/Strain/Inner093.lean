/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries046
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries047
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner081

/-!
# The rows 372 to 375 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `372` to `375` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0372` to `model0375` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner093_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `372` to `375`.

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

/-- The tests of the row `372` of cells pass on the stored numbers of the rows `371`,
`372`, `373`, `374`. -/
theorem model0372 :
    modelTest 372 0 1410 entries0371 entries0372 entries0373 entries0374 = true := by
  cega

/-- The tests of the row `373` of cells pass on the stored numbers of the rows `372`,
`373`, `374`, `375`. -/
theorem model0373 :
    modelTest 373 0 1410 entries0372 entries0373 entries0374 entries0375 = true := by
  cega

/-- The tests of the row `374` of cells pass on the stored numbers of the rows `373`,
`374`, `375`, `376`. -/
theorem model0374 :
    modelTest 374 0 1410 entries0373 entries0374 entries0375 entries0376 = true := by
  cega

/-- The tests of the row `375` of cells pass on the stored numbers of the rows `374`,
`375`, `376`, `377`. -/
theorem model0375 :
    modelTest 375 0 1410 entries0374 entries0375 entries0376 entries0377 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `372 ≤ j ≤ 375`. -/
theorem inner093_spec (j : ℕ) (ha : 372 ≤ j) (hb : j ≤ 375) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0371_eq entries0372_eq entries0373_eq entries0374_eq
      model0372
  · exact modelTest_of (by decide) entries0372_eq entries0373_eq entries0374_eq entries0375_eq
      model0373
  · exact modelTest_of (by decide) entries0373_eq entries0374_eq entries0375_eq entries0376_eq
      model0374
  · exact modelTest_of (by decide) entries0374_eq entries0375_eq entries0376_eq entries0377_eq
      model0375

end NavierStokes.Nonuniqueness.Exact.November.Strain
