/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries046
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries047
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner082

/-!
# The rows 376 to 379 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `376` to `379` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0376` to `model0379` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner094_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `376` to `379`.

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

/-- The tests of the row `376` of cells pass on the stored numbers of the rows `375`,
`376`, `377`, `378`. -/
theorem model0376 :
    modelTest 376 0 1410 entries0375 entries0376 entries0377 entries0378 = true := by
  cega

/-- The tests of the row `377` of cells pass on the stored numbers of the rows `376`,
`377`, `378`, `379`. -/
theorem model0377 :
    modelTest 377 0 1410 entries0376 entries0377 entries0378 entries0379 = true := by
  cega

/-- The tests of the row `378` of cells pass on the stored numbers of the rows `377`,
`378`, `379`, `380`. -/
theorem model0378 :
    modelTest 378 0 1410 entries0377 entries0378 entries0379 entries0380 = true := by
  cega

/-- The tests of the row `379` of cells pass on the stored numbers of the rows `378`,
`379`, `380`, `381`. -/
theorem model0379 :
    modelTest 379 0 1410 entries0378 entries0379 entries0380 entries0381 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `376 ≤ j ≤ 379`. -/
theorem inner094_spec (j : ℕ) (ha : 376 ≤ j) (hb : j ≤ 379) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0375_eq entries0376_eq entries0377_eq entries0378_eq
      model0376
  · exact modelTest_of (by decide) entries0376_eq entries0377_eq entries0378_eq entries0379_eq
      model0377
  · exact modelTest_of (by decide) entries0377_eq entries0378_eq entries0379_eq entries0380_eq
      model0378
  · exact modelTest_of (by decide) entries0378_eq entries0379_eq entries0380_eq entries0381_eq
      model0379

end NavierStokes.Nonuniqueness.Exact.November.Strain
