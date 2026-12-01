/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries041
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries042
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner072

/-!
# The rows 336 to 339 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `336` to `339` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0336` to `model0339` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner084_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `336` to `339`.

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

/-- The tests of the row `336` of cells pass on the stored numbers of the rows `335`,
`336`, `337`, `338`. -/
theorem model0336 :
    modelTest 336 0 1410 entries0335 entries0336 entries0337 entries0338 = true := by
  cega

/-- The tests of the row `337` of cells pass on the stored numbers of the rows `336`,
`337`, `338`, `339`. -/
theorem model0337 :
    modelTest 337 0 1410 entries0336 entries0337 entries0338 entries0339 = true := by
  cega

/-- The tests of the row `338` of cells pass on the stored numbers of the rows `337`,
`338`, `339`, `340`. -/
theorem model0338 :
    modelTest 338 0 1410 entries0337 entries0338 entries0339 entries0340 = true := by
  cega

/-- The tests of the row `339` of cells pass on the stored numbers of the rows `338`,
`339`, `340`, `341`. -/
theorem model0339 :
    modelTest 339 0 1410 entries0338 entries0339 entries0340 entries0341 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `336 ≤ j ≤ 339`. -/
theorem inner084_spec (j : ℕ) (ha : 336 ≤ j) (hb : j ≤ 339) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0335_eq entries0336_eq entries0337_eq entries0338_eq
      model0336
  · exact modelTest_of (by decide) entries0336_eq entries0337_eq entries0338_eq entries0339_eq
      model0337
  · exact modelTest_of (by decide) entries0337_eq entries0338_eq entries0339_eq entries0340_eq
      model0338
  · exact modelTest_of (by decide) entries0338_eq entries0339_eq entries0340_eq entries0341_eq
      model0339

end NavierStokes.Nonuniqueness.Exact.November.Strain
