/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries056
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries057
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner101

/-!
# The rows 452 to 455 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `452` to `455` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0452` to `model0455` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner113_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `452` to `455`.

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

/-- The tests of the row `452` of cells pass on the stored numbers of the rows `451`,
`452`, `453`, `454`. -/
theorem model0452 :
    modelTest 452 0 1410 entries0451 entries0452 entries0453 entries0454 = true := by
  cega

/-- The tests of the row `453` of cells pass on the stored numbers of the rows `452`,
`453`, `454`, `455`. -/
theorem model0453 :
    modelTest 453 0 1410 entries0452 entries0453 entries0454 entries0455 = true := by
  cega

/-- The tests of the row `454` of cells pass on the stored numbers of the rows `453`,
`454`, `455`, `456`. -/
theorem model0454 :
    modelTest 454 0 1410 entries0453 entries0454 entries0455 entries0456 = true := by
  cega

/-- The tests of the row `455` of cells pass on the stored numbers of the rows `454`,
`455`, `456`, `457`. -/
theorem model0455 :
    modelTest 455 0 1410 entries0454 entries0455 entries0456 entries0457 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `452 ≤ j ≤ 455`. -/
theorem inner113_spec (j : ℕ) (ha : 452 ≤ j) (hb : j ≤ 455) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0451_eq entries0452_eq entries0453_eq entries0454_eq
      model0452
  · exact modelTest_of (by decide) entries0452_eq entries0453_eq entries0454_eq entries0455_eq
      model0453
  · exact modelTest_of (by decide) entries0453_eq entries0454_eq entries0455_eq entries0456_eq
      model0454
  · exact modelTest_of (by decide) entries0454_eq entries0455_eq entries0456_eq entries0457_eq
      model0455

end NavierStokes.Nonuniqueness.Exact.November.Strain
