/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries065
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries066
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner120

/-!
# The rows 528 to 531 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `528` to `531` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0528` to `model0531` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner132_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `528` to `531`.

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

/-- The tests of the row `528` of cells pass on the stored numbers of the rows `527`,
`528`, `529`, `530`. -/
theorem model0528 :
    modelTest 528 0 1410 entries0527 entries0528 entries0529 entries0530 = true := by
  cega

/-- The tests of the row `529` of cells pass on the stored numbers of the rows `528`,
`529`, `530`, `531`. -/
theorem model0529 :
    modelTest 529 0 1410 entries0528 entries0529 entries0530 entries0531 = true := by
  cega

/-- The tests of the row `530` of cells pass on the stored numbers of the rows `529`,
`530`, `531`, `532`. -/
theorem model0530 :
    modelTest 530 0 1410 entries0529 entries0530 entries0531 entries0532 = true := by
  cega

/-- The tests of the row `531` of cells pass on the stored numbers of the rows `530`,
`531`, `532`, `533`. -/
theorem model0531 :
    modelTest 531 0 1410 entries0530 entries0531 entries0532 entries0533 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `528 ≤ j ≤ 531`. -/
theorem inner132_spec (j : ℕ) (ha : 528 ≤ j) (hb : j ≤ 531) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0527_eq entries0528_eq entries0529_eq entries0530_eq
      model0528
  · exact modelTest_of (by decide) entries0528_eq entries0529_eq entries0530_eq entries0531_eq
      model0529
  · exact modelTest_of (by decide) entries0529_eq entries0530_eq entries0531_eq entries0532_eq
      model0530
  · exact modelTest_of (by decide) entries0530_eq entries0531_eq entries0532_eq entries0533_eq
      model0531

end NavierStokes.Nonuniqueness.Exact.November.Strain
