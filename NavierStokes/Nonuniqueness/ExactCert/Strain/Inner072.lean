/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries035
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries036
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner060

/-!
# The rows 288 to 291 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `288` to `291` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0288` to `model0291` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner072_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `288` to `291`.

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

/-- The tests of the row `288` of cells pass on the stored numbers of the rows `287`,
`288`, `289`, `290`. -/
theorem model0288 :
    modelTest 288 0 1410 entries0287 entries0288 entries0289 entries0290 = true := by
  cega

/-- The tests of the row `289` of cells pass on the stored numbers of the rows `288`,
`289`, `290`, `291`. -/
theorem model0289 :
    modelTest 289 0 1410 entries0288 entries0289 entries0290 entries0291 = true := by
  cega

/-- The tests of the row `290` of cells pass on the stored numbers of the rows `289`,
`290`, `291`, `292`. -/
theorem model0290 :
    modelTest 290 0 1410 entries0289 entries0290 entries0291 entries0292 = true := by
  cega

/-- The tests of the row `291` of cells pass on the stored numbers of the rows `290`,
`291`, `292`, `293`. -/
theorem model0291 :
    modelTest 291 0 1410 entries0290 entries0291 entries0292 entries0293 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `288 ≤ j ≤ 291`. -/
theorem inner072_spec (j : ℕ) (ha : 288 ≤ j) (hb : j ≤ 291) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0287_eq entries0288_eq entries0289_eq entries0290_eq
      model0288
  · exact modelTest_of (by decide) entries0288_eq entries0289_eq entries0290_eq entries0291_eq
      model0289
  · exact modelTest_of (by decide) entries0289_eq entries0290_eq entries0291_eq entries0292_eq
      model0290
  · exact modelTest_of (by decide) entries0290_eq entries0291_eq entries0292_eq entries0293_eq
      model0291

end NavierStokes.Nonuniqueness.Exact.November.Strain
