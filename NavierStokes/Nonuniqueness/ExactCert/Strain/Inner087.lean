/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries043
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries044
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner075

/-!
# The rows 348 to 351 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `348` to `351` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0348` to `model0351` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner087_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `348` to `351`.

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

/-- The tests of the row `348` of cells pass on the stored numbers of the rows `347`,
`348`, `349`, `350`. -/
theorem model0348 :
    modelTest 348 0 1410 entries0347 entries0348 entries0349 entries0350 = true := by
  cega

/-- The tests of the row `349` of cells pass on the stored numbers of the rows `348`,
`349`, `350`, `351`. -/
theorem model0349 :
    modelTest 349 0 1410 entries0348 entries0349 entries0350 entries0351 = true := by
  cega

/-- The tests of the row `350` of cells pass on the stored numbers of the rows `349`,
`350`, `351`, `352`. -/
theorem model0350 :
    modelTest 350 0 1410 entries0349 entries0350 entries0351 entries0352 = true := by
  cega

/-- The tests of the row `351` of cells pass on the stored numbers of the rows `350`,
`351`, `352`, `353`. -/
theorem model0351 :
    modelTest 351 0 1410 entries0350 entries0351 entries0352 entries0353 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `348 ≤ j ≤ 351`. -/
theorem inner087_spec (j : ℕ) (ha : 348 ≤ j) (hb : j ≤ 351) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0347_eq entries0348_eq entries0349_eq entries0350_eq
      model0348
  · exact modelTest_of (by decide) entries0348_eq entries0349_eq entries0350_eq entries0351_eq
      model0349
  · exact modelTest_of (by decide) entries0349_eq entries0350_eq entries0351_eq entries0352_eq
      model0350
  · exact modelTest_of (by decide) entries0350_eq entries0351_eq entries0352_eq entries0353_eq
      model0351

end NavierStokes.Nonuniqueness.Exact.November.Strain
