/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries031
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries032
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner051

/-!
# The rows 252 to 255 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `252` to `255` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0252` to `model0255` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner063_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `252` to `255`.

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

/-- The tests of the row `252` of cells pass on the stored numbers of the rows `251`,
`252`, `253`, `254`. -/
theorem model0252 :
    modelTest 252 0 1410 entries0251 entries0252 entries0253 entries0254 = true := by
  cega

/-- The tests of the row `253` of cells pass on the stored numbers of the rows `252`,
`253`, `254`, `255`. -/
theorem model0253 :
    modelTest 253 0 1410 entries0252 entries0253 entries0254 entries0255 = true := by
  cega

/-- The tests of the row `254` of cells pass on the stored numbers of the rows `253`,
`254`, `255`, `256`. -/
theorem model0254 :
    modelTest 254 0 1410 entries0253 entries0254 entries0255 entries0256 = true := by
  cega

/-- The tests of the row `255` of cells pass on the stored numbers of the rows `254`,
`255`, `256`, `257`. -/
theorem model0255 :
    modelTest 255 0 1410 entries0254 entries0255 entries0256 entries0257 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `252 ≤ j ≤ 255`. -/
theorem inner063_spec (j : ℕ) (ha : 252 ≤ j) (hb : j ≤ 255) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0251_eq entries0252_eq entries0253_eq entries0254_eq
      model0252
  · exact modelTest_of (by decide) entries0252_eq entries0253_eq entries0254_eq entries0255_eq
      model0253
  · exact modelTest_of (by decide) entries0253_eq entries0254_eq entries0255_eq entries0256_eq
      model0254
  · exact modelTest_of (by decide) entries0254_eq entries0255_eq entries0256_eq entries0257_eq
      model0255

end NavierStokes.Nonuniqueness.Exact.November.Strain
