/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries031
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries032
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner052

/-!
# The rows 256 to 259 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `256` to `259` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0256` to `model0259` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner064_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `256` to `259`.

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

/-- The tests of the row `256` of cells pass on the stored numbers of the rows `255`,
`256`, `257`, `258`. -/
theorem model0256 :
    modelTest 256 0 1410 entries0255 entries0256 entries0257 entries0258 = true := by
  cega

/-- The tests of the row `257` of cells pass on the stored numbers of the rows `256`,
`257`, `258`, `259`. -/
theorem model0257 :
    modelTest 257 0 1410 entries0256 entries0257 entries0258 entries0259 = true := by
  cega

/-- The tests of the row `258` of cells pass on the stored numbers of the rows `257`,
`258`, `259`, `260`. -/
theorem model0258 :
    modelTest 258 0 1410 entries0257 entries0258 entries0259 entries0260 = true := by
  cega

/-- The tests of the row `259` of cells pass on the stored numbers of the rows `258`,
`259`, `260`, `261`. -/
theorem model0259 :
    modelTest 259 0 1410 entries0258 entries0259 entries0260 entries0261 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `256 ≤ j ≤ 259`. -/
theorem inner064_spec (j : ℕ) (ha : 256 ≤ j) (hb : j ≤ 259) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0255_eq entries0256_eq entries0257_eq entries0258_eq
      model0256
  · exact modelTest_of (by decide) entries0256_eq entries0257_eq entries0258_eq entries0259_eq
      model0257
  · exact modelTest_of (by decide) entries0257_eq entries0258_eq entries0259_eq entries0260_eq
      model0258
  · exact modelTest_of (by decide) entries0258_eq entries0259_eq entries0260_eq entries0261_eq
      model0259

end NavierStokes.Nonuniqueness.Exact.November.Strain
