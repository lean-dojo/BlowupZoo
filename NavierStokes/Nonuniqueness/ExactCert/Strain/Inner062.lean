/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries030
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries031
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner050

/-!
# The rows 248 to 251 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `248` to `251` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0248` to `model0251` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner062_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `248` to `251`.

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

/-- The tests of the row `248` of cells pass on the stored numbers of the rows `247`,
`248`, `249`, `250`. -/
theorem model0248 :
    modelTest 248 0 1410 entries0247 entries0248 entries0249 entries0250 = true := by
  cega

/-- The tests of the row `249` of cells pass on the stored numbers of the rows `248`,
`249`, `250`, `251`. -/
theorem model0249 :
    modelTest 249 0 1410 entries0248 entries0249 entries0250 entries0251 = true := by
  cega

/-- The tests of the row `250` of cells pass on the stored numbers of the rows `249`,
`250`, `251`, `252`. -/
theorem model0250 :
    modelTest 250 0 1410 entries0249 entries0250 entries0251 entries0252 = true := by
  cega

/-- The tests of the row `251` of cells pass on the stored numbers of the rows `250`,
`251`, `252`, `253`. -/
theorem model0251 :
    modelTest 251 0 1410 entries0250 entries0251 entries0252 entries0253 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `248 ≤ j ≤ 251`. -/
theorem inner062_spec (j : ℕ) (ha : 248 ≤ j) (hb : j ≤ 251) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0247_eq entries0248_eq entries0249_eq entries0250_eq
      model0248
  · exact modelTest_of (by decide) entries0248_eq entries0249_eq entries0250_eq entries0251_eq
      model0249
  · exact modelTest_of (by decide) entries0249_eq entries0250_eq entries0251_eq entries0252_eq
      model0250
  · exact modelTest_of (by decide) entries0250_eq entries0251_eq entries0252_eq entries0253_eq
      model0251

end NavierStokes.Nonuniqueness.Exact.November.Strain
