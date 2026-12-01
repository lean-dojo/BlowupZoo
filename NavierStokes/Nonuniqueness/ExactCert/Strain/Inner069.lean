/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries034
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries035
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner057

/-!
# The rows 276 to 279 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `276` to `279` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0276` to `model0279` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner069_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `276` to `279`.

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

/-- The tests of the row `276` of cells pass on the stored numbers of the rows `275`,
`276`, `277`, `278`. -/
theorem model0276 :
    modelTest 276 0 1410 entries0275 entries0276 entries0277 entries0278 = true := by
  cega

/-- The tests of the row `277` of cells pass on the stored numbers of the rows `276`,
`277`, `278`, `279`. -/
theorem model0277 :
    modelTest 277 0 1410 entries0276 entries0277 entries0278 entries0279 = true := by
  cega

/-- The tests of the row `278` of cells pass on the stored numbers of the rows `277`,
`278`, `279`, `280`. -/
theorem model0278 :
    modelTest 278 0 1410 entries0277 entries0278 entries0279 entries0280 = true := by
  cega

/-- The tests of the row `279` of cells pass on the stored numbers of the rows `278`,
`279`, `280`, `281`. -/
theorem model0279 :
    modelTest 279 0 1410 entries0278 entries0279 entries0280 entries0281 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `276 ≤ j ≤ 279`. -/
theorem inner069_spec (j : ℕ) (ha : 276 ≤ j) (hb : j ≤ 279) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0275_eq entries0276_eq entries0277_eq entries0278_eq
      model0276
  · exact modelTest_of (by decide) entries0276_eq entries0277_eq entries0278_eq entries0279_eq
      model0277
  · exact modelTest_of (by decide) entries0277_eq entries0278_eq entries0279_eq entries0280_eq
      model0278
  · exact modelTest_of (by decide) entries0278_eq entries0279_eq entries0280_eq entries0281_eq
      model0279

end NavierStokes.Nonuniqueness.Exact.November.Strain
