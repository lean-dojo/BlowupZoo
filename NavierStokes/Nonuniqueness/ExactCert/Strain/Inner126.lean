/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries062
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries063
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner114

/-!
# The rows 504 to 507 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `504` to `507` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0504` to `model0507` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner126_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `504` to `507`.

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

/-- The tests of the row `504` of cells pass on the stored numbers of the rows `503`,
`504`, `505`, `506`. -/
theorem model0504 :
    modelTest 504 0 1410 entries0503 entries0504 entries0505 entries0506 = true := by
  cega

/-- The tests of the row `505` of cells pass on the stored numbers of the rows `504`,
`505`, `506`, `507`. -/
theorem model0505 :
    modelTest 505 0 1410 entries0504 entries0505 entries0506 entries0507 = true := by
  cega

/-- The tests of the row `506` of cells pass on the stored numbers of the rows `505`,
`506`, `507`, `508`. -/
theorem model0506 :
    modelTest 506 0 1410 entries0505 entries0506 entries0507 entries0508 = true := by
  cega

/-- The tests of the row `507` of cells pass on the stored numbers of the rows `506`,
`507`, `508`, `509`. -/
theorem model0507 :
    modelTest 507 0 1410 entries0506 entries0507 entries0508 entries0509 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `504 ≤ j ≤ 507`. -/
theorem inner126_spec (j : ℕ) (ha : 504 ≤ j) (hb : j ≤ 507) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0503_eq entries0504_eq entries0505_eq entries0506_eq
      model0504
  · exact modelTest_of (by decide) entries0504_eq entries0505_eq entries0506_eq entries0507_eq
      model0505
  · exact modelTest_of (by decide) entries0505_eq entries0506_eq entries0507_eq entries0508_eq
      model0506
  · exact modelTest_of (by decide) entries0506_eq entries0507_eq entries0508_eq entries0509_eq
      model0507

end NavierStokes.Nonuniqueness.Exact.November.Strain
