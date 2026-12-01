/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries060
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries061
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner109

/-!
# The rows 484 to 487 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `484` to `487` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0484` to `model0487` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner121_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `484` to `487`.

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

/-- The tests of the row `484` of cells pass on the stored numbers of the rows `483`,
`484`, `485`, `486`. -/
theorem model0484 :
    modelTest 484 0 1410 entries0483 entries0484 entries0485 entries0486 = true := by
  cega

/-- The tests of the row `485` of cells pass on the stored numbers of the rows `484`,
`485`, `486`, `487`. -/
theorem model0485 :
    modelTest 485 0 1410 entries0484 entries0485 entries0486 entries0487 = true := by
  cega

/-- The tests of the row `486` of cells pass on the stored numbers of the rows `485`,
`486`, `487`, `488`. -/
theorem model0486 :
    modelTest 486 0 1410 entries0485 entries0486 entries0487 entries0488 = true := by
  cega

/-- The tests of the row `487` of cells pass on the stored numbers of the rows `486`,
`487`, `488`, `489`. -/
theorem model0487 :
    modelTest 487 0 1410 entries0486 entries0487 entries0488 entries0489 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `484 ≤ j ≤ 487`. -/
theorem inner121_spec (j : ℕ) (ha : 484 ≤ j) (hb : j ≤ 487) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0483_eq entries0484_eq entries0485_eq entries0486_eq
      model0484
  · exact modelTest_of (by decide) entries0484_eq entries0485_eq entries0486_eq entries0487_eq
      model0485
  · exact modelTest_of (by decide) entries0485_eq entries0486_eq entries0487_eq entries0488_eq
      model0486
  · exact modelTest_of (by decide) entries0486_eq entries0487_eq entries0488_eq entries0489_eq
      model0487

end NavierStokes.Nonuniqueness.Exact.November.Strain
