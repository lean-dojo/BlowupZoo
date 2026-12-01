/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries039
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries040
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner068

/-!
# The rows 320 to 323 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `320` to `323` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0320` to `model0323` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner080_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `320` to `323`.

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

/-- The tests of the row `320` of cells pass on the stored numbers of the rows `319`,
`320`, `321`, `322`. -/
theorem model0320 :
    modelTest 320 0 1410 entries0319 entries0320 entries0321 entries0322 = true := by
  cega

/-- The tests of the row `321` of cells pass on the stored numbers of the rows `320`,
`321`, `322`, `323`. -/
theorem model0321 :
    modelTest 321 0 1410 entries0320 entries0321 entries0322 entries0323 = true := by
  cega

/-- The tests of the row `322` of cells pass on the stored numbers of the rows `321`,
`322`, `323`, `324`. -/
theorem model0322 :
    modelTest 322 0 1410 entries0321 entries0322 entries0323 entries0324 = true := by
  cega

/-- The tests of the row `323` of cells pass on the stored numbers of the rows `322`,
`323`, `324`, `325`. -/
theorem model0323 :
    modelTest 323 0 1410 entries0322 entries0323 entries0324 entries0325 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `320 ≤ j ≤ 323`. -/
theorem inner080_spec (j : ℕ) (ha : 320 ≤ j) (hb : j ≤ 323) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0319_eq entries0320_eq entries0321_eq entries0322_eq
      model0320
  · exact modelTest_of (by decide) entries0320_eq entries0321_eq entries0322_eq entries0323_eq
      model0321
  · exact modelTest_of (by decide) entries0321_eq entries0322_eq entries0323_eq entries0324_eq
      model0322
  · exact modelTest_of (by decide) entries0322_eq entries0323_eq entries0324_eq entries0325_eq
      model0323

end NavierStokes.Nonuniqueness.Exact.November.Strain
