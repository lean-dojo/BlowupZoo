/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries087
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries088
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner163

/-!
# The rows 700 to 703 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `700` to `703` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0700` to `model0703` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner175_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `700` to `703`.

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

/-- The tests of the row `700` of cells pass on the stored numbers of the rows `699`,
`700`, `701`, `702`. -/
theorem model0700 :
    modelTest 700 0 1410 entries0699 entries0700 entries0701 entries0702 = true := by
  cega

/-- The tests of the row `701` of cells pass on the stored numbers of the rows `700`,
`701`, `702`, `703`. -/
theorem model0701 :
    modelTest 701 0 1410 entries0700 entries0701 entries0702 entries0703 = true := by
  cega

/-- The tests of the row `702` of cells pass on the stored numbers of the rows `701`,
`702`, `703`, `704`. -/
theorem model0702 :
    modelTest 702 0 1410 entries0701 entries0702 entries0703 entries0704 = true := by
  cega

/-- The tests of the row `703` of cells pass on the stored numbers of the rows `702`,
`703`, `704`, `705`. -/
theorem model0703 :
    modelTest 703 0 1410 entries0702 entries0703 entries0704 entries0705 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `700 ≤ j ≤ 703`. -/
theorem inner175_spec (j : ℕ) (ha : 700 ≤ j) (hb : j ≤ 703) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0699_eq entries0700_eq entries0701_eq entries0702_eq
      model0700
  · exact modelTest_of (by decide) entries0700_eq entries0701_eq entries0702_eq entries0703_eq
      model0701
  · exact modelTest_of (by decide) entries0701_eq entries0702_eq entries0703_eq entries0704_eq
      model0702
  · exact modelTest_of (by decide) entries0702_eq entries0703_eq entries0704_eq entries0705_eq
      model0703

end NavierStokes.Nonuniqueness.Exact.November.Strain
