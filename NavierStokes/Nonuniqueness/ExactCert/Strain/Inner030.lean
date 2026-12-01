/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries014
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries015
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner018

/-!
# The rows 120 to 123 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `120` to `123` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0120` to `model0123` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner030_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `120` to `123`.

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

/-- The tests of the row `120` of cells pass on the stored numbers of the rows `119`,
`120`, `121`, `122`. -/
theorem model0120 :
    modelTest 120 0 1410 entries0119 entries0120 entries0121 entries0122 = true := by
  cega

/-- The tests of the row `121` of cells pass on the stored numbers of the rows `120`,
`121`, `122`, `123`. -/
theorem model0121 :
    modelTest 121 0 1410 entries0120 entries0121 entries0122 entries0123 = true := by
  cega

/-- The tests of the row `122` of cells pass on the stored numbers of the rows `121`,
`122`, `123`, `124`. -/
theorem model0122 :
    modelTest 122 0 1410 entries0121 entries0122 entries0123 entries0124 = true := by
  cega

/-- The tests of the row `123` of cells pass on the stored numbers of the rows `122`,
`123`, `124`, `125`. -/
theorem model0123 :
    modelTest 123 0 1410 entries0122 entries0123 entries0124 entries0125 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `120 ≤ j ≤ 123`. -/
theorem inner030_spec (j : ℕ) (ha : 120 ≤ j) (hb : j ≤ 123) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0119_eq entries0120_eq entries0121_eq entries0122_eq
      model0120
  · exact modelTest_of (by decide) entries0120_eq entries0121_eq entries0122_eq entries0123_eq
      model0121
  · exact modelTest_of (by decide) entries0121_eq entries0122_eq entries0123_eq entries0124_eq
      model0122
  · exact modelTest_of (by decide) entries0122_eq entries0123_eq entries0124_eq entries0125_eq
      model0123

end NavierStokes.Nonuniqueness.Exact.November.Strain
