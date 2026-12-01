/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries005
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries006
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner000

/-!
# The rows 48 to 51 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `48` to `51` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0048` to `model0051` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner012_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `48` to `51`.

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

/-- The tests of the row `48` of cells pass on the stored numbers of the rows `47`,
`48`, `49`, `50`. -/
theorem model0048 :
    modelTest 48 0 1410 entries0047 entries0048 entries0049 entries0050 = true := by
  cega

/-- The tests of the row `49` of cells pass on the stored numbers of the rows `48`,
`49`, `50`, `51`. -/
theorem model0049 :
    modelTest 49 0 1410 entries0048 entries0049 entries0050 entries0051 = true := by
  cega

/-- The tests of the row `50` of cells pass on the stored numbers of the rows `49`,
`50`, `51`, `52`. -/
theorem model0050 :
    modelTest 50 0 1410 entries0049 entries0050 entries0051 entries0052 = true := by
  cega

/-- The tests of the row `51` of cells pass on the stored numbers of the rows `50`,
`51`, `52`, `53`. -/
theorem model0051 :
    modelTest 51 0 1410 entries0050 entries0051 entries0052 entries0053 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `48 ≤ j ≤ 51`. -/
theorem inner012_spec (j : ℕ) (ha : 48 ≤ j) (hb : j ≤ 51) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0047_eq entries0048_eq entries0049_eq entries0050_eq
      model0048
  · exact modelTest_of (by decide) entries0048_eq entries0049_eq entries0050_eq entries0051_eq
      model0049
  · exact modelTest_of (by decide) entries0049_eq entries0050_eq entries0051_eq entries0052_eq
      model0050
  · exact modelTest_of (by decide) entries0050_eq entries0051_eq entries0052_eq entries0053_eq
      model0051

end NavierStokes.Nonuniqueness.Exact.November.Strain
