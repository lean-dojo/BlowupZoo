/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries012
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries013
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner013

/-!
# The rows 100 to 103 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `100` to `103` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0100` to `model0103` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner025_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `100` to `103`.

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

/-- The tests of the row `100` of cells pass on the stored numbers of the rows `99`,
`100`, `101`, `102`. -/
theorem model0100 :
    modelTest 100 0 1410 entries0099 entries0100 entries0101 entries0102 = true := by
  cega

/-- The tests of the row `101` of cells pass on the stored numbers of the rows `100`,
`101`, `102`, `103`. -/
theorem model0101 :
    modelTest 101 0 1410 entries0100 entries0101 entries0102 entries0103 = true := by
  cega

/-- The tests of the row `102` of cells pass on the stored numbers of the rows `101`,
`102`, `103`, `104`. -/
theorem model0102 :
    modelTest 102 0 1410 entries0101 entries0102 entries0103 entries0104 = true := by
  cega

/-- The tests of the row `103` of cells pass on the stored numbers of the rows `102`,
`103`, `104`, `105`. -/
theorem model0103 :
    modelTest 103 0 1410 entries0102 entries0103 entries0104 entries0105 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `100 ≤ j ≤ 103`. -/
theorem inner025_spec (j : ℕ) (ha : 100 ≤ j) (hb : j ≤ 103) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0099_eq entries0100_eq entries0101_eq entries0102_eq
      model0100
  · exact modelTest_of (by decide) entries0100_eq entries0101_eq entries0102_eq entries0103_eq
      model0101
  · exact modelTest_of (by decide) entries0101_eq entries0102_eq entries0103_eq entries0104_eq
      model0102
  · exact modelTest_of (by decide) entries0102_eq entries0103_eq entries0104_eq entries0105_eq
      model0103

end NavierStokes.Nonuniqueness.Exact.November.Strain
