/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries011
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries012
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner012

/-!
# The rows 96 to 99 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `96` to `99` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0096` to `model0099` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner024_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `96` to `99`.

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

/-- The tests of the row `96` of cells pass on the stored numbers of the rows `95`,
`96`, `97`, `98`. -/
theorem model0096 :
    modelTest 96 0 1410 entries0095 entries0096 entries0097 entries0098 = true := by
  cega

/-- The tests of the row `97` of cells pass on the stored numbers of the rows `96`,
`97`, `98`, `99`. -/
theorem model0097 :
    modelTest 97 0 1410 entries0096 entries0097 entries0098 entries0099 = true := by
  cega

/-- The tests of the row `98` of cells pass on the stored numbers of the rows `97`,
`98`, `99`, `100`. -/
theorem model0098 :
    modelTest 98 0 1410 entries0097 entries0098 entries0099 entries0100 = true := by
  cega

/-- The tests of the row `99` of cells pass on the stored numbers of the rows `98`,
`99`, `100`, `101`. -/
theorem model0099 :
    modelTest 99 0 1410 entries0098 entries0099 entries0100 entries0101 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `96 ≤ j ≤ 99`. -/
theorem inner024_spec (j : ℕ) (ha : 96 ≤ j) (hb : j ≤ 99) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0095_eq entries0096_eq entries0097_eq entries0098_eq
      model0096
  · exact modelTest_of (by decide) entries0096_eq entries0097_eq entries0098_eq entries0099_eq
      model0097
  · exact modelTest_of (by decide) entries0097_eq entries0098_eq entries0099_eq entries0100_eq
      model0098
  · exact modelTest_of (by decide) entries0098_eq entries0099_eq entries0100_eq entries0101_eq
      model0099

end NavierStokes.Nonuniqueness.Exact.November.Strain
