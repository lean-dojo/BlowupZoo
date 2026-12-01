/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries016
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries017
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner022

/-!
# The rows 136 to 139 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `136` to `139` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0136` to `model0139` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner034_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `136` to `139`.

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

/-- The tests of the row `136` of cells pass on the stored numbers of the rows `135`,
`136`, `137`, `138`. -/
theorem model0136 :
    modelTest 136 0 1410 entries0135 entries0136 entries0137 entries0138 = true := by
  cega

/-- The tests of the row `137` of cells pass on the stored numbers of the rows `136`,
`137`, `138`, `139`. -/
theorem model0137 :
    modelTest 137 0 1410 entries0136 entries0137 entries0138 entries0139 = true := by
  cega

/-- The tests of the row `138` of cells pass on the stored numbers of the rows `137`,
`138`, `139`, `140`. -/
theorem model0138 :
    modelTest 138 0 1410 entries0137 entries0138 entries0139 entries0140 = true := by
  cega

/-- The tests of the row `139` of cells pass on the stored numbers of the rows `138`,
`139`, `140`, `141`. -/
theorem model0139 :
    modelTest 139 0 1410 entries0138 entries0139 entries0140 entries0141 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `136 ≤ j ≤ 139`. -/
theorem inner034_spec (j : ℕ) (ha : 136 ≤ j) (hb : j ≤ 139) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0135_eq entries0136_eq entries0137_eq entries0138_eq
      model0136
  · exact modelTest_of (by decide) entries0136_eq entries0137_eq entries0138_eq entries0139_eq
      model0137
  · exact modelTest_of (by decide) entries0137_eq entries0138_eq entries0139_eq entries0140_eq
      model0138
  · exact modelTest_of (by decide) entries0138_eq entries0139_eq entries0140_eq entries0141_eq
      model0139

end NavierStokes.Nonuniqueness.Exact.November.Strain
