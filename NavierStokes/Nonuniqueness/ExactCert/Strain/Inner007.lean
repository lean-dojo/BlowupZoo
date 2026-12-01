/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries003
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries004
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes

/-!
# The rows 28 to 31 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `28` to `31` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row.

## Main results

* `model0028` to `model0031` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner007_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `28` to `31`.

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

/-- The tests of the row `28` of cells pass on the stored numbers of the rows `27`,
`28`, `29`, `30`. -/
theorem model0028 :
    modelTest 28 0 1410 entries0027 entries0028 entries0029 entries0030 = true := by
  cega

/-- The tests of the row `29` of cells pass on the stored numbers of the rows `28`,
`29`, `30`, `31`. -/
theorem model0029 :
    modelTest 29 0 1410 entries0028 entries0029 entries0030 entries0031 = true := by
  cega

/-- The tests of the row `30` of cells pass on the stored numbers of the rows `29`,
`30`, `31`, `32`. -/
theorem model0030 :
    modelTest 30 0 1410 entries0029 entries0030 entries0031 entries0032 = true := by
  cega

/-- The tests of the row `31` of cells pass on the stored numbers of the rows `30`,
`31`, `32`, `33`. -/
theorem model0031 :
    modelTest 31 0 1410 entries0030 entries0031 entries0032 entries0033 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `28 ≤ j ≤ 31`. -/
theorem inner007_spec (j : ℕ) (ha : 28 ≤ j) (hb : j ≤ 31) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0027_eq entries0028_eq entries0029_eq entries0030_eq
      model0028
  · exact modelTest_of (by decide) entries0028_eq entries0029_eq entries0030_eq entries0031_eq
      model0029
  · exact modelTest_of (by decide) entries0029_eq entries0030_eq entries0031_eq entries0032_eq
      model0030
  · exact modelTest_of (by decide) entries0030_eq entries0031_eq entries0032_eq entries0033_eq
      model0031

end NavierStokes.Nonuniqueness.Exact.November.Strain
