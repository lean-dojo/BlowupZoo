/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries004
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries005
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes

/-!
# The rows 36 to 39 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `36` to `39` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row.

## Main results

* `model0036` to `model0039` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner009_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `36` to `39`.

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

/-- The tests of the row `36` of cells pass on the stored numbers of the rows `35`,
`36`, `37`, `38`. -/
theorem model0036 :
    modelTest 36 0 1410 entries0035 entries0036 entries0037 entries0038 = true := by
  cega

/-- The tests of the row `37` of cells pass on the stored numbers of the rows `36`,
`37`, `38`, `39`. -/
theorem model0037 :
    modelTest 37 0 1410 entries0036 entries0037 entries0038 entries0039 = true := by
  cega

/-- The tests of the row `38` of cells pass on the stored numbers of the rows `37`,
`38`, `39`, `40`. -/
theorem model0038 :
    modelTest 38 0 1410 entries0037 entries0038 entries0039 entries0040 = true := by
  cega

/-- The tests of the row `39` of cells pass on the stored numbers of the rows `38`,
`39`, `40`, `41`. -/
theorem model0039 :
    modelTest 39 0 1410 entries0038 entries0039 entries0040 entries0041 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `36 ≤ j ≤ 39`. -/
theorem inner009_spec (j : ℕ) (ha : 36 ≤ j) (hb : j ≤ 39) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0035_eq entries0036_eq entries0037_eq entries0038_eq
      model0036
  · exact modelTest_of (by decide) entries0036_eq entries0037_eq entries0038_eq entries0039_eq
      model0037
  · exact modelTest_of (by decide) entries0037_eq entries0038_eq entries0039_eq entries0040_eq
      model0038
  · exact modelTest_of (by decide) entries0038_eq entries0039_eq entries0040_eq entries0041_eq
      model0039

end NavierStokes.Nonuniqueness.Exact.November.Strain
