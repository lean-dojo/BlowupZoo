/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries008
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries009
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner006

/-!
# The rows 72 to 75 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `72` to `75` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0072` to `model0075` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner018_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `72` to `75`.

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

/-- The tests of the row `72` of cells pass on the stored numbers of the rows `71`,
`72`, `73`, `74`. -/
theorem model0072 :
    modelTest 72 0 1410 entries0071 entries0072 entries0073 entries0074 = true := by
  cega

/-- The tests of the row `73` of cells pass on the stored numbers of the rows `72`,
`73`, `74`, `75`. -/
theorem model0073 :
    modelTest 73 0 1410 entries0072 entries0073 entries0074 entries0075 = true := by
  cega

/-- The tests of the row `74` of cells pass on the stored numbers of the rows `73`,
`74`, `75`, `76`. -/
theorem model0074 :
    modelTest 74 0 1410 entries0073 entries0074 entries0075 entries0076 = true := by
  cega

/-- The tests of the row `75` of cells pass on the stored numbers of the rows `74`,
`75`, `76`, `77`. -/
theorem model0075 :
    modelTest 75 0 1410 entries0074 entries0075 entries0076 entries0077 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `72 ≤ j ≤ 75`. -/
theorem inner018_spec (j : ℕ) (ha : 72 ≤ j) (hb : j ≤ 75) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0071_eq entries0072_eq entries0073_eq entries0074_eq
      model0072
  · exact modelTest_of (by decide) entries0072_eq entries0073_eq entries0074_eq entries0075_eq
      model0073
  · exact modelTest_of (by decide) entries0073_eq entries0074_eq entries0075_eq entries0076_eq
      model0074
  · exact modelTest_of (by decide) entries0074_eq entries0075_eq entries0076_eq entries0077_eq
      model0075

end NavierStokes.Nonuniqueness.Exact.November.Strain
