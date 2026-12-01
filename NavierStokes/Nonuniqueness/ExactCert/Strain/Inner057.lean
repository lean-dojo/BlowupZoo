/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries028
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries029
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner045

/-!
# The rows 228 to 231 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `228` to `231` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0228` to `model0231` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner057_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `228` to `231`.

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

/-- The tests of the row `228` of cells pass on the stored numbers of the rows `227`,
`228`, `229`, `230`. -/
theorem model0228 :
    modelTest 228 0 1410 entries0227 entries0228 entries0229 entries0230 = true := by
  cega

/-- The tests of the row `229` of cells pass on the stored numbers of the rows `228`,
`229`, `230`, `231`. -/
theorem model0229 :
    modelTest 229 0 1410 entries0228 entries0229 entries0230 entries0231 = true := by
  cega

/-- The tests of the row `230` of cells pass on the stored numbers of the rows `229`,
`230`, `231`, `232`. -/
theorem model0230 :
    modelTest 230 0 1410 entries0229 entries0230 entries0231 entries0232 = true := by
  cega

/-- The tests of the row `231` of cells pass on the stored numbers of the rows `230`,
`231`, `232`, `233`. -/
theorem model0231 :
    modelTest 231 0 1410 entries0230 entries0231 entries0232 entries0233 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `228 ≤ j ≤ 231`. -/
theorem inner057_spec (j : ℕ) (ha : 228 ≤ j) (hb : j ≤ 231) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0227_eq entries0228_eq entries0229_eq entries0230_eq
      model0228
  · exact modelTest_of (by decide) entries0228_eq entries0229_eq entries0230_eq entries0231_eq
      model0229
  · exact modelTest_of (by decide) entries0229_eq entries0230_eq entries0231_eq entries0232_eq
      model0230
  · exact modelTest_of (by decide) entries0230_eq entries0231_eq entries0232_eq entries0233_eq
      model0231

end NavierStokes.Nonuniqueness.Exact.November.Strain
