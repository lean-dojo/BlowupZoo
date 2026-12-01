/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries024
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries025
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner037

/-!
# The rows 196 to 199 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `196` to `199` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0196` to `model0199` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner049_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `196` to `199`.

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

/-- The tests of the row `196` of cells pass on the stored numbers of the rows `195`,
`196`, `197`, `198`. -/
theorem model0196 :
    modelTest 196 0 1410 entries0195 entries0196 entries0197 entries0198 = true := by
  cega

/-- The tests of the row `197` of cells pass on the stored numbers of the rows `196`,
`197`, `198`, `199`. -/
theorem model0197 :
    modelTest 197 0 1410 entries0196 entries0197 entries0198 entries0199 = true := by
  cega

/-- The tests of the row `198` of cells pass on the stored numbers of the rows `197`,
`198`, `199`, `200`. -/
theorem model0198 :
    modelTest 198 0 1410 entries0197 entries0198 entries0199 entries0200 = true := by
  cega

/-- The tests of the row `199` of cells pass on the stored numbers of the rows `198`,
`199`, `200`, `201`. -/
theorem model0199 :
    modelTest 199 0 1410 entries0198 entries0199 entries0200 entries0201 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `196 ≤ j ≤ 199`. -/
theorem inner049_spec (j : ℕ) (ha : 196 ≤ j) (hb : j ≤ 199) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0195_eq entries0196_eq entries0197_eq entries0198_eq
      model0196
  · exact modelTest_of (by decide) entries0196_eq entries0197_eq entries0198_eq entries0199_eq
      model0197
  · exact modelTest_of (by decide) entries0197_eq entries0198_eq entries0199_eq entries0200_eq
      model0198
  · exact modelTest_of (by decide) entries0198_eq entries0199_eq entries0200_eq entries0201_eq
      model0199

end NavierStokes.Nonuniqueness.Exact.November.Strain
