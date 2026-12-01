/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries010
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries011
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner010

/-!
# The rows 88 to 91 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `88` to `91` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0088` to `model0091` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner022_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `88` to `91`.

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

/-- The tests of the row `88` of cells pass on the stored numbers of the rows `87`,
`88`, `89`, `90`. -/
theorem model0088 :
    modelTest 88 0 1410 entries0087 entries0088 entries0089 entries0090 = true := by
  cega

/-- The tests of the row `89` of cells pass on the stored numbers of the rows `88`,
`89`, `90`, `91`. -/
theorem model0089 :
    modelTest 89 0 1410 entries0088 entries0089 entries0090 entries0091 = true := by
  cega

/-- The tests of the row `90` of cells pass on the stored numbers of the rows `89`,
`90`, `91`, `92`. -/
theorem model0090 :
    modelTest 90 0 1410 entries0089 entries0090 entries0091 entries0092 = true := by
  cega

/-- The tests of the row `91` of cells pass on the stored numbers of the rows `90`,
`91`, `92`, `93`. -/
theorem model0091 :
    modelTest 91 0 1410 entries0090 entries0091 entries0092 entries0093 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `88 ≤ j ≤ 91`. -/
theorem inner022_spec (j : ℕ) (ha : 88 ≤ j) (hb : j ≤ 91) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0087_eq entries0088_eq entries0089_eq entries0090_eq
      model0088
  · exact modelTest_of (by decide) entries0088_eq entries0089_eq entries0090_eq entries0091_eq
      model0089
  · exact modelTest_of (by decide) entries0089_eq entries0090_eq entries0091_eq entries0092_eq
      model0090
  · exact modelTest_of (by decide) entries0090_eq entries0091_eq entries0092_eq entries0093_eq
      model0091

end NavierStokes.Nonuniqueness.Exact.November.Strain
