/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries026
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries027
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner041

/-!
# The rows 212 to 215 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `212` to `215` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0212` to `model0215` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner053_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `212` to `215`.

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

/-- The tests of the row `212` of cells pass on the stored numbers of the rows `211`,
`212`, `213`, `214`. -/
theorem model0212 :
    modelTest 212 0 1410 entries0211 entries0212 entries0213 entries0214 = true := by
  cega

/-- The tests of the row `213` of cells pass on the stored numbers of the rows `212`,
`213`, `214`, `215`. -/
theorem model0213 :
    modelTest 213 0 1410 entries0212 entries0213 entries0214 entries0215 = true := by
  cega

/-- The tests of the row `214` of cells pass on the stored numbers of the rows `213`,
`214`, `215`, `216`. -/
theorem model0214 :
    modelTest 214 0 1410 entries0213 entries0214 entries0215 entries0216 = true := by
  cega

/-- The tests of the row `215` of cells pass on the stored numbers of the rows `214`,
`215`, `216`, `217`. -/
theorem model0215 :
    modelTest 215 0 1410 entries0214 entries0215 entries0216 entries0217 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `212 ≤ j ≤ 215`. -/
theorem inner053_spec (j : ℕ) (ha : 212 ≤ j) (hb : j ≤ 215) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0211_eq entries0212_eq entries0213_eq entries0214_eq
      model0212
  · exact modelTest_of (by decide) entries0212_eq entries0213_eq entries0214_eq entries0215_eq
      model0213
  · exact modelTest_of (by decide) entries0213_eq entries0214_eq entries0215_eq entries0216_eq
      model0214
  · exact modelTest_of (by decide) entries0214_eq entries0215_eq entries0216_eq entries0217_eq
      model0215

end NavierStokes.Nonuniqueness.Exact.November.Strain
