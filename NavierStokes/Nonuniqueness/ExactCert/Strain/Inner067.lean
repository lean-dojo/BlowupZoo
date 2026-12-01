/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries033
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries034
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner055

/-!
# The rows 268 to 271 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `268` to `271` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0268` to `model0271` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner067_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `268` to `271`.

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

/-- The tests of the row `268` of cells pass on the stored numbers of the rows `267`,
`268`, `269`, `270`. -/
theorem model0268 :
    modelTest 268 0 1410 entries0267 entries0268 entries0269 entries0270 = true := by
  cega

/-- The tests of the row `269` of cells pass on the stored numbers of the rows `268`,
`269`, `270`, `271`. -/
theorem model0269 :
    modelTest 269 0 1410 entries0268 entries0269 entries0270 entries0271 = true := by
  cega

/-- The tests of the row `270` of cells pass on the stored numbers of the rows `269`,
`270`, `271`, `272`. -/
theorem model0270 :
    modelTest 270 0 1410 entries0269 entries0270 entries0271 entries0272 = true := by
  cega

/-- The tests of the row `271` of cells pass on the stored numbers of the rows `270`,
`271`, `272`, `273`. -/
theorem model0271 :
    modelTest 271 0 1410 entries0270 entries0271 entries0272 entries0273 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `268 ≤ j ≤ 271`. -/
theorem inner067_spec (j : ℕ) (ha : 268 ≤ j) (hb : j ≤ 271) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0267_eq entries0268_eq entries0269_eq entries0270_eq
      model0268
  · exact modelTest_of (by decide) entries0268_eq entries0269_eq entries0270_eq entries0271_eq
      model0269
  · exact modelTest_of (by decide) entries0269_eq entries0270_eq entries0271_eq entries0272_eq
      model0270
  · exact modelTest_of (by decide) entries0270_eq entries0271_eq entries0272_eq entries0273_eq
      model0271

end NavierStokes.Nonuniqueness.Exact.November.Strain
