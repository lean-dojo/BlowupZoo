/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries025
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries026
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner039

/-!
# The rows 204 to 207 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `204` to `207` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0204` to `model0207` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner051_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `204` to `207`.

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

/-- The tests of the row `204` of cells pass on the stored numbers of the rows `203`,
`204`, `205`, `206`. -/
theorem model0204 :
    modelTest 204 0 1410 entries0203 entries0204 entries0205 entries0206 = true := by
  cega

/-- The tests of the row `205` of cells pass on the stored numbers of the rows `204`,
`205`, `206`, `207`. -/
theorem model0205 :
    modelTest 205 0 1410 entries0204 entries0205 entries0206 entries0207 = true := by
  cega

/-- The tests of the row `206` of cells pass on the stored numbers of the rows `205`,
`206`, `207`, `208`. -/
theorem model0206 :
    modelTest 206 0 1410 entries0205 entries0206 entries0207 entries0208 = true := by
  cega

/-- The tests of the row `207` of cells pass on the stored numbers of the rows `206`,
`207`, `208`, `209`. -/
theorem model0207 :
    modelTest 207 0 1410 entries0206 entries0207 entries0208 entries0209 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `204 ≤ j ≤ 207`. -/
theorem inner051_spec (j : ℕ) (ha : 204 ≤ j) (hb : j ≤ 207) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0203_eq entries0204_eq entries0205_eq entries0206_eq
      model0204
  · exact modelTest_of (by decide) entries0204_eq entries0205_eq entries0206_eq entries0207_eq
      model0205
  · exact modelTest_of (by decide) entries0205_eq entries0206_eq entries0207_eq entries0208_eq
      model0206
  · exact modelTest_of (by decide) entries0206_eq entries0207_eq entries0208_eq entries0209_eq
      model0207

end NavierStokes.Nonuniqueness.Exact.November.Strain
