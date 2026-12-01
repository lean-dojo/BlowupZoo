/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries088
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries089
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner166

/-!
# The rows 712 to 715 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `712` to `715` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0712` to `model0715` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner178_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `712` to `715`.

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

/-- The tests of the row `712` of cells pass on the stored numbers of the rows `711`,
`712`, `713`, `714`. -/
theorem model0712 :
    modelTest 712 0 1410 entries0711 entries0712 entries0713 entries0714 = true := by
  cega

/-- The tests of the row `713` of cells pass on the stored numbers of the rows `712`,
`713`, `714`, `715`. -/
theorem model0713 :
    modelTest 713 0 1410 entries0712 entries0713 entries0714 entries0715 = true := by
  cega

/-- The tests of the row `714` of cells pass on the stored numbers of the rows `713`,
`714`, `715`, `716`. -/
theorem model0714 :
    modelTest 714 0 1410 entries0713 entries0714 entries0715 entries0716 = true := by
  cega

/-- The tests of the row `715` of cells pass on the stored numbers of the rows `714`,
`715`, `716`, `717`. -/
theorem model0715 :
    modelTest 715 0 1410 entries0714 entries0715 entries0716 entries0717 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `712 ≤ j ≤ 715`. -/
theorem inner178_spec (j : ℕ) (ha : 712 ≤ j) (hb : j ≤ 715) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0711_eq entries0712_eq entries0713_eq entries0714_eq
      model0712
  · exact modelTest_of (by decide) entries0712_eq entries0713_eq entries0714_eq entries0715_eq
      model0713
  · exact modelTest_of (by decide) entries0713_eq entries0714_eq entries0715_eq entries0716_eq
      model0714
  · exact modelTest_of (by decide) entries0714_eq entries0715_eq entries0716_eq entries0717_eq
      model0715

end NavierStokes.Nonuniqueness.Exact.November.Strain
