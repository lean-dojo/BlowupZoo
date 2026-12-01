/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries089
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries090
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner167

/-!
# The rows 716 to 719 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `716` to `719` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0716` to `model0719` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner179_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `716` to `719`.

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

/-- The tests of the row `716` of cells pass on the stored numbers of the rows `715`,
`716`, `717`, `718`. -/
theorem model0716 :
    modelTest 716 0 1410 entries0715 entries0716 entries0717 entries0718 = true := by
  cega

/-- The tests of the row `717` of cells pass on the stored numbers of the rows `716`,
`717`, `718`, `719`. -/
theorem model0717 :
    modelTest 717 0 1410 entries0716 entries0717 entries0718 entries0719 = true := by
  cega

/-- The tests of the row `718` of cells pass on the stored numbers of the rows `717`,
`718`, `719`, `720`. -/
theorem model0718 :
    modelTest 718 0 1410 entries0717 entries0718 entries0719 entries0720 = true := by
  cega

/-- The tests of the row `719` of cells pass on the stored numbers of the rows `718`,
`719`, `720`, `721`. -/
theorem model0719 :
    modelTest 719 0 1410 entries0718 entries0719 entries0720 entries0721 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `716 ≤ j ≤ 719`. -/
theorem inner179_spec (j : ℕ) (ha : 716 ≤ j) (hb : j ≤ 719) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0715_eq entries0716_eq entries0717_eq entries0718_eq
      model0716
  · exact modelTest_of (by decide) entries0716_eq entries0717_eq entries0718_eq entries0719_eq
      model0717
  · exact modelTest_of (by decide) entries0717_eq entries0718_eq entries0719_eq entries0720_eq
      model0718
  · exact modelTest_of (by decide) entries0718_eq entries0719_eq entries0720_eq entries0721_eq
      model0719

end NavierStokes.Nonuniqueness.Exact.November.Strain
