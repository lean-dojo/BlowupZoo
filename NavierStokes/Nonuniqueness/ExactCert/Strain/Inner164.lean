/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries081
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries082
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner152

/-!
# The rows 656 to 659 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `656` to `659` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0656` to `model0659` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner164_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `656` to `659`.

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

/-- The tests of the row `656` of cells pass on the stored numbers of the rows `655`,
`656`, `657`, `658`. -/
theorem model0656 :
    modelTest 656 0 1410 entries0655 entries0656 entries0657 entries0658 = true := by
  cega

/-- The tests of the row `657` of cells pass on the stored numbers of the rows `656`,
`657`, `658`, `659`. -/
theorem model0657 :
    modelTest 657 0 1410 entries0656 entries0657 entries0658 entries0659 = true := by
  cega

/-- The tests of the row `658` of cells pass on the stored numbers of the rows `657`,
`658`, `659`, `660`. -/
theorem model0658 :
    modelTest 658 0 1410 entries0657 entries0658 entries0659 entries0660 = true := by
  cega

/-- The tests of the row `659` of cells pass on the stored numbers of the rows `658`,
`659`, `660`, `661`. -/
theorem model0659 :
    modelTest 659 0 1410 entries0658 entries0659 entries0660 entries0661 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `656 ≤ j ≤ 659`. -/
theorem inner164_spec (j : ℕ) (ha : 656 ≤ j) (hb : j ≤ 659) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0655_eq entries0656_eq entries0657_eq entries0658_eq
      model0656
  · exact modelTest_of (by decide) entries0656_eq entries0657_eq entries0658_eq entries0659_eq
      model0657
  · exact modelTest_of (by decide) entries0657_eq entries0658_eq entries0659_eq entries0660_eq
      model0658
  · exact modelTest_of (by decide) entries0658_eq entries0659_eq entries0660_eq entries0661_eq
      model0659

end NavierStokes.Nonuniqueness.Exact.November.Strain
