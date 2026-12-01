/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries082
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries083
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner153

/-!
# The rows 660 to 663 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `660` to `663` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0660` to `model0663` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner165_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `660` to `663`.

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

/-- The tests of the row `660` of cells pass on the stored numbers of the rows `659`,
`660`, `661`, `662`. -/
theorem model0660 :
    modelTest 660 0 1410 entries0659 entries0660 entries0661 entries0662 = true := by
  cega

/-- The tests of the row `661` of cells pass on the stored numbers of the rows `660`,
`661`, `662`, `663`. -/
theorem model0661 :
    modelTest 661 0 1410 entries0660 entries0661 entries0662 entries0663 = true := by
  cega

/-- The tests of the row `662` of cells pass on the stored numbers of the rows `661`,
`662`, `663`, `664`. -/
theorem model0662 :
    modelTest 662 0 1410 entries0661 entries0662 entries0663 entries0664 = true := by
  cega

/-- The tests of the row `663` of cells pass on the stored numbers of the rows `662`,
`663`, `664`, `665`. -/
theorem model0663 :
    modelTest 663 0 1410 entries0662 entries0663 entries0664 entries0665 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `660 ≤ j ≤ 663`. -/
theorem inner165_spec (j : ℕ) (ha : 660 ≤ j) (hb : j ≤ 663) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0659_eq entries0660_eq entries0661_eq entries0662_eq
      model0660
  · exact modelTest_of (by decide) entries0660_eq entries0661_eq entries0662_eq entries0663_eq
      model0661
  · exact modelTest_of (by decide) entries0661_eq entries0662_eq entries0663_eq entries0664_eq
      model0662
  · exact modelTest_of (by decide) entries0662_eq entries0663_eq entries0664_eq entries0665_eq
      model0663

end NavierStokes.Nonuniqueness.Exact.November.Strain
