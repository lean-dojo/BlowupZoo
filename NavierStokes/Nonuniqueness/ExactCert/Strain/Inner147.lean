/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries073
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries074
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner135

/-!
# The rows 588 to 591 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `588` to `591` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0588` to `model0591` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner147_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `588` to `591`.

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

/-- The tests of the row `588` of cells pass on the stored numbers of the rows `587`,
`588`, `589`, `590`. -/
theorem model0588 :
    modelTest 588 0 1410 entries0587 entries0588 entries0589 entries0590 = true := by
  cega

/-- The tests of the row `589` of cells pass on the stored numbers of the rows `588`,
`589`, `590`, `591`. -/
theorem model0589 :
    modelTest 589 0 1410 entries0588 entries0589 entries0590 entries0591 = true := by
  cega

/-- The tests of the row `590` of cells pass on the stored numbers of the rows `589`,
`590`, `591`, `592`. -/
theorem model0590 :
    modelTest 590 0 1410 entries0589 entries0590 entries0591 entries0592 = true := by
  cega

/-- The tests of the row `591` of cells pass on the stored numbers of the rows `590`,
`591`, `592`, `593`. -/
theorem model0591 :
    modelTest 591 0 1410 entries0590 entries0591 entries0592 entries0593 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `588 ≤ j ≤ 591`. -/
theorem inner147_spec (j : ℕ) (ha : 588 ≤ j) (hb : j ≤ 591) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0587_eq entries0588_eq entries0589_eq entries0590_eq
      model0588
  · exact modelTest_of (by decide) entries0588_eq entries0589_eq entries0590_eq entries0591_eq
      model0589
  · exact modelTest_of (by decide) entries0589_eq entries0590_eq entries0591_eq entries0592_eq
      model0590
  · exact modelTest_of (by decide) entries0590_eq entries0591_eq entries0592_eq entries0593_eq
      model0591

end NavierStokes.Nonuniqueness.Exact.November.Strain
