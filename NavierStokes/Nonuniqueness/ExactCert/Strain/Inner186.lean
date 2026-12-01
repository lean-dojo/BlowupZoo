/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries092
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries093
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner174

/-!
# The rows 744 to 747 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `744` to `747` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0744` to `model0747` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner186_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `744` to `747`.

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

/-- The tests of the row `744` of cells pass on the stored numbers of the rows `743`,
`744`, `745`, `746`. -/
theorem model0744 :
    modelTest 744 0 1410 entries0743 entries0744 entries0745 entries0746 = true := by
  cega

/-- The tests of the row `745` of cells pass on the stored numbers of the rows `744`,
`745`, `746`, `747`. -/
theorem model0745 :
    modelTest 745 0 1410 entries0744 entries0745 entries0746 entries0747 = true := by
  cega

/-- The tests of the row `746` of cells pass on the stored numbers of the rows `745`,
`746`, `747`, `748`. -/
theorem model0746 :
    modelTest 746 0 1410 entries0745 entries0746 entries0747 entries0748 = true := by
  cega

/-- The tests of the row `747` of cells pass on the stored numbers of the rows `746`,
`747`, `748`, `749`. -/
theorem model0747 :
    modelTest 747 0 1410 entries0746 entries0747 entries0748 entries0749 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `744 ≤ j ≤ 747`. -/
theorem inner186_spec (j : ℕ) (ha : 744 ≤ j) (hb : j ≤ 747) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0743_eq entries0744_eq entries0745_eq entries0746_eq
      model0744
  · exact modelTest_of (by decide) entries0744_eq entries0745_eq entries0746_eq entries0747_eq
      model0745
  · exact modelTest_of (by decide) entries0745_eq entries0746_eq entries0747_eq entries0748_eq
      model0746
  · exact modelTest_of (by decide) entries0746_eq entries0747_eq entries0748_eq entries0749_eq
      model0747

end NavierStokes.Nonuniqueness.Exact.November.Strain
