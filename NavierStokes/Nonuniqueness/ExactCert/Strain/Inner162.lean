/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries080
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries081
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner150

/-!
# The rows 648 to 651 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `648` to `651` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0648` to `model0651` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner162_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `648` to `651`.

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

/-- The tests of the row `648` of cells pass on the stored numbers of the rows `647`,
`648`, `649`, `650`. -/
theorem model0648 :
    modelTest 648 0 1410 entries0647 entries0648 entries0649 entries0650 = true := by
  cega

/-- The tests of the row `649` of cells pass on the stored numbers of the rows `648`,
`649`, `650`, `651`. -/
theorem model0649 :
    modelTest 649 0 1410 entries0648 entries0649 entries0650 entries0651 = true := by
  cega

/-- The tests of the row `650` of cells pass on the stored numbers of the rows `649`,
`650`, `651`, `652`. -/
theorem model0650 :
    modelTest 650 0 1410 entries0649 entries0650 entries0651 entries0652 = true := by
  cega

/-- The tests of the row `651` of cells pass on the stored numbers of the rows `650`,
`651`, `652`, `653`. -/
theorem model0651 :
    modelTest 651 0 1410 entries0650 entries0651 entries0652 entries0653 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `648 ≤ j ≤ 651`. -/
theorem inner162_spec (j : ℕ) (ha : 648 ≤ j) (hb : j ≤ 651) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0647_eq entries0648_eq entries0649_eq entries0650_eq
      model0648
  · exact modelTest_of (by decide) entries0648_eq entries0649_eq entries0650_eq entries0651_eq
      model0649
  · exact modelTest_of (by decide) entries0649_eq entries0650_eq entries0651_eq entries0652_eq
      model0650
  · exact modelTest_of (by decide) entries0650_eq entries0651_eq entries0652_eq entries0653_eq
      model0651

end NavierStokes.Nonuniqueness.Exact.November.Strain
