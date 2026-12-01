/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries084
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries085
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner158

/-!
# The rows 680 to 683 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `680` to `683` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0680` to `model0683` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner170_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `680` to `683`.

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

/-- The tests of the row `680` of cells pass on the stored numbers of the rows `679`,
`680`, `681`, `682`. -/
theorem model0680 :
    modelTest 680 0 1410 entries0679 entries0680 entries0681 entries0682 = true := by
  cega

/-- The tests of the row `681` of cells pass on the stored numbers of the rows `680`,
`681`, `682`, `683`. -/
theorem model0681 :
    modelTest 681 0 1410 entries0680 entries0681 entries0682 entries0683 = true := by
  cega

/-- The tests of the row `682` of cells pass on the stored numbers of the rows `681`,
`682`, `683`, `684`. -/
theorem model0682 :
    modelTest 682 0 1410 entries0681 entries0682 entries0683 entries0684 = true := by
  cega

/-- The tests of the row `683` of cells pass on the stored numbers of the rows `682`,
`683`, `684`, `685`. -/
theorem model0683 :
    modelTest 683 0 1410 entries0682 entries0683 entries0684 entries0685 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `680 ≤ j ≤ 683`. -/
theorem inner170_spec (j : ℕ) (ha : 680 ≤ j) (hb : j ≤ 683) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0679_eq entries0680_eq entries0681_eq entries0682_eq
      model0680
  · exact modelTest_of (by decide) entries0680_eq entries0681_eq entries0682_eq entries0683_eq
      model0681
  · exact modelTest_of (by decide) entries0681_eq entries0682_eq entries0683_eq entries0684_eq
      model0682
  · exact modelTest_of (by decide) entries0682_eq entries0683_eq entries0684_eq entries0685_eq
      model0683

end NavierStokes.Nonuniqueness.Exact.November.Strain
