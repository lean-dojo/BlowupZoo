/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries081
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries082
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner151

/-!
# The rows 652 to 655 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `652` to `655` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0652` to `model0655` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner163_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `652` to `655`.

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

/-- The tests of the row `652` of cells pass on the stored numbers of the rows `651`,
`652`, `653`, `654`. -/
theorem model0652 :
    modelTest 652 0 1410 entries0651 entries0652 entries0653 entries0654 = true := by
  cega

/-- The tests of the row `653` of cells pass on the stored numbers of the rows `652`,
`653`, `654`, `655`. -/
theorem model0653 :
    modelTest 653 0 1410 entries0652 entries0653 entries0654 entries0655 = true := by
  cega

/-- The tests of the row `654` of cells pass on the stored numbers of the rows `653`,
`654`, `655`, `656`. -/
theorem model0654 :
    modelTest 654 0 1410 entries0653 entries0654 entries0655 entries0656 = true := by
  cega

/-- The tests of the row `655` of cells pass on the stored numbers of the rows `654`,
`655`, `656`, `657`. -/
theorem model0655 :
    modelTest 655 0 1410 entries0654 entries0655 entries0656 entries0657 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `652 ≤ j ≤ 655`. -/
theorem inner163_spec (j : ℕ) (ha : 652 ≤ j) (hb : j ≤ 655) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0651_eq entries0652_eq entries0653_eq entries0654_eq
      model0652
  · exact modelTest_of (by decide) entries0652_eq entries0653_eq entries0654_eq entries0655_eq
      model0653
  · exact modelTest_of (by decide) entries0653_eq entries0654_eq entries0655_eq entries0656_eq
      model0654
  · exact modelTest_of (by decide) entries0654_eq entries0655_eq entries0656_eq entries0657_eq
      model0655

end NavierStokes.Nonuniqueness.Exact.November.Strain
