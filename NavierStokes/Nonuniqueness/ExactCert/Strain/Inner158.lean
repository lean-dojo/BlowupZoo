/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries078
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries079
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner146

/-!
# The rows 632 to 635 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `632` to `635` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0632` to `model0635` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner158_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `632` to `635`.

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

/-- The tests of the row `632` of cells pass on the stored numbers of the rows `631`,
`632`, `633`, `634`. -/
theorem model0632 :
    modelTest 632 0 1410 entries0631 entries0632 entries0633 entries0634 = true := by
  cega

/-- The tests of the row `633` of cells pass on the stored numbers of the rows `632`,
`633`, `634`, `635`. -/
theorem model0633 :
    modelTest 633 0 1410 entries0632 entries0633 entries0634 entries0635 = true := by
  cega

/-- The tests of the row `634` of cells pass on the stored numbers of the rows `633`,
`634`, `635`, `636`. -/
theorem model0634 :
    modelTest 634 0 1410 entries0633 entries0634 entries0635 entries0636 = true := by
  cega

/-- The tests of the row `635` of cells pass on the stored numbers of the rows `634`,
`635`, `636`, `637`. -/
theorem model0635 :
    modelTest 635 0 1410 entries0634 entries0635 entries0636 entries0637 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `632 ≤ j ≤ 635`. -/
theorem inner158_spec (j : ℕ) (ha : 632 ≤ j) (hb : j ≤ 635) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0631_eq entries0632_eq entries0633_eq entries0634_eq
      model0632
  · exact modelTest_of (by decide) entries0632_eq entries0633_eq entries0634_eq entries0635_eq
      model0633
  · exact modelTest_of (by decide) entries0633_eq entries0634_eq entries0635_eq entries0636_eq
      model0634
  · exact modelTest_of (by decide) entries0634_eq entries0635_eq entries0636_eq entries0637_eq
      model0635

end NavierStokes.Nonuniqueness.Exact.November.Strain
