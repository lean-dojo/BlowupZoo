/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries090
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries091
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner169

/-!
# The rows 724 to 727 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `724` to `727` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0724` to `model0727` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner181_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `724` to `727`.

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

/-- The tests of the row `724` of cells pass on the stored numbers of the rows `723`,
`724`, `725`, `726`. -/
theorem model0724 :
    modelTest 724 0 1410 entries0723 entries0724 entries0725 entries0726 = true := by
  cega

/-- The tests of the row `725` of cells pass on the stored numbers of the rows `724`,
`725`, `726`, `727`. -/
theorem model0725 :
    modelTest 725 0 1410 entries0724 entries0725 entries0726 entries0727 = true := by
  cega

/-- The tests of the row `726` of cells pass on the stored numbers of the rows `725`,
`726`, `727`, `728`. -/
theorem model0726 :
    modelTest 726 0 1410 entries0725 entries0726 entries0727 entries0728 = true := by
  cega

/-- The tests of the row `727` of cells pass on the stored numbers of the rows `726`,
`727`, `728`, `729`. -/
theorem model0727 :
    modelTest 727 0 1410 entries0726 entries0727 entries0728 entries0729 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `724 ≤ j ≤ 727`. -/
theorem inner181_spec (j : ℕ) (ha : 724 ≤ j) (hb : j ≤ 727) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0723_eq entries0724_eq entries0725_eq entries0726_eq
      model0724
  · exact modelTest_of (by decide) entries0724_eq entries0725_eq entries0726_eq entries0727_eq
      model0725
  · exact modelTest_of (by decide) entries0725_eq entries0726_eq entries0727_eq entries0728_eq
      model0726
  · exact modelTest_of (by decide) entries0726_eq entries0727_eq entries0728_eq entries0729_eq
      model0727

end NavierStokes.Nonuniqueness.Exact.November.Strain
