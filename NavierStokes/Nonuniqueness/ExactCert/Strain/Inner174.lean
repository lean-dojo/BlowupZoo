/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries086
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries087
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner162

/-!
# The rows 696 to 699 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `696` to `699` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0696` to `model0699` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner174_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `696` to `699`.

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

/-- The tests of the row `696` of cells pass on the stored numbers of the rows `695`,
`696`, `697`, `698`. -/
theorem model0696 :
    modelTest 696 0 1410 entries0695 entries0696 entries0697 entries0698 = true := by
  cega

/-- The tests of the row `697` of cells pass on the stored numbers of the rows `696`,
`697`, `698`, `699`. -/
theorem model0697 :
    modelTest 697 0 1410 entries0696 entries0697 entries0698 entries0699 = true := by
  cega

/-- The tests of the row `698` of cells pass on the stored numbers of the rows `697`,
`698`, `699`, `700`. -/
theorem model0698 :
    modelTest 698 0 1410 entries0697 entries0698 entries0699 entries0700 = true := by
  cega

/-- The tests of the row `699` of cells pass on the stored numbers of the rows `698`,
`699`, `700`, `701`. -/
theorem model0699 :
    modelTest 699 0 1410 entries0698 entries0699 entries0700 entries0701 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `696 ≤ j ≤ 699`. -/
theorem inner174_spec (j : ℕ) (ha : 696 ≤ j) (hb : j ≤ 699) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0695_eq entries0696_eq entries0697_eq entries0698_eq
      model0696
  · exact modelTest_of (by decide) entries0696_eq entries0697_eq entries0698_eq entries0699_eq
      model0697
  · exact modelTest_of (by decide) entries0697_eq entries0698_eq entries0699_eq entries0700_eq
      model0698
  · exact modelTest_of (by decide) entries0698_eq entries0699_eq entries0700_eq entries0701_eq
      model0699

end NavierStokes.Nonuniqueness.Exact.November.Strain
