/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries090
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries091
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner170

/-!
# The rows 728 to 731 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `728` to `731` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0728` to `model0731` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner182_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `728` to `731`.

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

/-- The tests of the row `728` of cells pass on the stored numbers of the rows `727`,
`728`, `729`, `730`. -/
theorem model0728 :
    modelTest 728 0 1410 entries0727 entries0728 entries0729 entries0730 = true := by
  cega

/-- The tests of the row `729` of cells pass on the stored numbers of the rows `728`,
`729`, `730`, `731`. -/
theorem model0729 :
    modelTest 729 0 1410 entries0728 entries0729 entries0730 entries0731 = true := by
  cega

/-- The tests of the row `730` of cells pass on the stored numbers of the rows `729`,
`730`, `731`, `732`. -/
theorem model0730 :
    modelTest 730 0 1410 entries0729 entries0730 entries0731 entries0732 = true := by
  cega

/-- The tests of the row `731` of cells pass on the stored numbers of the rows `730`,
`731`, `732`, `733`. -/
theorem model0731 :
    modelTest 731 0 1410 entries0730 entries0731 entries0732 entries0733 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `728 ≤ j ≤ 731`. -/
theorem inner182_spec (j : ℕ) (ha : 728 ≤ j) (hb : j ≤ 731) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0727_eq entries0728_eq entries0729_eq entries0730_eq
      model0728
  · exact modelTest_of (by decide) entries0728_eq entries0729_eq entries0730_eq entries0731_eq
      model0729
  · exact modelTest_of (by decide) entries0729_eq entries0730_eq entries0731_eq entries0732_eq
      model0730
  · exact modelTest_of (by decide) entries0730_eq entries0731_eq entries0732_eq entries0733_eq
      model0731

end NavierStokes.Nonuniqueness.Exact.November.Strain
