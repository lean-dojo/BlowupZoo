/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries089
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries090
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner168

/-!
# The rows 720 to 723 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `720` to `723` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0720` to `model0723` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner180_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `720` to `723`.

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

/-- The tests of the row `720` of cells pass on the stored numbers of the rows `719`,
`720`, `721`, `722`. -/
theorem model0720 :
    modelTest 720 0 1410 entries0719 entries0720 entries0721 entries0722 = true := by
  cega

/-- The tests of the row `721` of cells pass on the stored numbers of the rows `720`,
`721`, `722`, `723`. -/
theorem model0721 :
    modelTest 721 0 1410 entries0720 entries0721 entries0722 entries0723 = true := by
  cega

/-- The tests of the row `722` of cells pass on the stored numbers of the rows `721`,
`722`, `723`, `724`. -/
theorem model0722 :
    modelTest 722 0 1410 entries0721 entries0722 entries0723 entries0724 = true := by
  cega

/-- The tests of the row `723` of cells pass on the stored numbers of the rows `722`,
`723`, `724`, `725`. -/
theorem model0723 :
    modelTest 723 0 1410 entries0722 entries0723 entries0724 entries0725 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `720 ≤ j ≤ 723`. -/
theorem inner180_spec (j : ℕ) (ha : 720 ≤ j) (hb : j ≤ 723) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0719_eq entries0720_eq entries0721_eq entries0722_eq
      model0720
  · exact modelTest_of (by decide) entries0720_eq entries0721_eq entries0722_eq entries0723_eq
      model0721
  · exact modelTest_of (by decide) entries0721_eq entries0722_eq entries0723_eq entries0724_eq
      model0722
  · exact modelTest_of (by decide) entries0722_eq entries0723_eq entries0724_eq entries0725_eq
      model0723

end NavierStokes.Nonuniqueness.Exact.November.Strain
