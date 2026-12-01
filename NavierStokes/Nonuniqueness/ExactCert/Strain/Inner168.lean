/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries083
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries084
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner156

/-!
# The rows 672 to 675 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `672` to `675` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0672` to `model0675` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner168_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `672` to `675`.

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

/-- The tests of the row `672` of cells pass on the stored numbers of the rows `671`,
`672`, `673`, `674`. -/
theorem model0672 :
    modelTest 672 0 1410 entries0671 entries0672 entries0673 entries0674 = true := by
  cega

/-- The tests of the row `673` of cells pass on the stored numbers of the rows `672`,
`673`, `674`, `675`. -/
theorem model0673 :
    modelTest 673 0 1410 entries0672 entries0673 entries0674 entries0675 = true := by
  cega

/-- The tests of the row `674` of cells pass on the stored numbers of the rows `673`,
`674`, `675`, `676`. -/
theorem model0674 :
    modelTest 674 0 1410 entries0673 entries0674 entries0675 entries0676 = true := by
  cega

/-- The tests of the row `675` of cells pass on the stored numbers of the rows `674`,
`675`, `676`, `677`. -/
theorem model0675 :
    modelTest 675 0 1410 entries0674 entries0675 entries0676 entries0677 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `672 ≤ j ≤ 675`. -/
theorem inner168_spec (j : ℕ) (ha : 672 ≤ j) (hb : j ≤ 675) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0671_eq entries0672_eq entries0673_eq entries0674_eq
      model0672
  · exact modelTest_of (by decide) entries0672_eq entries0673_eq entries0674_eq entries0675_eq
      model0673
  · exact modelTest_of (by decide) entries0673_eq entries0674_eq entries0675_eq entries0676_eq
      model0674
  · exact modelTest_of (by decide) entries0674_eq entries0675_eq entries0676_eq entries0677_eq
      model0675

end NavierStokes.Nonuniqueness.Exact.November.Strain
