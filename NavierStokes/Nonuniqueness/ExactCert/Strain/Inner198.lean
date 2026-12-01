/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries098
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries099
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner186

/-!
# The rows 792 to 795 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `792` to `795` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0792` to `model0795` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner198_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `792` to `795`.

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

/-- The tests of the row `792` of cells pass on the stored numbers of the rows `791`,
`792`, `793`, `794`. -/
theorem model0792 :
    modelTest 792 0 1410 entries0791 entries0792 entries0793 entries0794 = true := by
  cega

/-- The tests of the row `793` of cells pass on the stored numbers of the rows `792`,
`793`, `794`, `795`. -/
theorem model0793 :
    modelTest 793 0 1410 entries0792 entries0793 entries0794 entries0795 = true := by
  cega

/-- The tests of the row `794` of cells pass on the stored numbers of the rows `793`,
`794`, `795`, `796`. -/
theorem model0794 :
    modelTest 794 0 1410 entries0793 entries0794 entries0795 entries0796 = true := by
  cega

/-- The tests of the row `795` of cells pass on the stored numbers of the rows `794`,
`795`, `796`, `797`. -/
theorem model0795 :
    modelTest 795 0 1410 entries0794 entries0795 entries0796 entries0797 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `792 ≤ j ≤ 795`. -/
theorem inner198_spec (j : ℕ) (ha : 792 ≤ j) (hb : j ≤ 795) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0791_eq entries0792_eq entries0793_eq entries0794_eq
      model0792
  · exact modelTest_of (by decide) entries0792_eq entries0793_eq entries0794_eq entries0795_eq
      model0793
  · exact modelTest_of (by decide) entries0793_eq entries0794_eq entries0795_eq entries0796_eq
      model0794
  · exact modelTest_of (by decide) entries0794_eq entries0795_eq entries0796_eq entries0797_eq
      model0795

end NavierStokes.Nonuniqueness.Exact.November.Strain
