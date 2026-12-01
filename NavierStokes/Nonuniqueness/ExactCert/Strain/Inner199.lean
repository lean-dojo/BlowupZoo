/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries099
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries100
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner187

/-!
# The rows 796 to 799 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `796` to `799` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0796` to `model0799` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner199_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `796` to `799`.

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

/-- The tests of the row `796` of cells pass on the stored numbers of the rows `795`,
`796`, `797`, `798`. -/
theorem model0796 :
    modelTest 796 0 1410 entries0795 entries0796 entries0797 entries0798 = true := by
  cega

/-- The tests of the row `797` of cells pass on the stored numbers of the rows `796`,
`797`, `798`, `799`. -/
theorem model0797 :
    modelTest 797 0 1410 entries0796 entries0797 entries0798 entries0799 = true := by
  cega

/-- The tests of the row `798` of cells pass on the stored numbers of the rows `797`,
`798`, `799`, `800`. -/
theorem model0798 :
    modelTest 798 0 1410 entries0797 entries0798 entries0799 entries0800 = true := by
  cega

/-- The tests of the row `799` of cells pass on the stored numbers of the rows `798`,
`799`, `800`, `801`. -/
theorem model0799 :
    modelTest 799 0 1410 entries0798 entries0799 entries0800 entries0801 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `796 ≤ j ≤ 799`. -/
theorem inner199_spec (j : ℕ) (ha : 796 ≤ j) (hb : j ≤ 799) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0795_eq entries0796_eq entries0797_eq entries0798_eq
      model0796
  · exact modelTest_of (by decide) entries0796_eq entries0797_eq entries0798_eq entries0799_eq
      model0797
  · exact modelTest_of (by decide) entries0797_eq entries0798_eq entries0799_eq entries0800_eq
      model0798
  · exact modelTest_of (by decide) entries0798_eq entries0799_eq entries0800_eq entries0801_eq
      model0799

end NavierStokes.Nonuniqueness.Exact.November.Strain
