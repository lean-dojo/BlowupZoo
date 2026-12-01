/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries097
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries098
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner184

/-!
# The rows 784 to 787 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `784` to `787` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0784` to `model0787` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner196_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `784` to `787`.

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

/-- The tests of the row `784` of cells pass on the stored numbers of the rows `783`,
`784`, `785`, `786`. -/
theorem model0784 :
    modelTest 784 0 1410 entries0783 entries0784 entries0785 entries0786 = true := by
  cega

/-- The tests of the row `785` of cells pass on the stored numbers of the rows `784`,
`785`, `786`, `787`. -/
theorem model0785 :
    modelTest 785 0 1410 entries0784 entries0785 entries0786 entries0787 = true := by
  cega

/-- The tests of the row `786` of cells pass on the stored numbers of the rows `785`,
`786`, `787`, `788`. -/
theorem model0786 :
    modelTest 786 0 1410 entries0785 entries0786 entries0787 entries0788 = true := by
  cega

/-- The tests of the row `787` of cells pass on the stored numbers of the rows `786`,
`787`, `788`, `789`. -/
theorem model0787 :
    modelTest 787 0 1410 entries0786 entries0787 entries0788 entries0789 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `784 ≤ j ≤ 787`. -/
theorem inner196_spec (j : ℕ) (ha : 784 ≤ j) (hb : j ≤ 787) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0783_eq entries0784_eq entries0785_eq entries0786_eq
      model0784
  · exact modelTest_of (by decide) entries0784_eq entries0785_eq entries0786_eq entries0787_eq
      model0785
  · exact modelTest_of (by decide) entries0785_eq entries0786_eq entries0787_eq entries0788_eq
      model0786
  · exact modelTest_of (by decide) entries0786_eq entries0787_eq entries0788_eq entries0789_eq
      model0787

end NavierStokes.Nonuniqueness.Exact.November.Strain
