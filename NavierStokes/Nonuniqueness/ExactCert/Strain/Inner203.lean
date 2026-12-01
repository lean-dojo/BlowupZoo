/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries101
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries102
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner191

/-!
# The rows 812 to 815 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `812` to `815` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0812` to `model0815` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner203_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `812` to `815`.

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

/-- The tests of the row `812` of cells pass on the stored numbers of the rows `811`,
`812`, `813`, `814`. -/
theorem model0812 :
    modelTest 812 0 1410 entries0811 entries0812 entries0813 entries0814 = true := by
  cega

/-- The tests of the row `813` of cells pass on the stored numbers of the rows `812`,
`813`, `814`, `815`. -/
theorem model0813 :
    modelTest 813 0 1410 entries0812 entries0813 entries0814 entries0815 = true := by
  cega

/-- The tests of the row `814` of cells pass on the stored numbers of the rows `813`,
`814`, `815`, `816`. -/
theorem model0814 :
    modelTest 814 0 1410 entries0813 entries0814 entries0815 entries0816 = true := by
  cega

/-- The tests of the row `815` of cells pass on the stored numbers of the rows `814`,
`815`, `816`, `817`. -/
theorem model0815 :
    modelTest 815 0 1410 entries0814 entries0815 entries0816 entries0817 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `812 ≤ j ≤ 815`. -/
theorem inner203_spec (j : ℕ) (ha : 812 ≤ j) (hb : j ≤ 815) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0811_eq entries0812_eq entries0813_eq entries0814_eq
      model0812
  · exact modelTest_of (by decide) entries0812_eq entries0813_eq entries0814_eq entries0815_eq
      model0813
  · exact modelTest_of (by decide) entries0813_eq entries0814_eq entries0815_eq entries0816_eq
      model0814
  · exact modelTest_of (by decide) entries0814_eq entries0815_eq entries0816_eq entries0817_eq
      model0815

end NavierStokes.Nonuniqueness.Exact.November.Strain
