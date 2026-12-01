/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries100
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries101
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner190

/-!
# The rows 808 to 811 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `808` to `811` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0808` to `model0811` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner202_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `808` to `811`.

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

/-- The tests of the row `808` of cells pass on the stored numbers of the rows `807`,
`808`, `809`, `810`. -/
theorem model0808 :
    modelTest 808 0 1410 entries0807 entries0808 entries0809 entries0810 = true := by
  cega

/-- The tests of the row `809` of cells pass on the stored numbers of the rows `808`,
`809`, `810`, `811`. -/
theorem model0809 :
    modelTest 809 0 1410 entries0808 entries0809 entries0810 entries0811 = true := by
  cega

/-- The tests of the row `810` of cells pass on the stored numbers of the rows `809`,
`810`, `811`, `812`. -/
theorem model0810 :
    modelTest 810 0 1410 entries0809 entries0810 entries0811 entries0812 = true := by
  cega

/-- The tests of the row `811` of cells pass on the stored numbers of the rows `810`,
`811`, `812`, `813`. -/
theorem model0811 :
    modelTest 811 0 1410 entries0810 entries0811 entries0812 entries0813 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `808 ≤ j ≤ 811`. -/
theorem inner202_spec (j : ℕ) (ha : 808 ≤ j) (hb : j ≤ 811) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0807_eq entries0808_eq entries0809_eq entries0810_eq
      model0808
  · exact modelTest_of (by decide) entries0808_eq entries0809_eq entries0810_eq entries0811_eq
      model0809
  · exact modelTest_of (by decide) entries0809_eq entries0810_eq entries0811_eq entries0812_eq
      model0810
  · exact modelTest_of (by decide) entries0810_eq entries0811_eq entries0812_eq entries0813_eq
      model0811

end NavierStokes.Nonuniqueness.Exact.November.Strain
