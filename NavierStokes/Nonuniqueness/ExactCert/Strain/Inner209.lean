/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries104
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries105
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner197

/-!
# The rows 836 to 839 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `836` to `839` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0836` to `model0839` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner209_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `836` to `839`.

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

/-- The tests of the row `836` of cells pass on the stored numbers of the rows `835`,
`836`, `837`, `838`. -/
theorem model0836 :
    modelTest 836 0 1410 entries0835 entries0836 entries0837 entries0838 = true := by
  cega

/-- The tests of the row `837` of cells pass on the stored numbers of the rows `836`,
`837`, `838`, `839`. -/
theorem model0837 :
    modelTest 837 0 1410 entries0836 entries0837 entries0838 entries0839 = true := by
  cega

/-- The tests of the row `838` of cells pass on the stored numbers of the rows `837`,
`838`, `839`, `840`. -/
theorem model0838 :
    modelTest 838 0 1410 entries0837 entries0838 entries0839 entries0840 = true := by
  cega

/-- The tests of the row `839` of cells pass on the stored numbers of the rows `838`,
`839`, `840`, `841`. -/
theorem model0839 :
    modelTest 839 0 1410 entries0838 entries0839 entries0840 entries0841 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `836 ≤ j ≤ 839`. -/
theorem inner209_spec (j : ℕ) (ha : 836 ≤ j) (hb : j ≤ 839) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0835_eq entries0836_eq entries0837_eq entries0838_eq
      model0836
  · exact modelTest_of (by decide) entries0836_eq entries0837_eq entries0838_eq entries0839_eq
      model0837
  · exact modelTest_of (by decide) entries0837_eq entries0838_eq entries0839_eq entries0840_eq
      model0838
  · exact modelTest_of (by decide) entries0838_eq entries0839_eq entries0840_eq entries0841_eq
      model0839

end NavierStokes.Nonuniqueness.Exact.November.Strain
