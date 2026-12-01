/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries099
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries100
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner188

/-!
# The rows 800 to 803 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `800` to `803` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0800` to `model0803` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner200_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `800` to `803`.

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

/-- The tests of the row `800` of cells pass on the stored numbers of the rows `799`,
`800`, `801`, `802`. -/
theorem model0800 :
    modelTest 800 0 1410 entries0799 entries0800 entries0801 entries0802 = true := by
  cega

/-- The tests of the row `801` of cells pass on the stored numbers of the rows `800`,
`801`, `802`, `803`. -/
theorem model0801 :
    modelTest 801 0 1410 entries0800 entries0801 entries0802 entries0803 = true := by
  cega

/-- The tests of the row `802` of cells pass on the stored numbers of the rows `801`,
`802`, `803`, `804`. -/
theorem model0802 :
    modelTest 802 0 1410 entries0801 entries0802 entries0803 entries0804 = true := by
  cega

/-- The tests of the row `803` of cells pass on the stored numbers of the rows `802`,
`803`, `804`, `805`. -/
theorem model0803 :
    modelTest 803 0 1410 entries0802 entries0803 entries0804 entries0805 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `800 ≤ j ≤ 803`. -/
theorem inner200_spec (j : ℕ) (ha : 800 ≤ j) (hb : j ≤ 803) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0799_eq entries0800_eq entries0801_eq entries0802_eq
      model0800
  · exact modelTest_of (by decide) entries0800_eq entries0801_eq entries0802_eq entries0803_eq
      model0801
  · exact modelTest_of (by decide) entries0801_eq entries0802_eq entries0803_eq entries0804_eq
      model0802
  · exact modelTest_of (by decide) entries0802_eq entries0803_eq entries0804_eq entries0805_eq
      model0803

end NavierStokes.Nonuniqueness.Exact.November.Strain
