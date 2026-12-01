/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries074
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries075
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner138

/-!
# The rows 600 to 603 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `600` to `603` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0600` to `model0603` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner150_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `600` to `603`.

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

/-- The tests of the row `600` of cells pass on the stored numbers of the rows `599`,
`600`, `601`, `602`. -/
theorem model0600 :
    modelTest 600 0 1410 entries0599 entries0600 entries0601 entries0602 = true := by
  cega

/-- The tests of the row `601` of cells pass on the stored numbers of the rows `600`,
`601`, `602`, `603`. -/
theorem model0601 :
    modelTest 601 0 1410 entries0600 entries0601 entries0602 entries0603 = true := by
  cega

/-- The tests of the row `602` of cells pass on the stored numbers of the rows `601`,
`602`, `603`, `604`. -/
theorem model0602 :
    modelTest 602 0 1410 entries0601 entries0602 entries0603 entries0604 = true := by
  cega

/-- The tests of the row `603` of cells pass on the stored numbers of the rows `602`,
`603`, `604`, `605`. -/
theorem model0603 :
    modelTest 603 0 1410 entries0602 entries0603 entries0604 entries0605 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `600 ≤ j ≤ 603`. -/
theorem inner150_spec (j : ℕ) (ha : 600 ≤ j) (hb : j ≤ 603) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0599_eq entries0600_eq entries0601_eq entries0602_eq
      model0600
  · exact modelTest_of (by decide) entries0600_eq entries0601_eq entries0602_eq entries0603_eq
      model0601
  · exact modelTest_of (by decide) entries0601_eq entries0602_eq entries0603_eq entries0604_eq
      model0602
  · exact modelTest_of (by decide) entries0602_eq entries0603_eq entries0604_eq entries0605_eq
      model0603

end NavierStokes.Nonuniqueness.Exact.November.Strain
