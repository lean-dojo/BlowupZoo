/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries000
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries001
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes

/-!
# The rows 4 to 7 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `4` to `7` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row.

## Main results

* `model0004` to `model0007` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner001_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `4` to `7`.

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

/-- The tests of the row `4` of cells pass on the stored numbers of the rows `3`,
`4`, `5`, `6`. -/
theorem model0004 :
    modelTest 4 0 1410 entries0003 entries0004 entries0005 entries0006 = true := by
  cega

/-- The tests of the row `5` of cells pass on the stored numbers of the rows `4`,
`5`, `6`, `7`. -/
theorem model0005 :
    modelTest 5 0 1410 entries0004 entries0005 entries0006 entries0007 = true := by
  cega

/-- The tests of the row `6` of cells pass on the stored numbers of the rows `5`,
`6`, `7`, `8`. -/
theorem model0006 :
    modelTest 6 0 1410 entries0005 entries0006 entries0007 entries0008 = true := by
  cega

/-- The tests of the row `7` of cells pass on the stored numbers of the rows `6`,
`7`, `8`, `9`. -/
theorem model0007 :
    modelTest 7 0 1410 entries0006 entries0007 entries0008 entries0009 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `4 ≤ j ≤ 7`. -/
theorem inner001_spec (j : ℕ) (ha : 4 ≤ j) (hb : j ≤ 7) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0003_eq entries0004_eq entries0005_eq entries0006_eq
      model0004
  · exact modelTest_of (by decide) entries0004_eq entries0005_eq entries0006_eq entries0007_eq
      model0005
  · exact modelTest_of (by decide) entries0005_eq entries0006_eq entries0007_eq entries0008_eq
      model0006
  · exact modelTest_of (by decide) entries0006_eq entries0007_eq entries0008_eq entries0009_eq
      model0007

end NavierStokes.Nonuniqueness.Exact.November.Strain
