/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries000
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes

/-!
# The rows 0 to 3 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `0` to `3` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row.

## Main results

* `model0000` to `model0003` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner000_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `0` to `3`.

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

/-- The tests of the row `0` of cells pass on the stored numbers of the rows `1`,
`0`, `1`, `2`. -/
theorem model0000 :
    modelTest 0 0 1410 entries0001 entries0000 entries0001 entries0002 = true := by
  cega

/-- The tests of the row `1` of cells pass on the stored numbers of the rows `0`,
`1`, `2`, `3`. -/
theorem model0001 :
    modelTest 1 0 1410 entries0000 entries0001 entries0002 entries0003 = true := by
  cega

/-- The tests of the row `2` of cells pass on the stored numbers of the rows `1`,
`2`, `3`, `4`. -/
theorem model0002 :
    modelTest 2 0 1410 entries0001 entries0002 entries0003 entries0004 = true := by
  cega

/-- The tests of the row `3` of cells pass on the stored numbers of the rows `2`,
`3`, `4`, `5`. -/
theorem model0003 :
    modelTest 3 0 1410 entries0002 entries0003 entries0004 entries0005 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `0 ≤ j ≤ 3`. -/
theorem inner000_spec (j : ℕ) (ha : 0 ≤ j) (hb : j ≤ 3) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0001_eq entries0000_eq entries0001_eq entries0002_eq
      model0000
  · exact modelTest_of (by decide) entries0000_eq entries0001_eq entries0002_eq entries0003_eq
      model0001
  · exact modelTest_of (by decide) entries0001_eq entries0002_eq entries0003_eq entries0004_eq
      model0002
  · exact modelTest_of (by decide) entries0002_eq entries0003_eq entries0004_eq entries0005_eq
      model0003

end NavierStokes.Nonuniqueness.Exact.November.Strain
