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
# The rows 8 to 11 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `8` to `11` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row.

## Main results

* `model0008` to `model0011` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner002_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `8` to `11`.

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

/-- The tests of the row `8` of cells pass on the stored numbers of the rows `7`,
`8`, `9`, `10`. -/
theorem model0008 :
    modelTest 8 0 1410 entries0007 entries0008 entries0009 entries0010 = true := by
  cega

/-- The tests of the row `9` of cells pass on the stored numbers of the rows `8`,
`9`, `10`, `11`. -/
theorem model0009 :
    modelTest 9 0 1410 entries0008 entries0009 entries0010 entries0011 = true := by
  cega

/-- The tests of the row `10` of cells pass on the stored numbers of the rows `9`,
`10`, `11`, `12`. -/
theorem model0010 :
    modelTest 10 0 1410 entries0009 entries0010 entries0011 entries0012 = true := by
  cega

/-- The tests of the row `11` of cells pass on the stored numbers of the rows `10`,
`11`, `12`, `13`. -/
theorem model0011 :
    modelTest 11 0 1410 entries0010 entries0011 entries0012 entries0013 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `8 ≤ j ≤ 11`. -/
theorem inner002_spec (j : ℕ) (ha : 8 ≤ j) (hb : j ≤ 11) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0007_eq entries0008_eq entries0009_eq entries0010_eq
      model0008
  · exact modelTest_of (by decide) entries0008_eq entries0009_eq entries0010_eq entries0011_eq
      model0009
  · exact modelTest_of (by decide) entries0009_eq entries0010_eq entries0011_eq entries0012_eq
      model0010
  · exact modelTest_of (by decide) entries0010_eq entries0011_eq entries0012_eq entries0013_eq
      model0011

end NavierStokes.Nonuniqueness.Exact.November.Strain
