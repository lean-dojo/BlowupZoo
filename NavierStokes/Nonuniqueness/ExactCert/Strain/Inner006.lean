/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries002
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries003
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes

/-!
# The rows 24 to 27 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `24` to `27` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row.

## Main results

* `model0024` to `model0027` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner006_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `24` to `27`.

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

/-- The tests of the row `24` of cells pass on the stored numbers of the rows `23`,
`24`, `25`, `26`. -/
theorem model0024 :
    modelTest 24 0 1410 entries0023 entries0024 entries0025 entries0026 = true := by
  cega

/-- The tests of the row `25` of cells pass on the stored numbers of the rows `24`,
`25`, `26`, `27`. -/
theorem model0025 :
    modelTest 25 0 1410 entries0024 entries0025 entries0026 entries0027 = true := by
  cega

/-- The tests of the row `26` of cells pass on the stored numbers of the rows `25`,
`26`, `27`, `28`. -/
theorem model0026 :
    modelTest 26 0 1410 entries0025 entries0026 entries0027 entries0028 = true := by
  cega

/-- The tests of the row `27` of cells pass on the stored numbers of the rows `26`,
`27`, `28`, `29`. -/
theorem model0027 :
    modelTest 27 0 1410 entries0026 entries0027 entries0028 entries0029 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `24 ≤ j ≤ 27`. -/
theorem inner006_spec (j : ℕ) (ha : 24 ≤ j) (hb : j ≤ 27) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0023_eq entries0024_eq entries0025_eq entries0026_eq
      model0024
  · exact modelTest_of (by decide) entries0024_eq entries0025_eq entries0026_eq entries0027_eq
      model0025
  · exact modelTest_of (by decide) entries0025_eq entries0026_eq entries0027_eq entries0028_eq
      model0026
  · exact modelTest_of (by decide) entries0026_eq entries0027_eq entries0028_eq entries0029_eq
      model0027

end NavierStokes.Nonuniqueness.Exact.November.Strain
