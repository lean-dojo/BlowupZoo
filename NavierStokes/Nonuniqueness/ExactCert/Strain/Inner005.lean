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
# The rows 20 to 23 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `20` to `23` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row.

## Main results

* `model0020` to `model0023` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner005_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `20` to `23`.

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

/-- The tests of the row `20` of cells pass on the stored numbers of the rows `19`,
`20`, `21`, `22`. -/
theorem model0020 :
    modelTest 20 0 1410 entries0019 entries0020 entries0021 entries0022 = true := by
  cega

/-- The tests of the row `21` of cells pass on the stored numbers of the rows `20`,
`21`, `22`, `23`. -/
theorem model0021 :
    modelTest 21 0 1410 entries0020 entries0021 entries0022 entries0023 = true := by
  cega

/-- The tests of the row `22` of cells pass on the stored numbers of the rows `21`,
`22`, `23`, `24`. -/
theorem model0022 :
    modelTest 22 0 1410 entries0021 entries0022 entries0023 entries0024 = true := by
  cega

/-- The tests of the row `23` of cells pass on the stored numbers of the rows `22`,
`23`, `24`, `25`. -/
theorem model0023 :
    modelTest 23 0 1410 entries0022 entries0023 entries0024 entries0025 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `20 ≤ j ≤ 23`. -/
theorem inner005_spec (j : ℕ) (ha : 20 ≤ j) (hb : j ≤ 23) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0019_eq entries0020_eq entries0021_eq entries0022_eq
      model0020
  · exact modelTest_of (by decide) entries0020_eq entries0021_eq entries0022_eq entries0023_eq
      model0021
  · exact modelTest_of (by decide) entries0021_eq entries0022_eq entries0023_eq entries0024_eq
      model0022
  · exact modelTest_of (by decide) entries0022_eq entries0023_eq entries0024_eq entries0025_eq
      model0023

end NavierStokes.Nonuniqueness.Exact.November.Strain
