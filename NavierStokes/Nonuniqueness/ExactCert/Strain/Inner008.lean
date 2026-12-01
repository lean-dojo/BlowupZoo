/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries003
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries004
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes

/-!
# The rows 32 to 35 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `32` to `35` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row.

## Main results

* `model0032` to `model0035` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner008_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `32` to `35`.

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

/-- The tests of the row `32` of cells pass on the stored numbers of the rows `31`,
`32`, `33`, `34`. -/
theorem model0032 :
    modelTest 32 0 1410 entries0031 entries0032 entries0033 entries0034 = true := by
  cega

/-- The tests of the row `33` of cells pass on the stored numbers of the rows `32`,
`33`, `34`, `35`. -/
theorem model0033 :
    modelTest 33 0 1410 entries0032 entries0033 entries0034 entries0035 = true := by
  cega

/-- The tests of the row `34` of cells pass on the stored numbers of the rows `33`,
`34`, `35`, `36`. -/
theorem model0034 :
    modelTest 34 0 1410 entries0033 entries0034 entries0035 entries0036 = true := by
  cega

/-- The tests of the row `35` of cells pass on the stored numbers of the rows `34`,
`35`, `36`, `37`. -/
theorem model0035 :
    modelTest 35 0 1410 entries0034 entries0035 entries0036 entries0037 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `32 ≤ j ≤ 35`. -/
theorem inner008_spec (j : ℕ) (ha : 32 ≤ j) (hb : j ≤ 35) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0031_eq entries0032_eq entries0033_eq entries0034_eq
      model0032
  · exact modelTest_of (by decide) entries0032_eq entries0033_eq entries0034_eq entries0035_eq
      model0033
  · exact modelTest_of (by decide) entries0033_eq entries0034_eq entries0035_eq entries0036_eq
      model0034
  · exact modelTest_of (by decide) entries0034_eq entries0035_eq entries0036_eq entries0037_eq
      model0035

end NavierStokes.Nonuniqueness.Exact.November.Strain
