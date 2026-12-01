/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries006
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries007
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner001

/-!
# The rows 52 to 55 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `52` to `55` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0052` to `model0055` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner013_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `52` to `55`.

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

/-- The tests of the row `52` of cells pass on the stored numbers of the rows `51`,
`52`, `53`, `54`. -/
theorem model0052 :
    modelTest 52 0 1410 entries0051 entries0052 entries0053 entries0054 = true := by
  cega

/-- The tests of the row `53` of cells pass on the stored numbers of the rows `52`,
`53`, `54`, `55`. -/
theorem model0053 :
    modelTest 53 0 1410 entries0052 entries0053 entries0054 entries0055 = true := by
  cega

/-- The tests of the row `54` of cells pass on the stored numbers of the rows `53`,
`54`, `55`, `56`. -/
theorem model0054 :
    modelTest 54 0 1410 entries0053 entries0054 entries0055 entries0056 = true := by
  cega

/-- The tests of the row `55` of cells pass on the stored numbers of the rows `54`,
`55`, `56`, `57`. -/
theorem model0055 :
    modelTest 55 0 1410 entries0054 entries0055 entries0056 entries0057 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `52 ≤ j ≤ 55`. -/
theorem inner013_spec (j : ℕ) (ha : 52 ≤ j) (hb : j ≤ 55) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0051_eq entries0052_eq entries0053_eq entries0054_eq
      model0052
  · exact modelTest_of (by decide) entries0052_eq entries0053_eq entries0054_eq entries0055_eq
      model0053
  · exact modelTest_of (by decide) entries0053_eq entries0054_eq entries0055_eq entries0056_eq
      model0054
  · exact modelTest_of (by decide) entries0054_eq entries0055_eq entries0056_eq entries0057_eq
      model0055

end NavierStokes.Nonuniqueness.Exact.November.Strain
